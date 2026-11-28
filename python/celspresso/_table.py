"""Decision tables: rows of `when -> then`, the first matching row giving the result."""

from __future__ import annotations

from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from functools import cache, cached_property
from itertools import combinations
from typing import TYPE_CHECKING, Any, Literal

from ._env import Predicate, Problem, RuleCheck
from ._errors import CelError, CelEvaluationError, _CompileFailure
from ._spec import Spec

if TYPE_CHECKING:
    from ._env import Env, Expr
    from ._verdict import Verdict


@dataclass(frozen=True)
class Row:
    """One row of a `DecisionTable`: when `when` holds (and no earlier row does), the table
    gives `then`. `name` labels it in reports (default: `row 1`, `row 2`, ...)."""

    when: str
    then: str
    name: str | None = None

    def __post_init__(self) -> None:
        if not (isinstance(self.when, str) and isinstance(self.then, str)):
            raise TypeError(f"a table row's when and then are CEL strings, got {self.when!r}, {self.then!r}")


TablePart = Literal["when", "then", "default"]


class TableRowError(_CompileFailure):
    """A row's condition or result, or the table's default, doesn't compile.

    Each one is also an instance of the error it wraps (a CelSyntaxError, CelTypeError or
    CelSubsetError), so code that catches those catches this too. `row` names the row
    (None for the default) and `part` says which text failed; `source` and `diagnostics`
    are that text's own, and `__cause__` is the original error."""

    row: str | None
    part: TablePart

    def __init__(self, row: str | None, part: TablePart, cause: _CompileFailure) -> None:
        self.row = row
        self.part = part
        self.source = cause.source
        self.diagnostics = cause.diagnostics
        what = {"when": "condition", "then": "result", "default": ""}[part]
        where = "the default" if row is None else f"{row}'s {what}"
        CelError.__init__(self, f"{where}: {cause}")


def _row_error(row: str | None, part: TablePart, cause: _CompileFailure) -> TableRowError:
    return _row_error_class(type(cause))(row, part, cause)


@cache
def _row_error_class(base: type[_CompileFailure]) -> type[TableRowError]:
    # a TableRowError that is also a `base`, under the same name
    return type("TableRowError", (TableRowError, base), {"__module__": TableRowError.__module__})


class NoRowMatches(CelEvaluationError, LookupError):
    """`DecisionTable.evaluate` was given an input that no row matches (and there's no
    default). A CelEvaluationError, like any other evaluation failure; it points at no
    part of the source, so its `expression_id` and `span` are zero."""

    def __init__(self) -> None:
        msg = "no row of the table matches this input"
        super().__init__(msg, 0, (0, 0), msg)


@dataclass(frozen=True, eq=False, init=False)
class DecisionTable:
    """A first-match decision table, built with `Env.decision_table`. Immutable.

    It is one CEL expression (`source`, `expr`), so everything that works on a rule
    works on it: `check` vets it against a `Spec` like `Env.check_rule`, and also
    checks the table itself: every input matches some row (unless there's a default),
    every row can be the first match for some input, and, with `unique=True`, no two
    rows match the same input.
    """

    env: Env
    rows: tuple[Row, ...]
    default: str | None
    unique: bool
    source: str = field(init=False)

    def __init__(
        self,
        env: Env,
        rows: Sequence[Row | tuple[str, str]] | Mapping[str, tuple[str, str]],
        *,
        default: str | None = None,
        unique: bool = False,
    ) -> None:
        parsed = _rows(rows)
        if not parsed:
            raise ValueError("a table needs at least one row")
        names = [r.name for r in parsed]
        if len(set(names)) != len(names):
            raise ValueError(f"row names must be distinct: {names}")
        if "the default" in names:
            raise ValueError("'the default' names the table's default; give the row another name")
        if default is not None and not isinstance(default, str):
            raise TypeError(f"a table's default is a CEL string, got {default!r}")
        object.__setattr__(self, "env", env)
        object.__setattr__(self, "rows", parsed)
        object.__setattr__(self, "default", default)
        object.__setattr__(self, "unique", unique)
        object.__setattr__(self, "source", _source(parsed, default))

    def __repr__(self) -> str:
        n = len(self.rows)
        return (
            f"DecisionTable({n} row{'s' if n != 1 else ''}{', default' if self.default is not None else ''})"
        )

    @cached_property
    def expr(self) -> Expr[Any]:
        """The whole table as one compiled expression. With no default, an input that
        no row matches makes it fail (an index-out-of-range error; `evaluate` raises
        NoRowMatches instead). Raises TableRowError for a part that doesn't compile."""
        self._parts  # noqa: B018 - an error names the row, not a position in the generated source
        if self.default is not None:
            try:
                self.env.compile(self.default)
            except _CompileFailure as e:
                raise _row_error(None, "default", e) from e
        return self.env.compile(self.source)

    @cached_property
    def _parts(self) -> list[tuple[Predicate, Expr[Any]]]:
        """Each row's compiled `when` and `then`; a TableRowError names the row."""
        out = []
        for row in self.rows:
            try:
                when = self.env.predicate(row.when)
            except _CompileFailure as e:
                raise _row_error(row.name, "when", e) from e
            try:
                then = self.env.compile(row.then)
            except _CompileFailure as e:
                raise _row_error(row.name, "then", e) from e
            out.append((when, then))
        return out

    def evaluate(self, data: Mapping[str, Any]) -> Any:
        """What the table gives on `data`: the result of the first row whose `when` holds,
        else the default. Raises NoRowMatches when nothing matches and there's no default."""
        expr = self.expr
        if self.default is None and self.matching_row(data) is None:
            raise NoRowMatches
        return expr.evaluate(data)

    def matching_row(self, data: Mapping[str, Any]) -> str | None:
        """The name of the row that decides `data` (None: no row, so the default)."""
        for row, (when, _) in zip(self.rows, self._parts, strict=True):
            if when.evaluate(data):
                return row.name
        return None

    def check(
        self,
        spec: Spec | Mapping[str, str | Predicate] | Iterable[str | Predicate] = (),
        *,
        timeout: float | None = None,
    ) -> RuleCheck:
        """Vet the table: its structure (see the class), then the whole table as a rule
        with `Env.check_rule`. Each problem's `row` names the row it concerns (`overlap`
        names the later of the two rows).

        Unlike `check_rule`, a table that computes a value needs no `returns` or `ensures`:
        with neither, it is still checked for failures, likely mistakes, its examples and
        (for a struct result) the result's own field constraints."""
        spec = spec if isinstance(spec, Spec) else Spec(spec)
        assuming = spec.assumptions
        try:
            whens = [w for w, _ in self._parts]
            self.expr  # noqa: B018 - compiles: every result has one type
        except CelError as e:
            return RuleCheck(self.source, None, (Problem("invalid", str(e), row=getattr(e, "row", None)),))
        problems: list[Problem] = []

        def undecided(what: str, v: Verdict, row: str | None = None) -> None:
            msg = f"could not decide whether {what}: {v.reason}"
            problems.append(Problem("unverified", msg, None, v, row))

        any_row = _any(whens)
        for i, (row, w) in enumerate(zip(self.rows, whens, strict=True)):
            first = w if i == 0 else self.env.predicate(f"{_wrap(w.source)} && !({_any(whens[:i])})")
            v = first.satisfiable(assuming=assuming, timeout=timeout)
            if v.unknown:
                undecided(f"{row.name} can match", v, row.name)
            elif v.refuted:
                why = ""
                if i > 0 and w.satisfiable(assuming=assuming, timeout=timeout).proved:
                    # earlier rows decide every input it matches, unless a condition fails first
                    earlier = self.env.predicate(_any(whens[:i]))
                    catch = w.implies(earlier, assuming=assuming, timeout=timeout).proved
                    if catch:
                        verb = "catch" if i > 1 else "catches"
                    else:
                        verb = "catch or fail on" if i > 1 else "catches or fails on"
                    why = f": {_names(self.rows[:i])} {verb} every input it matches"
                msg = f"{row.name} never decides anything{why}"
                problems.append(Problem("shadowed", msg, None, v, row.name))
        if self.default is None:
            # a condition that fails counts as no match: the table fails there too
            cover = self.env.predicate(any_row).always_true(assuming=assuming, timeout=timeout)
            if cover.unknown:
                undecided("every input matches a row", cover)
            elif cover.refuted:
                why = "no row matches"
                if cover.witness is not None:
                    try:
                        self.matching_row(cover.witness)
                    except Exception:  # noqa: BLE001 - CelEvaluationError, as the table itself
                        why = "a row's condition fails before any row matches"
                problems.append(Problem("no_match", f"{why} {_when_cex(cover)}", None, cover))
        else:
            gap = self.env.predicate(f"!(\n{any_row}\n)").satisfiable(assuming=assuming, timeout=timeout)
            if gap.unknown:
                undecided("the default is ever used", gap, "the default")
            elif gap.refuted:
                msg = "the default is never used: on every input a row matches (or a condition fails)"
                problems.append(Problem("shadowed", msg, None, gap, "the default"))
        if self.unique:
            for (a, wa), (b, wb) in combinations(zip(self.rows, whens, strict=True), 2):
                v = self.env.predicate(f"{_wrap(wa.source)} && {_wrap(wb.source)}").satisfiable(
                    assuming=assuming, timeout=timeout
                )
                if v.unknown:
                    undecided(f"{a.name} and {b.name} overlap", v, b.name)
                elif v.proved:
                    msg = f"{a.name} and {b.name} both match {_when(v)}"
                    problems.append(Problem("overlap", msg, None, v, b.name))
        # the table as one rule. Without a default, the inputs on which no row's condition
        # is true were all reported above (they only fail), so the rule's own checks are
        # over the rest: assuming some condition is true drops nothing unreported
        whole = spec if self.default is not None else spec.assuming(any_row)
        rule = self.env._vet(self.source, whole, timeout=timeout, values_ok=True)
        problems += [self._attribute(p) for p in rule.problems]
        return RuleCheck(self.source, rule.rule, tuple(problems))

    def _attribute(self, p: Problem) -> Problem:
        """`p`, naming the row that decides its counterexample."""
        w = p.verdict.witness if p.verdict is not None else None
        if w is None:
            return p
        where = self._deciding(w)
        if where is None:
            return p
        return Problem(p.kind, f"{where}: {p.message}", p.condition, p.verdict, where)

    def _deciding(self, data: Mapping[str, Any]) -> str | None:
        """The row that decides `data`, the default, or the row whose condition fails on
        it first (None if even that can't be told)."""
        for row, (when, _) in zip(self.rows, self._parts, strict=True):
            try:
                if when.evaluate(data):
                    return row.name
            except CelEvaluationError:  # noqa: PERF203 - stops at the first failure
                return row.name
            except Exception:  # noqa: BLE001 - a nicety; the witness is the evidence
                return None
        return "the default"


def _rows(rows: Sequence[Row | tuple[str, str]] | Mapping[str, tuple[str, str]]) -> tuple[Row, ...]:
    items: Iterable[Row | tuple[str, str]] = (
        [Row(*_pair(v), name=str(k)) for k, v in rows.items()] if isinstance(rows, Mapping) else rows
    )
    out = []
    for i, r in enumerate(items, 1):
        row = r if isinstance(r, Row) else Row(*_pair(r))
        out.append(row if row.name is not None else Row(row.when, row.then, f"row {i}"))
    return tuple(out)


def _pair(v: Any) -> tuple[str, str]:
    if isinstance(v, tuple) and len(v) == 2 and all(isinstance(x, str) for x in v):
        return v
    raise TypeError(f"a table row is Row(when, then) or a (when, then) pair of CEL strings, got {v!r}")


def _wrap(src: str) -> str:
    # on lines of its own if it has a comment or spans lines, so a `//` can't swallow code
    return f"(\n{src}\n)" if "//" in src or "\n" in src else f"({src})"


def _source(rows: Sequence[Row], default: str | None) -> str:
    """`w1 ? t1 : w2 ? t2 : ... : default`. With no default, the last branch indexes past
    the end of a one-element list of the last row's result: an error of the right type."""
    branches = [f"{_wrap(r.when)} ? {_wrap(r.then)} :" for r in rows]
    tail = _wrap(default) if default is not None else f"// no row matches\n[{_wrap(rows[-1].then)}][1]"
    return "\n".join([*branches, tail])


def _any(whens: Sequence[Predicate]) -> str:
    return " || ".join(_wrap(w.source) for w in whens)


def _when(v: Verdict) -> str:
    """'when <the satisfying input>', or 'on every input' when it reads no input."""
    shown = str(v.witness or "")
    return f"when {shown}" if shown else "on every input"


def _when_cex(v: Verdict) -> str:
    shown = str(v.counterexample or "")
    return f"when {shown}" if shown else "on every input"


def _names(rows: Sequence[Row]) -> str:
    names = [r.name or "" for r in rows]
    return names[0] if len(names) == 1 else ", ".join(names[:-1]) + " and " + names[-1]
