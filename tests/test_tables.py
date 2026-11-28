"""Decision tables: first-match rows, checked for gaps, dead rows, overlaps, and as a rule."""

from __future__ import annotations

from typing import TYPE_CHECKING, Annotated, Literal

import pytest
from pydantic import BaseModel, Field

from celspresso import Env, NoRowMatches, Row, RuleCheck, Spec

if TYPE_CHECKING:
    from pathlib import Path


class Order(BaseModel):
    status: Literal["damaged", "lost", "late", "ok"]
    total: Annotated[int, Field(ge=0, le=100_000)]
    days: Annotated[int, Field(ge=0, le=365)]


class Decision(BaseModel):
    action: Literal["refund", "review", "deny"]
    amount: Annotated[int, Field(ge=0)]


ENV = Env(order=Order, structs=[Decision])
REFUND = "Decision{action: 'refund', amount: order.total}"
DENY = "Decision{action: 'deny', amount: 0}"
REVIEW = "Decision{action: 'review', amount: 0}"
SPEC = Spec(returns=Decision, ensures={"capped": "result.amount <= order.total"})


def kinds(r: RuleCheck) -> list[str]:
    return [p.kind for p in r.problems]


def test_a_complete_table_is_accepted_and_evaluates_first_match() -> None:
    t = ENV.decision_table(
        {
            "small lost": ("order.status == 'lost' && order.total <= 20000", REFUND),
            "big lost": ("order.status == 'lost'", REVIEW),
        },
        default=DENY,
    )
    assert t.check(SPEC).ok
    order = {"status": "lost", "total": 100, "days": 1}
    assert t.evaluate({"order": order}) == Decision(action="refund", amount=100)
    assert t.expr.evaluate({"order": order}) == Decision(action="refund", amount=100)
    assert t.matching_row({"order": {**order, "total": 50_000}}) == "big lost"
    assert t.evaluate({"order": {**order, "status": "ok"}}) == Decision(action="deny", amount=0)


def test_gaps_dead_rows_and_a_dead_default() -> None:
    t = ENV.decision_table(
        [
            Row("order.status == 'lost'", REVIEW, "lost"),
            Row("order.status == 'lost' && order.days < 5", DENY, "fresh lost"),
            Row("order.total < 0", DENY, "negative"),
            Row("order.status == 'damaged'", REFUND),
        ]
    )
    r = t.check(SPEC)
    assert kinds(r) == ["shadowed", "shadowed", "no_match"], str(r)
    assert "fresh lost never decides anything: lost catches every input it matches" in str(r)
    assert "negative never decides anything\n" in str(r) + "\n"  # its condition can't hold
    assert "no row matches when" in str(r)
    assert t.rows[3].name == "row 4"
    with pytest.raises(NoRowMatches):
        t.evaluate({"order": {"status": "ok", "total": 1, "days": 1}})

    full = ENV.decision_table([("order.total >= 0", DENY)], default=REVIEW)
    assert "the default is never used" in str(full.check(SPEC))


def test_the_whole_table_is_checked_as_a_rule_and_problems_name_the_row() -> None:
    t = ENV.decision_table(
        [("order.status == 'damaged'", "Decision{action: 'refund', amount: order.total + 1}")],
        default=DENY,
    )
    r = t.check(SPEC)
    assert kinds(r) == ["violates"]
    assert str(r).startswith("rejected:\n- row 1: violates ensures 'capped'")
    # with no default, inputs no row matches are a gap, not also an evaluation failure
    t = ENV.decision_table([("order.total >= 0", REFUND)])
    assert t.check(SPEC).ok


def test_unique_tables_reject_overlaps() -> None:
    rows = {"lost": ("order.status == 'lost'", REVIEW), "cheap": ("order.total < 10", DENY)}
    assert ENV.decision_table(rows, default=DENY).check(SPEC).ok
    r = ENV.decision_table(rows, default=DENY, unique=True).check(SPEC)
    assert kinds(r) == ["overlap"]
    assert "lost and cheap both match when" in str(r)


def test_bad_tables() -> None:
    with pytest.raises(ValueError, match="at least one row"):
        ENV.decision_table([])
    with pytest.raises(ValueError, match="distinct"):
        ENV.decision_table([Row("true", DENY, "a"), Row("false", DENY, "a")])
    with pytest.raises(TypeError, match="pair"):
        ENV.decision_table([("true",)])  # type: ignore[list-item]
    r = ENV.decision_table([("order.nope", DENY)]).check()
    assert kinds(r) == ["invalid"]
    r = ENV.decision_table([("true", DENY)], default="'deny'").check()
    assert kinds(r) == ["invalid"]
    # a comment in a row can't swallow the rest of the table
    t = ENV.decision_table([("order.total > 5 // big", REVIEW)], default=DENY)
    assert t.evaluate({"order": {"status": "ok", "total": 1, "days": 1}}) == Decision(action="deny", amount=0)
    assert t.check(SPEC).ok


TABLE_FILE = """
vars = {{ order = "{mod}:Order" }}
structs = ["{mod}:Decision"]
returns = "{mod}:Decision"

[rules]
plain = "{deny}"

[rules.refund]
default = "{deny}"
rows = [
  {{ name = "small lost", when = "order.status == 'lost' && order.total <= 20000", then = "{refund}" }},
  {{ name = "dead", when = "order.status == 'lost' && order.total < 5", then = "{refund}" }},
]

[ensures]
capped = "result.amount <= order.total"
"""


def test_rule_files_take_tables(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    from celspresso._cli import main

    mod = "tables_models"
    (tmp_path / f"{mod}.py").write_text(_models_source())
    f = tmp_path / "rules.toml"
    f.write_text(TABLE_FILE.format(mod=mod, deny=DENY, refund=REFUND))
    code = main(["check", str(f)])
    out = capsys.readouterr().out
    assert code == 1
    assert "plain: ok" in out
    assert "dead never decides anything: small lost catches every input it matches" in out
    # a table is diffed by what it does
    g = tmp_path / "new.toml"
    g.write_text(TABLE_FILE.format(mod=mod, deny=DENY, refund=REFUND).replace("<= 20000", "<= 30000"))
    main(["diff", str(f), str(g)])
    out = capsys.readouterr().out
    assert "refund: changed" in out
    assert "plain" not in out  # unchanged
    bad = tmp_path / "bad.toml"
    bad.write_text(TABLE_FILE.format(mod=mod, deny=DENY, refund=REFUND).replace("then =", "than ="))
    assert main(["check", str(bad)]) == 2
    assert "must have when and then" in capsys.readouterr().err
    # a table's line is its [rules.name] header
    main(["check", str(f), "--format", "json"])
    import json

    lines = TABLE_FILE.splitlines()
    assert json.loads(capsys.readouterr().out)["rules"]["refund"]["line"] == lines.index("[rules.refund]") + 1


def _models_source() -> str:
    return """
from typing import Annotated, Literal
from pydantic import BaseModel, Field

class Order(BaseModel):
    status: Literal["damaged", "lost", "late", "ok"]
    total: Annotated[int, Field(ge=0, le=100_000)]
    days: Annotated[int, Field(ge=0, le=365)]

class Decision(BaseModel):
    action: Literal["refund", "review", "deny"]
    amount: Annotated[int, Field(ge=0)]
"""


def test_a_condition_that_fails_is_not_coverage() -> None:
    env = Env(xs=Annotated[list[int], Field(max_length=3)])
    t = env.decision_table([("xs[0] > 0", "1"), ("xs[0] <= 0", "2")])
    r = t.check(Spec(ensures={"p": "result > 0"}))
    assert kinds(r) == ["no_match"], str(r)
    assert "a row's condition fails before any row matches when xs = []" in str(r)


def test_errors_name_the_row_and_evaluate_agrees_with_expr() -> None:
    from celspresso import CelError, TableRowError

    bad = ENV.decision_table([("true", DENY), ("order.total <", DENY)])
    with pytest.raises(TableRowError, match="row 2's condition"):
        bad.expr
    with pytest.raises(CelError):
        bad.evaluate({"order": {"status": "ok", "total": 1, "days": 1}})
    with pytest.raises(TypeError, match="CEL strings"):
        Row(123, "1")  # type: ignore[arg-type]
    r = ENV.decision_table({"a": ("true", DENY), "b": ("order.nope", DENY)}).check()
    assert str(r) == "rejected:\n- b's condition: " + str(r).split("b's condition: ")[1]
    assert "the default:" in str(ENV.decision_table([("true", DENY)], default="zz").check())
    mixed = ENV.decision_table([("order.total > 5", "1")], default="'a'")
    assert kinds(mixed.check()) == ["invalid"]
    with pytest.raises(CelError):
        mixed.evaluate({"order": {"status": "ok", "total": 1, "days": 1}})


X = Env(x=Annotated[int, Field(ge=-100, le=100)])


def test_a_row_shadowed_by_failing_conditions_says_so() -> None:
    # rows 1 and 2 fail at x = 0, so row 3 never decides; the failure itself is may_error
    t = X.decision_table([("10 / x > 1", "1"), ("10 / x <= 1", "2"), ("x == 0", "3")])
    r = t.check(Spec(returns=int))
    assert sorted(kinds(r)) == ["may_error", "shadowed"], str(r)
    assert "row 3 never decides anything: row 1 and row 2 catch or fail on every input" in str(r)
    assert "x = 0" in str(r)
    # a row really caught by earlier ones keeps the plain wording
    caught = X.decision_table([("x > 0", "1"), ("x > 5", "2")], default="0")
    assert "row 2 never decides anything: row 1 catches every input it matches" in str(
        caught.check(Spec(returns=int))
    )


def test_failing_results_and_conditions_name_the_row() -> None:
    # a result that fails, with no default: attributed to the row that gives it
    r = X.decision_table([("x >= 0", "10 / x"), ("x < 0", "1")]).check(Spec(returns=int))
    assert kinds(r) == ["may_error"], str(r)
    assert str(r).splitlines()[1].startswith("- row 1: ")
    # with a default, a failing condition is may_error, and the default still counts as used
    r = X.decision_table([("10 / x > 1", "1")], default="0").check(Spec(returns=int))
    assert kinds(r) == ["may_error"], str(r)


def test_must_allow_problems_show_once_no_row_matches_is_fixed() -> None:
    # without a default, inputs no row matches are reported as no_match only: the rule's own
    # checks assume some row matches, so too_narrow hides behind the gap
    t = X.decision_table([("x > 0", "true")])
    assert kinds(t.check(Spec(must_allow={"low": "x < -5"}))) == ["no_match"]
    t = X.decision_table([("x > 0", "true")], default="false")
    assert kinds(t.check(Spec(must_allow={"low": "x < -5"}))) == ["too_narrow"]


def test_an_explicit_name_may_not_collide_with_a_default_one() -> None:
    with pytest.raises(ValueError, match="distinct"):
        X.decision_table([Row("x > 0", "1", "row 2"), Row("x <= 0", "2")])


def test_diff_compiles_table_rows_on_their_own(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    from celspresso._cli import main

    body = '[vars]\nx = "int"\n\n[rules.r]\ndefault = "2"\nrows = [{{ when = "{when}", then = "1" }}]\n'
    old, new = tmp_path / "old.toml", tmp_path / "new.toml"
    old.write_text(body.format(when="x > 0"))
    # splices into valid CEL as a whole table, but isn't a condition on its own
    new.write_text(body.format(when="x > 0) || (true"))
    assert main(["diff", "--no-check", str(old), str(new)]) != 0
    out = capsys.readouterr().out
    assert "r: invalid" in out
    assert "row 1's condition" in out


def test_table_errors_are_the_usual_error_classes() -> None:
    from celspresso import CelEvaluationError, CelSyntaxError, CelTypeError, TableRowError

    # each is also the error it wraps, as plain compile raises it
    with pytest.raises(CelTypeError):
        X.decision_table([("x > 0", "'a'")], default="1").expr
    with pytest.raises(CelSyntaxError) as info:
        X.decision_table([("x >", "1")]).expr
    err = info.value
    assert isinstance(err, TableRowError)
    assert (err.row, err.part, err.source) == ("row 1", "when", "x >")
    assert err.diagnostics
    with pytest.raises(TableRowError) as info:
        X.decision_table([("x > 0", "1")], default="zz").expr
    assert (info.value.row, info.value.part) == (None, "default")
    with pytest.raises(CelEvaluationError):
        X.decision_table([("x > 0", "1")]).evaluate({"x": -1})
    with pytest.raises(LookupError):
        X.decision_table([("x > 0", "1")]).evaluate({"x": -1})


def test_problems_carry_their_row() -> None:
    t = X.decision_table([("x > 0", "10 / x"), ("x > 5", "1"), ("x <= 0", "10 / x")])
    r = t.check(Spec(returns=int))
    rows = {(p.kind, p.row) for p in r.problems}
    assert ("shadowed", "row 2") in rows
    assert ("may_error", "row 3") in rows
    dead = X.decision_table([("true", "1")], default="0").check(Spec(returns=int))
    assert [(p.kind, p.row) for p in dead.problems] == [("shadowed", "the default")]


def test_a_table_is_immutable_and_its_options_are_keywords() -> None:
    import dataclasses

    t = X.decision_table([("x > 0", "1")], default="0")
    with pytest.raises(dataclasses.FrozenInstanceError):
        t.rows = ()  # type: ignore[misc]
    with pytest.raises(TypeError):
        X.decision_table([("x > 0", "1")], "0")  # type: ignore[misc]
    assert repr(t) == "DecisionTable(1 row, default)"


def test_rule_entry_points_take_tables() -> None:
    t = X.decision_table([("x > 0", "x"), ("x <= 0", "0")])
    spec = Spec(ensures={"non-negative": "result >= 0"})
    assert X.check_rule(t, spec).ok
    assert spec.check(t).ok
    bad = Spec(ensures={"positive": "result > 0"})
    r = X.check_rule(t, bad)
    assert [(p.kind, p.row) for p in r.problems] == [("violates", "row 2")]
    with pytest.raises(ValueError, match="different Env"):
        Env(x=int).check_rule(t, spec)


def test_a_value_table_checks_its_structure_without_a_spec() -> None:
    assert X.decision_table([("x > 0", "x"), ("x <= 0", "0")]).check().ok
    r = X.decision_table([("x > 0", "x"), ("x > 5", "1"), ("x <= 0", "10 / x")]).check()
    assert sorted((p.kind, p.row) for p in r.problems) == [("may_error", "row 3"), ("shadowed", "row 2")]


class _Amount(BaseModel):
    amount: int = Field(ge=0)


def test_a_value_table_without_a_spec_still_gets_the_rule_checks() -> None:
    # the result's own constraints, likely mistakes and examples all count without returns
    env = Env(x=Annotated[int, Field(ge=-100, le=100)], a=_Amount)
    r = env.decision_table([("x > 0", "_Amount{amount: x}"), ("x <= 0", "_Amount{amount: x}")]).check()
    assert [(p.kind, p.row) for p in r.problems] == [("violates", "row 2")], str(r)
    tiers = Env(x=int, tier=Literal["gold", "standard"])
    lint = tiers.decision_table([("tier == 'Gold' || x > 0", "1")], default="2").check()
    assert [p.kind for p in lint.problems] == ["suspicious"]
    t = X.decision_table([("x > 0", "x"), ("x <= 0", "0")])
    assert [p.kind for p in t.check(Spec(examples=[({"x": 1}, 5)])).problems] == ["wrong_example"]
    assert t.check(Spec(examples=[({"x": 3}, 3)])).ok


def test_check_rule_on_a_table_uses_the_envs_assumptions() -> None:
    t = X.decision_table([("x > 0", "true")])
    assert not X.check_rule(t).ok
    assert X.assume("x > 0").check_rule(t).ok


def test_a_table_can_be_replaced() -> None:
    import dataclasses

    t = dataclasses.replace(X.decision_table([("x > 0", "1")]), default="0")
    assert t.evaluate({"x": -1}) == 0


def test_problem_json_names_the_row() -> None:
    from celspresso._cli import _problem_json

    r = X.decision_table([("true", "1")], default="0").check()
    assert _problem_json(r.problems[0])["row"] == "the default"


def test_diff_counts_turning_unique_on_as_a_change(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    from celspresso._cli import main

    rows = '[{ when = "x > 0", then = "1" }, { when = "x > 5", then = "2" }]'
    body = '[vars]\nx = "int"\n\n[rules.r]\ndefault = "0"\n{unique}rows = ' + rows + "\n"
    old, new = tmp_path / "old.toml", tmp_path / "new.toml"
    old.write_text(body.replace("{unique}", ""))
    new.write_text(body.replace("{unique}", "unique = true\n"))
    assert main(["diff", str(old), str(new)]) != 0
    out = capsys.readouterr().out
    assert "unique is now on" in out
    assert "overlap" in out or "both match" in out


def test_problems_name_the_row_even_when_it_fails() -> None:
    bad = X.decision_table([("x > 0", "1"), ("x >", "2")]).check()
    assert [(p.kind, p.row) for p in bad.problems] == [("invalid", "row 2")]
    # row 2's condition fails where row 1 doesn't match: that row is named
    t = X.decision_table([("x > 0", "1"), ("10 / x > 1", "2")], default="0").check(Spec(returns=int))
    assert ("may_error", "row 2") in [(p.kind, p.row) for p in t.problems], str(t)


def test_table_options_are_validated() -> None:
    with pytest.raises(ValueError, match="the default"):
        X.decision_table({"the default": ("x > 0", "1")})
    with pytest.raises(TypeError, match="CEL string"):
        X.decision_table([("x > 0", "1")], default=5)  # type: ignore[arg-type]
