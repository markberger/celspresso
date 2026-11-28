# celspresso reference

The [README](../README.md) is the tour. This page has the details.

- [Types](#types)
- [The CEL subset](#the-cel-subset)
- [Results](#results)
- [Decision tables](#decision-tables)
- [Your own building blocks](#your-own-building-blocks)
- [Rule sets, contexts and assumptions](#rule-sets-contexts-and-assumptions)
- [Errors, debugging and tests](#errors-debugging-and-tests)
- [Rule files and the CLI](#rule-files-and-the-cli)

## Types

**Supported types:**
- Pydantic models and dataclasses
- `Optional`, lists and maps
- `date`, timezone-aware `datetime`, and `timedelta`

**Constraints become facts.** Your schema's `ge`, `le`, `max_length`, `Literal` and `Enum` become facts the prover relies on. `evaluate()` rejects inputs that break them, so a rule never runs on data its proofs don't cover.

**Money.** Money can be a `Decimal` with Pydantic's `max_digits` and `decimal_places`, or `T.fixed(digits, places)`.
- It is exact: an inexact value is rejected rather than rounded.
- In CEL it is an int count of the smallest unit, so `price <= 5000` means at most 50.00.
- `env.expr(src, T.fixed(10, 2))` turns results back into `Decimal`s. Witnesses already are.

**`None` is `null`.** An `Optional` field holding `None` is `null` in CEL, and `has(m.f)` is false for it. Guard it with `has(m.note) && m.note.startsWith('x')` or `m.note != null && ...`. Calling a method on `null` is an evaluation error.

**Types without a Python class.** An ORM's models, a historical schema, or two versions of one model can be declared directly with `celspresso.schema`:

```python
Env(structs=[Struct("Order", [Field("total", T.int, Constraints(ge=0))])], order=T.struct("Order"))
```

**Whole type systems.** To teach celspresso a type system such as an ORM or protobuf, write a `celspresso.adapters.TypeAdapter` and pass `Env(adapters=[...])`. Pydantic and dataclass support are built the same way.

**Field presence.** A `schema.Field` can follow protobuf's presence rules with `presence=`:

| `presence` | Input may omit it | Unset, it reads as | `has(m.f)` | Constraints apply |
|---|---|---|---|---|
| `"declared"` (default) | only if `Optional` | `null` | not `null` | always |
| `"implicit"` | yes | its zero value | not zero | always |
| `"explicit"` | yes (or `None`) | zero, an empty message, or `null` for `T.nullable` | was set | while set |

Implicit fields are proto3 scalars, repeated fields and maps; explicit ones are messages, `optional` fields, oneof members and proto2 fields. A struct literal may leave implicit and explicit fields out. `Struct(..., oneofs={"kind": ["card", "iban"]})` makes explicit fields a oneof: an input may set at most one, and in a literal the last one set wins. Equality is protobuf equality, so `M{} == M{n: 0}` for an implicit `n` but not for an explicit one. Counterexamples leave unset explicit fields out.

**Custom readers.** A field whose value isn't a plain attribute or key takes a `reader=` callable. Examples are a related-object manager or a renamed column.

**Not yet supported:** generated protobuf classes (declare their shape with `celspresso.schema` for now) and JSON values. Values typed `Any` are outside the subset, and the error asks for a concrete type.

## The CEL subset

celspresso accepts the subset of CEL where the prover is exact and fast. That covers:
- ints, including products of two variables;
- strings, including case mapping, `string(int)`, `int(string)`, `join`, `split` and regexes with literal patterns;
- fixed-point numbers;
- lists, maps and optionals;
- dates, timestamps and durations;
- the conversions between them.

Constructs outside the subset are compile errors (`CelSubsetError`) that say why and what to write instead. These include doubles, bytes, `sort` and time zones.

**Lists and maps need a known length.** The length can come from a literal, or from a field or variable with `max_length` of at most 64, such as `Annotated[list[str], Field(max_length=10)]`. `split` needs a string with `max_length`. Without a bound the prover could refute but never prove, so the compile error names the field to bound.

**Semantics.** The semantics are CEL's: integers are 64-bit with overflow errors, division truncates toward zero, and `&&` and `||` absorb errors.

**Extensions:**
- strings, math, lists, sets, base64 and optionals;
- `cel.bind` and `cel.block`;
- the Kubernetes network library.

**Untrusted rules.** For rules you didn't write, `Env(..., limits=Limits(max_cost=...))` caps evaluation cost.

## Results

How `check_rule` treats a rule that computes a value:

- **Type.** `returns` makes a result of the wrong type a rejection. It also constrains a true/false rule, for example `returns=Literal[True]`. For a fixed-point result, `returns=T.fixed(...)` also makes examples and reports use `Decimal`s.
- **Class constraints.** A result must meet the constraints its class declares:
  - `Literal` and enum values;
  - `ge`/`gt`/`le`/`lt` and `multiple_of`;
  - `min_length`/`max_length` and `pattern`;
  - tuple lengths and map-key constraints.

  These apply through lists, maps, optional fields and nested structs. The verifier assumes them of inputs, except `multiple_of` and `Literal[True]`, but checks them on a value the rule builds.
- **What makes a result `unverified`.** Anything celspresso can't check makes the result `unverified`, never passed:
  - validator functions: field or model validators, `AfterValidator`, `annotated_types.Predicate`, `model_post_init`, `__post_init__`, or a custom `__init__`;
  - string transforms: `strip_whitespace`, `to_lower`, and the `str_*` model config;
  - metadata it doesn't know;
  - a `multiple_of` finer than a Decimal's places;
  - a set with a `min_length` above 1, since duplicates collapse;
  - a set of structs whose `==` isn't the generated one.
- **What isn't assumed of inputs.** A struct held by a field that validator code may replace has no constraints assumed. Neither does a default that Pydantic doesn't validate.
- **Examples.** `examples` take the expected result: a value, a model instance, or a dict of its fields. A result is compared exactly, so `True` doesn't match `1` and a set doesn't match a list.
- **Failures.** Inputs on which the rule fails are reported once, as a runtime failure. The `ensures` checks cover only inputs where the rule has a value.
- **Invariants.** Invariants and `must_allow` apply only to true/false rules.
- **Value rules need a value spec.** `check_rule` accepts a rule that computes a value only when the spec says something about results (`returns` or `ensures`), so a gate written for true/false rules never passes one by accident. Decision tables are the exception.

## Decision tables

`env.decision_table(rows, *, default=None, unique=False)` builds an immutable `DecisionTable`. It accepts three forms of `rows`:
- a list of `(when, then)` pairs;
- a list of `Row(when, then, name=...)`;
- a mapping from row name to `(when, then)`.

**What `table.check(spec)` reports:**
- inputs no row matches, when there's no default;
- rows that never decide anything, because earlier rows always pre-empt them;
- a default no input reaches;
- with `unique=True`, pairs of rows that overlap. Each pair is checked, so this slows down on tables with dozens of rows.

Then it checks the whole table against `spec` as `check_rule` would. Each problem's `row` names the row it concerns: a row name, `"the default"`, or `None`.

- **Tables without a default.** Without a default, the spec is checked only on inputs some row matches. Fix the reported gaps first, or add a default, to see every problem.
- **Value tables without a spec.** A table that computes a value needs no `returns` or `ensures`. It is still checked for failures, likely mistakes, its examples, and its result's field constraints.
- **One expression.** A table is one CEL expression, `table.expr`, so `diff`, `equivalent` and the other questions work on it.
- **Evaluating.** `table.evaluate(data)` gives the first match's result, and `table.matching_row(data)` names the row.
- **Errors:**
  - `NoRowMatches` (a `CelEvaluationError` and a `LookupError`) is raised when nothing matches and there's no default.
  - A part that doesn't compile raises `TableRowError`, with `.row` and `.part` (`"when"`, `"then"` or `"default"`). It is also an instance of the error it wraps: `CelSyntaxError`, `CelTypeError` or `CelSubsetError`.
- **Anywhere a rule goes.** `env.check_rule`, `Spec.check` and `RuleSet` take a table wherever they take a rule.

## Your own building blocks

Each of these returns a new `Env`, so reassign it: `env = env.define(...)`.

- **`env.define(...)`** for named sub-expressions.
- **`env.lookup(name, data)`** for constant lookup lists and maps, for example `env = env.lookup("vip", {"acme", "globex"})` for `x in vip`.
- **`@function`** for Python functions. The prover never runs your Python while it solves. Each function is handled in one of three ways:
  - **Written in CEL**, so it is fully verified: `env.define("clamp", "v < 0 ? 0 : (v > 100 ? 100 : v)", params={"v": int})`, called as `clamp(x)`.
  - **Tabulated automatically** when every parameter is a `bool`, `Literal`, `Enum` or bounded int, with at most 1024 inputs in total. It is called once per input when declared, and is then known exactly. Opt out with `tabulate=False`.
  - **Opaque** otherwise. Tell the prover what holds with `@function(ensures="result >= 0 && result <= 100", total=True)`. If an answer depends on what the function returns, the verdict is `UNKNOWN`, and its reason says which of the three ways would fix that.

## Rule sets, contexts and assumptions

- **`RuleSet({...}).check_all(spec)`** vets every rule, tables included, and returns a result for each. A rule the spec doesn't fit comes back `invalid`. `unreachable()`, `may_error()` and `check_pairwise(...)` find dead, crashing and overlapping rules.
- **`Env.from_model(Context)`** declares every field of a Pydantic model or dataclass as a variable.
- **`env = env.assume("order.total_cents < 10000000")`** returns a new Env with a standing fact that every proof may rely on.

## Errors, debugging and tests

- **Compile errors** start with the first problem (`1:7: undefined field ...`) and carry `diagnostics`. Each diagnostic has a `code`: `"syntax"`, `"type"` or `"subset"`.
- **Outside the subset.** Valid CEL outside the subset raises `CelSubsetError`, a `CelTypeError`, whose message says what to write instead.
- **`Problem`.** Each `Problem` in a `RuleCheck` has a `kind` (a `ProblemKind`) and a `message`. It may also have a `condition` (the spec entry it concerns), a `verdict` with the evidence, and a `row`.
- **Debugging.** `expr.explain(data)` shows the value of every sub-expression.
- **Testing.** `celspresso.testing` has `assert_equivalent`, `assert_implies`, `assert_never` and more.

## Rule files and the CLI

A rule file can be TOML, JSON, or YAML (YAML needs PyYAML). It names the variables' types, and lists the rules, the invariants no rule may break, and optionally the cases every rule must allow:

```toml
vars = { order = "models:Order" }     # module:attribute; or env = "policy:env" for a full Env
assumptions = ["order.total_cents < 10000000"]   # optional: facts every check may rely on

[rules]
lost = "order.status == 'lost' && order.total_cents <= 20000"

[invariants]
capped = "order.total_cents <= 50000"

[must_allow]
small = "order.status == 'lost' && order.total_cents <= 1000"
```

Rules that compute a value take an `[ensures]` table over `result`, and can name the result type and the classes the rules build:

```toml
vars = { order = "refunds:Order" }
structs = ["refunds:Decision"]
returns = "refunds:Decision"

[ensures]
capped = "result.amount_cents <= order.total_cents"
```

A rule can also be a decision table:

```toml
[rules.refund]
default = "Decision{action: 'deny', amount_cents: 0}"   # optional

[[rules.refund.rows]]
name = "small loss"
when = "order.status == 'lost' && order.total_cents <= 50000"
then = "Decision{action: 'refund', amount_cents: order.total_cents}"

[[rules.refund.rows]]
name = "big loss"
when = "order.status == 'lost'"
then = "Decision{action: 'escalate', amount_cents: 0}"
```

Add `unique = true` to check that no two rows overlap. These two would fail it, because "big loss" also matches small losses.

### `celspresso check`

`celspresso check rules.toml` runs `check_rule` on every rule and exits non-zero if any is rejected. `--rule NAME` (repeatable) checks only the named rules.

### `celspresso diff`

`celspresso diff rules.toml --against main` compares each rule with its version at a git revision. You can also pass two files.

- **Shared assumptions.** Old and new rules are compared only under the assumptions both versions share, so adding an assumption can't hide a change.
- **Other edits are listed too.** These are edits to the invariants, `must_allow` and `ensures` entries, the result type (`returns`), the assumptions, and a table's `unique` setting. After any of them, every rule is rechecked, not just the added and changed ones. `--no-check` skips the checks.
- **Undecided rewrites.** Rewrites the prover can't decide are reported as `undecided`, never as unchanged.
- **Counterexamples.** `--limit N` sets how many inputs to show per changed rule (default 3).
- **Renamed files.** A file renamed in git has no old version under its new path, so all its rules show as `added`.

### Output and exit status

Both commands take `--format markdown` for a pull-request comment, `json`, or `sarif` for GitHub code scanning, and `--timeout SECONDS` for each proof.

- **0**: everything was proved.
- **1**: either command can exit 1:
  - `check` rejected a rule;
  - `diff` found a rule in the new file that is invalid, undecided, or fails its check;
  - with `--fail-on-change`, `diff` found any change to a rule's behaviour or to the checks.
- **2**: the command line or the file can't be used, for example a file with no rules or a condition that doesn't compile. Internal errors also exit 2, so a crash never looks like a rejected rule.
