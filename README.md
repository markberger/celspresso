<h1 align="center">celspresso ☕</h1>

<p align="center">
  <strong>Prove your business rules hold for every input, or get the one input that breaks them.</strong>
</p>

<p align="center">
  <a href="https://github.com/markberger/celspresso/actions/workflows/ci.yml"><img src="https://github.com/markberger/celspresso/actions/workflows/ci.yml/badge.svg?branch=main" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-Apache--2.0-blue.svg" alt="License: Apache-2.0"></a>
  <img src="https://img.shields.io/badge/python-3.10%2B-blue.svg" alt="Python 3.10+">
  <img src="https://img.shields.io/badge/status-pre--alpha-orange.svg" alt="Status: pre-alpha">
</p>

<p align="center">
  <a href="#quickstart">Quickstart</a> ·
  <a href="#usage">Usage</a> ·
  <a href="#rule-files-in-ci">CLI</a> ·
  <a href="docs/reference.md">Reference</a> ·
  <a href="#contributing">Contributing</a>
</p>

---

celspresso type-checks, evaluates and **formally verifies** [CEL](https://cel.dev) rules from Python. CEL is the expression language behind Kubernetes, Google Cloud IAM and Envoy. Business rules are usually tested on a handful of examples. celspresso checks them against *every* valid input, using your Pydantic models as the schema, and shows you a concrete counterexample when they're wrong.

```python
print(auto_refund.implies("order.total_cents <= 50000").counterexample)
# order.days_since_delivery = 0, order.status = 'damaged', order.tier = 'standard', order.total_cents = 50001
```

Every unit test passed. The prover found the gap in milliseconds: a damaged $500.01 order is auto-refunded with no cap. ([Full example below.](#quickstart))

> [!NOTE]
> celspresso is inspired by Google's post [*Securing the agentic era: introducing formal verification for CEL*](https://opensource.googleblog.com/2026/08/securing-the-agentic-era-introducing-formal-verification-for-cel.html).

## Highlights

- **Proofs, not samples.** Ask whether a rule can fire, always holds, implies a policy, or matches a refactor. You get `PROVED`, or `REFUTED` with a real counterexample.
- **Your models are the schema.** Pydantic models and dataclasses become CEL types. `ge`, `le`, `max_length`, `Literal` and `Enum` become facts the prover relies on.
- **A gate for rules you didn't write.** `check_rule` vets rules from customers, admin UIs or LLMs against the invariants you own, and explains every rejection.
- **Rules that compute values.** Prove what every result satisfies, including structs a rule builds and decision tables.
- **Behavioural code review.** `celspresso diff` shows what a rule change *does*, as concrete inputs whose answer flips, with Markdown and SARIF output for CI.
- **Fast and exact.** A Rust core with Z3. Typical proofs take milliseconds, evaluation takes about 10 µs, and the GIL is released while solving.

## Installation

> [!WARNING]
> celspresso is **pre-alpha**. It isn't on PyPI yet, and the API may change between commits.

Build from source. You need stable Rust. Z3 is downloaded and linked statically.

To use it in your project:

```sh
pip install "celspresso[pydantic] @ git+https://github.com/markberger/celspresso"
```

To work on it, you also need [uv](https://docs.astral.sh/uv/):

```sh
git clone https://github.com/markberger/celspresso && cd celspresso
uv sync --group dev
uv run maturin develop --release
```

## Quickstart

Describe your data with Pydantic, then compile a rule against it:

```python
from typing import Annotated, Literal
from pydantic import BaseModel, Field
from celspresso import Env

class Order(BaseModel):
    total_cents: Annotated[int, Field(ge=0)]
    days_since_delivery: Annotated[int, Field(ge=0, le=365)]
    status: Literal["delivered", "lost", "damaged"]
    tier: Literal["standard", "gold"]

env = Env(order=Order)
auto_refund = env.predicate("""
    order.status == 'lost'
    || (order.status == 'damaged' && order.days_since_delivery <= 30)
    || (order.tier == 'gold' && order.total_cents < 5000)
""")
```

Run it like any expression:

```python
order = Order(total_cents=1200, days_since_delivery=3, status="damaged", tier="standard")
print(auto_refund.evaluate({"order": order}))
# True
```

Then ask it questions no test suite can answer:

```python
# Finance's rule: never auto-refund more than $500.
verdict = auto_refund.implies("order.total_cents <= 50000")
print(verdict.status)
# Status.REFUTED
print(verdict.counterexample)
# order.days_since_delivery = 0, order.status = 'damaged', order.tier = 'standard', order.total_cents = 50001
```

Typos fail at compile time, not in production:

```text
>>> env.compile("order.totl_cents > 0")
CelTypeError: 1:1: undefined field 'totl_cents' on Order (did you mean 'total_cents'?)
  | order.totl_cents > 0
  | ^^^^^^^^^^^^^^^^
```

## Usage

### Ask questions about a rule

| Call | Question | Answer |
|---|---|---|
| `p.satisfiable()` | Can this ever be true? | `PROVED` with an example, or `REFUTED` |
| `p.always_true()` | Is it true for every valid input? | `PROVED`, or `REFUTED` with a counterexample |
| `a.implies(b)` | Whenever `a` holds, does `b`? | `PROVED`, or `REFUTED` with a counterexample |
| `a.equivalent(b)` | Do they agree on every input, errors included? | `PROVED`, or `REFUTED` with a counterexample |
| `a.diff(b)` | Where do they disagree? | one input per distinct reason, with both answers |
| `e.never_errors()` | Can evaluation fail (÷0, overflow, missing key)? | `PROVED`, or `REFUTED` with a counterexample |
| `e.bounds()` | What are its smallest and largest values? | a proved `[min, max]`, with an input for each |

A verdict's status always answers the question asked:
- `PROVED` means the property holds.
- `REFUTED` means it doesn't.
- `UNKNOWN` means the solver couldn't decide. Its `reason` says why.

`verdict.expect()` raises unless the status is `PROVED`.

Catch a refactor that changes behaviour. Here someone "tidies" `<= 30` into `< 30`:

```python
tidied = env.predicate(auto_refund.source.replace("<= 30", "< 30"))
print(auto_refund.equivalent(tidied).counterexample)
# order.days_since_delivery = 30, order.status = 'damaged', order.tier = 'standard', order.total_cents = 0
```

Review a proposed simplification as the cases it changes:

```python
looser = env.predicate("order.status != 'delivered' || (order.tier == 'gold' && order.total_cents < 10000)")
for case in auto_refund.diff(looser):
    print(case)
# when order.days_since_delivery = 31, order.status = 'damaged', order.tier = 'standard', order.total_cents = 0: false -> true
# when order.days_since_delivery = 31, order.status = 'damaged', order.tier = 'gold', order.total_cents = 5000: false -> true
# when order.days_since_delivery = 0, order.status = 'delivered', order.tier = 'gold', order.total_cents = 5000: false -> true
```

Bound what a computed value can be:

```python
fee = env.expr("order.tier == 'gold' ? 0 : (order.total_cents > 100000 ? 5000 : order.total_cents / 20 + 99)", int)
print(fee.bounds())
# [0, 5099]
```

### Vet rules you didn't write

When rules come from customers, operations teams or an LLM, `check_rule` decides whether to accept them. It checks that a rule:
- compiles;
- can fire;
- can't fail at runtime;
- never breaks the invariants you own.

```python
POLICY = {
    "refunds over $500 need a human": "order.total_cents <= 50000",
    "nothing is refunded after 90 days": "order.days_since_delivery <= 90",
}

print(env.check_rule("order.status == 'lost' || (order.tier == 'gold' && order.days_since_delivery <= 120)", POLICY))
# rejected:
# - violates 'refunds over $500 need a human' when order.days_since_delivery = 0, order.status = 'lost', order.tier = 'standard', order.total_cents = 50001
# - violates 'nothing is refunded after 90 days' when order.days_since_delivery = 91, order.status = 'lost', order.tier = 'standard'
```

Invariants keep a rule *safe*. A rule that refunds nothing is safe, though, so `must_allow` keeps it *useful*. A `Spec` bundles both, plus `examples` and `assumptions`, into one reusable value:

```python
from celspresso import Spec

spec = Spec(
    POLICY,
    must_allow={"small recent losses": "order.status == 'lost' && order.total_cents <= 10000 && order.days_since_delivery <= 30"},
)

print(env.check_rule("order.status == 'lost' && order.total_cents == 700 && order.days_since_delivery <= 90", spec))
# rejected:
# - too narrow: doesn't allow 'small recent losses', e.g. when order.days_since_delivery = 0, order.status = 'lost', order.total_cents = 0

print(env.check_rule("order.status == 'lost' && order.total_cents <= 20000 && order.days_since_delivery <= 60", spec))
# accepted: every check passed
```

`check_rule` also flags code that type-checks but can't be what was meant. For example, `order.tier == 'Gold'` is never true when the tier is `'standard'` or `'gold'`. Habits from other languages get a pointer to the CEL form: `and` → `&&`, `len(x)` → `size(x)`, `None` → `null`.

`report.ok` means *proved*. A check that comes back `UNKNOWN` is a problem, never a pass.

### Rules that compute a value

Many rules compute something: an amount, a queue name, or a decision with its parameters. A rule can return any type, including a struct it builds; declare the struct's class with `Env(structs=[...])`. `ensures` states what every result must satisfy, written over the inputs and `result`:

```python
class Decision(BaseModel):
    action: Literal["refund", "escalate", "deny"]
    amount_cents: int

env = Env(order=Order, structs=[Decision])
DECISIONS = Spec(
    returns=Decision,
    ensures={
        "never refund more than was paid": "result.amount_cents <= order.total_cents",
        "only refunds move money": "result.action == 'refund' || result.amount_cents == 0",
        "refunds over $500 need a human": "result.action != 'refund' || result.amount_cents <= 50000",
    },
)

print(env.check_rule("""
    order.status == 'lost'
        ? (order.total_cents <= 50000 ? Decision{action: 'refund', amount_cents: order.total_cents}
                                      : Decision{action: 'escalate', amount_cents: order.total_cents})
        : Decision{action: 'deny', amount_cents: 0}
""", DECISIONS))
# rejected:
# - violates ensures 'only refunds move money' when order.status = 'lost', order.total_cents = 50001: the result is Decision(action='escalate', amount_cents=50001)
```

A built result must also meet the constraints its class declares, such as `Literal` values, `ge`/`le`, lengths and patterns. Anything celspresso can't check, such as a validator function, makes the result `unverified`, never silently passed. [What's checked →](docs/reference.md#results)

### Decision tables

Logic with many cases is easier to write and review as a table. Each row is `when -> then`, and the first row that matches gives the result. `table.check(spec)` proves three things about the table:
- every input is decided;
- every row decides some input;
- with `unique=True`, no two rows overlap.

Then it checks the whole table against the spec, naming the row behind each counterexample:

```python
refunds = env.decision_table({
    "small loss":  ("order.status == 'lost' && order.total_cents <= 50000",
                    "Decision{action: 'refund', amount_cents: order.total_cents}"),
    "big loss":    ("order.status == 'lost'",
                    "Decision{action: 'escalate', amount_cents: 0}"),
    "gold lost":   ("order.status == 'lost' && order.tier == 'gold'",
                    "Decision{action: 'refund', amount_cents: order.total_cents}"),
    "late damage": ("order.status == 'damaged' && order.days_since_delivery > 30",
                    "Decision{action: 'deny', amount_cents: 0}"),
})

print(refunds.check(DECISIONS))
# rejected:
# - gold lost never decides anything: small loss and big loss catch every input it matches
# - no row matches when order.days_since_delivery = 0, order.status = 'delivered', order.tier = 'standard', order.total_cents = 0
```

Pass `default=...` to handle inputs no row matches. A table works anywhere a rule does: `env.check_rule`, `Spec.check` and `RuleSet`. [More on tables →](docs/reference.md#decision-tables)

### Let an LLM write rules, safely

`env.describe()` gives a model everything it needs in one block of text: variables, field types and constraints, functions, definitions, and a CEL cheat sheet. The report from `check_rule` is plain text too, so the two make a repair loop:

```python
spec = Spec(POLICY, must_allow=MUST_ALLOW, examples=golden_set)  # [(input, expected), ...]
prompt, feedback = env.describe(), ""
for _ in range(5):
    src = llm.draft_rule(prompt, policy_doc, feedback)  # your LLM call
    report = env.check_rule(src, spec)
    if report.ok:
        break
    feedback = str(report)
```

[`examples/credentialing.py`](examples/credentialing.py) is a complete example: an agent drafts provider-scheduling rules for a healthcare back office against compliance invariants.

### Rule files in CI

Rules that live in your repository can be checked from the command line. A rule file can be TOML, JSON, or YAML (YAML needs PyYAML). It names the variables' types and lists the rules and the invariants no rule may break:

```toml
# examples/refunds/rules.toml
# Check every rule:      celspresso check examples/refunds/rules.toml
# Review a change:       celspresso diff examples/refunds/rules.toml --against main --format markdown
vars = { order = "models:Order" }

[rules]
damaged = "order.status == 'damaged' && order.days_since_delivery <= 30 && order.total_cents <= 50000"
lost = "order.status == 'lost' && order.days_since_delivery <= 60 && order.total_cents <= 20000"

[invariants]   # what no rule may ever allow
capped = "order.total_cents <= 50000"
recent = "order.days_since_delivery <= 90"
```

`celspresso check` runs `check_rule` on every rule:

```console
$ celspresso check examples/refunds/rules.toml
examples/refunds/rules.toml:6: damaged: ok
examples/refunds/rules.toml:7: lost: ok
2 of 2 rules proved ok
```

`celspresso diff` compares each rule with its version at a git revision. Instead of a text diff, it reports what the change *does*. Suppose a pull request reorders `damaged` and loosens `lost` to `order.status != 'delivered' && order.days_since_delivery <= 60`:

```console
$ celspresso diff examples/refunds/rules.toml --against main
damaged: unchanged (rewritten, but proved equivalent)
lost: changed
  when order.days_since_delivery = 0, order.status = 'damaged', order.total_cents = 0: false -> true
  when order.days_since_delivery = 0, order.status = 'lost', order.total_cents = 20001: false -> true

checks on added and changed rules:
examples/refunds/rules.toml:7: lost: rejected
  - violates 'capped' when order.days_since_delivery = 0, order.status = 'damaged', order.total_cents = 50001
0 of 1 rules proved ok
```

Both commands take `--format markdown` for a pull-request comment, `json`, or `sarif` for GitHub code scanning. They exit with 0 when everything is proved, 1 when a rule is rejected or undecided, and 2 when the input can't be used. [Rule-file reference →](docs/reference.md#rule-files-and-the-cli)

## Why you can trust a verdict

- **Every counterexample is real.** It is replayed through the evaluator and validated by your Pydantic model before you see it.
- **`UNKNOWN` can't be mistaken for an answer.** `bool(verdict)` raises, and `verdict.reason` names the timeout or the construct that isn't modelled.
- **The language stays where the prover is exact.** celspresso accepts a subset of CEL: ints, strings, fixed-point decimals, dates and timestamps, bounded lists and maps, and regexes. Anything it can't decide exactly and quickly is a compile error that says what to write instead. That includes doubles, `sort` and time zones.
- **The semantics are CEL's.** Integers are 64-bit with overflow errors, division truncates toward zero, and `&&` and `||` absorb errors. `evaluate()` rejects inputs that break your schema, so a rule never runs on data its proofs don't cover.

## How it compares

| | Evaluate | Type-check | Prove and find counterexamples |
|---|:-:|:-:|:-:|
| [`common-expression-language`](https://pypi.org/project/common-expression-language/) | ✓ | | |
| [`cel-python`](https://github.com/cloud-custodian/cel-python) | ✓ | | |
| **celspresso** | ✓ | ✓ | ✓ |

A Rust core parses, type-checks and evaluates CEL, and encodes its exact semantics into [Z3](https://github.com/Z3Prover/z3). Proofs about numbers, enums, dates and string prefixes or suffixes typically take 2–20 ms. Rules that mix `contains` and regexes can take hundreds of milliseconds, and some regex questions time out as `UNKNOWN`, never with a wrong answer.

## Documentation

- **[Reference](docs/reference.md):**
  - types and the CEL subset;
  - result checks and decision tables;
  - custom functions, rule sets and errors;
  - the rule-file format and CLI.
- **[Examples](examples/):**
  - an LLM-drafted rule gate;
  - a rule file with its models.
- **[Known gaps](TECH_DEBT.md):** what isn't modelled yet, and why.

## Contributing

Issues and pull requests are welcome. A wrong verdict is the worst kind of bug: please report one with the smallest model and expression that reproduce it.

- **Run the gate.** `scripts/check.sh` runs every lint, type-check and test gate that CI runs.
- **Install the hooks** once:

  ```sh
  uv run prek install && ln -sf ../../scripts/pre-push .git/hooks/pre-push
  ```

  Commits then get file-hygiene, ruff and rustfmt fixes. Pushes run `scripts/check.sh --fast` on the pushed commit, and are refused while the tree has uncommitted files.
- **Getting changes in.** Changes reach `main` through pull requests. CI (`.github/workflows/ci.yml`) runs the full `scripts/check.sh` plus the tests on Python 3.10 and macOS, and must pass before a merge.

## License

[Apache-2.0](LICENSE)
