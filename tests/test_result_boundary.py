"""A result a rule builds must become a Python value: check_rule proves it meets what
its class's own validation requires, or says it can't."""

import dataclasses
import enum
from typing import Annotated, Literal

import pytest
from pydantic import AfterValidator, BaseModel, ConfigDict, Field, field_validator, model_validator

from celspresso import Env, RuleCheck, Spec


class Order(BaseModel):
    total: Annotated[int, Field(ge=0, le=100_000)]


def kinds(r: RuleCheck) -> list[str]:
    return [p.kind for p in r.problems]


def check(cls: type, rule: str) -> RuleCheck:
    return Env(o=Order, structs=[cls]).check_rule(rule, Spec(returns=cls))


class Keyed(BaseModel):
    m: Annotated[dict[Literal["a", "b"], int], Field(max_length=2)]


class Flag(BaseModel):
    ok: Literal[True]


class Step(BaseModel):
    n: Annotated[int, Field(multiple_of=5)]


class Tags(BaseModel):
    s: Annotated[set[int], Field(min_length=2, max_length=3)]
    t: set[int]


def test_map_keys_bool_literals_and_multiples_are_checked() -> None:
    assert check(Keyed, "Keyed{m: {'a': 1}}").ok
    r = check(Keyed, "Keyed{m: {'zzz': 1}}")
    assert kinds(r) == ["violates"]
    assert "each key of the result.m is one of" in str(r)
    assert check(Flag, "Flag{ok: o.total >= 0}").ok
    assert "the result.ok is true must hold" in str(check(Flag, "Flag{ok: o.total > 0}"))
    assert check(Step, "Step{n: o.total * 5}").ok
    assert "the result.n is a multiple of 5 must hold" in str(check(Step, "Step{n: o.total}"))
    # map keys are assumed of inputs too (the other checks never are)
    env = Env(k=Keyed)
    assert env.predicate("'a' in k.m").satisfiable().proved
    assert env.predicate("!('zzz' in k.m)").always_true().proved
    assert env.predicate("k.m.all(x, x.size() == 1)").always_true().proved
    # a multiple_of input isn't assumed, so a witness may break it: reported, not trusted
    assert "fails model validation" in str(Env(s=Step).predicate("s.n == 3").satisfiable())


def test_keys_is_a_public_constraint() -> None:
    from celspresso.schema import Constraints, Field, Struct, T

    def box(tp: T, cons: Constraints) -> Struct:
        return Struct("Box", [Field("m", tp, cons)])

    two = Constraints(max_length=3, keys=Constraints(max_length=2))
    env = Env(b=T.struct("Box"), structs=[box(T.map(T.string, T.int), two)])
    assert env.predicate("b.m.all(k, k.size() <= 2)").always_true().proved
    with pytest.raises(ValueError, match="key"):
        env.compile("b").evaluate({"b": {"m": {"abc": 1}}})
    with pytest.raises(TypeError, match="keys"):
        Env(b=T.struct("Box"), structs=[box(T.int, Constraints(keys=Constraints(max_length=1)))])


def test_what_cant_be_checked_is_unverified_not_accepted() -> None:
    # a set's min_length holds only after duplicates collapse
    r = check(Tags, "Tags{s: [1, 2], t: [1, 1]}")
    assert kinds(r) == ["unverified"]
    assert "a set with min_length" in str(r)

    class Validated(BaseModel):
        n: int

        @field_validator("n")
        @classmethod
        def positive(cls, v: int) -> int:
            if v < 0:
                raise ValueError("negative")
            return v

    r = check(Validated, "Validated{n: o.total}")
    assert kinds(r) == ["unverified"]
    assert "field validators" in str(r)

    class Wrapped(BaseModel):
        n: Annotated[int, AfterValidator(lambda v: v)]

    assert "AfterValidator" in str(check(Wrapped, "Wrapped{n: 1}"))

    @dataclasses.dataclass
    class Posted:
        n: int

        def __post_init__(self) -> None:
            assert self.n >= 0

    assert "__post_init__" in str(check(Posted, "Posted{n: 1}"))


class Color(enum.Enum):
    R = "r"
    G = "g"


class Aliased(BaseModel):
    action: str = Field(alias="Action")


class Strict(BaseModel):
    model_config = ConfigDict(strict=True)
    c: Color


def test_aliased_and_strict_models_decode() -> None:
    env = Env(o=Order, structs=[Aliased, Strict])
    assert env.compile("Aliased{action: 'refund'}").evaluate({"o": {"total": 1}}) == Aliased(Action="refund")
    assert env.compile("Strict{c: 'r'}").evaluate({"o": {"total": 1}}) == Strict(c=Color.R)
    # and a witness for an aliased input decodes too
    v = Env(a=Aliased).predicate("a.action == 'x'").satisfiable()
    assert v.proved
    assert v.witness is not None
    assert v.witness.to_python()["a"] == Aliased(Action="x")


def test_review_round_one_cases_are_unverified_or_checked() -> None:
    import decimal

    import annotated_types as at
    from pydantic import GetPydanticSchema, StringConstraints
    from pydantic_core import core_schema

    class Cents(BaseModel):
        d: Annotated[decimal.Decimal, Field(max_digits=6, decimal_places=2, multiple_of=5)]

    class Nickel(BaseModel):
        d: Annotated[
            decimal.Decimal, Field(max_digits=6, decimal_places=2, multiple_of=decimal.Decimal("0.05"))
        ]

    # 5 means 5.00, i.e. 500 units; 0.05 is 5 units
    assert "multiple of 500" in str(check(Cents, "Cents{d: 100}"))
    assert check(Cents, "Cents{d: 500}").ok
    assert check(Nickel, "Nickel{d: o.total * 5}").ok
    assert "multiple of 5 must hold" in str(check(Nickel, "Nickel{d: 101}"))

    class Pred(BaseModel):
        n: Annotated[int, at.Predicate(lambda v: v > 10)]

    class Schemed(BaseModel):
        n: Annotated[
            int, GetPydanticSchema(lambda t, h: core_schema.no_info_after_validator_function(int, h(t)))
        ]

    class Stripped(BaseModel):
        s: Annotated[str, StringConstraints(strip_whitespace=True, min_length=1)]

    class Short(BaseModel):
        model_config = ConfigDict(str_max_length=2)
        s: str

    class Posted(BaseModel):
        n: int

        def model_post_init(self, context: object) -> None:
            raise ValueError("no")

    for cls, rule, why in [
        (Pred, "Pred{n: 1}", "Predicate"),
        (Schemed, "Schemed{n: 1}", "GetPydanticSchema"),
        (Stripped, "Stripped{s: ' '}", "strip_whitespace"),
        (Short, "Short{s: 'abc'}", "str_max_length"),
        (Posted, "Posted{n: 1}", "model_post_init"),
    ]:
        r = check(cls, rule)
        assert kinds(r) == ["unverified"], (cls, str(r))
        assert why in str(r)

    class Private(BaseModel):  # private attributes alone don't make a model unverifiable
        n: int
        _cache: int = 0

    assert check(Private, "Private{n: 1}").ok


def test_celspresso_constraints_as_metadata_keep_keys() -> None:
    from celspresso.schema import Constraints

    @dataclasses.dataclass
    class Bag:
        m: Annotated[dict[str, int], Constraints(max_length=2, keys=Constraints(one_of=("a", "b")))]

    env = Env(b=Bag)
    assert env.predicate("!('z' in b.m)").always_true().proved
    assert "each key of the result.m" in str(
        Env(structs=[Bag]).check_rule("Bag{m: {'z': 1}}", Spec(returns=Bag))
    )


def test_review_round_two_cases() -> None:
    import re

    import pydantic.dataclasses as pdc
    from pydantic import conint

    class Con(BaseModel):  # conint's None placeholders aren't unmodelled metadata
        n: conint(ge=0, le=10)  # type: ignore[valid-type]
        d: Annotated[int, "a doc string"]

    assert check(Con, "Con{n: 3, d: 1}").ok

    @pdc.dataclass
    class PD:
        s: str

    @pdc.dataclass(config=ConfigDict(str_to_lower=True))
    class Lower:
        s: str

    assert check(PD, "PD{s: 'a'}").ok
    assert "str_to_lower" in str(check(Lower, "Lower{s: 'ABC'}"))

    @dataclasses.dataclass(init=False)
    class OwnInit:
        n: int

        def __init__(self, n: int) -> None:
            self.n = n * 2

    @dataclasses.dataclass
    class Later:
        n: int
        m: int = dataclasses.field(default=7, init=False)

    class Flagged(BaseModel):
        s: Annotated[str, Field(pattern=re.compile("abc", re.I))]

    class Hooked(BaseModel):
        n: int

        @classmethod
        def model_validate(cls, *a: object, **k: object) -> "Hooked":  # type: ignore[override]
            return cls(n=2)

    for cls, rule, why in [
        (OwnInit, "OwnInit{n: 3}", "__init__"),
        (Later, "Later{n: 1, m: 99}", "init=False"),
        (Flagged, "Flagged{s: 'abc'}", "pattern"),
        (Hooked, "Hooked{n: 1}", "model_validate"),
    ]:
        r = check(cls, rule)
        assert kinds(r) == ["unverified"], (cls, str(r))
        assert why in str(r)
    # a compiled pattern isn't assumed of inputs (Pydantic runs it with Python's flags)
    assert "fails model validation" in str(Env(f=Flagged).predicate("f.s == 'x'").satisfiable())

    class Inner(BaseModel):
        model_config = ConfigDict(frozen=True)
        k: int

    class Uniq(BaseModel):
        s: Annotated[frozenset[Inner], Field(max_length=3)]

    assert check(Uniq, "Uniq{s: [Inner{k: 1}, Inner{k: 2}]}").ok
    assert "has no duplicates" in str(check(Uniq, "Uniq{s: [Inner{k: 1}, Inner{k: 1}]}"))


def test_a_decode_never_swaps_fields_through_aliases() -> None:
    import pydantic.dataclasses as pdc
    from pydantic import AliasChoices

    class Swap(BaseModel):
        a: int = Field(alias="b")
        b: int = Field(alias="a")

    class Choice(BaseModel):
        x: int = Field(validation_alias=AliasChoices("y", "z"))
        y: int

    @pdc.dataclass
    class PSwap:
        a: int = Field(alias="b")
        b: int = Field(alias="a")

    for cls, rule, want in [
        (Swap, "Swap{a: 1, b: 2}", {"a": 1, "b": 2}),
        (Choice, "Choice{x: 1, y: 2}", {"x": 1, "y": 2}),
        (PSwap, "PSwap{a: 1, b: 2}", {"a": 1, "b": 2}),
    ]:
        env = Env(o=Order, structs=[cls])
        assert env.check_rule(rule, Spec(returns=cls, examples=[({"o": {"total": 0}}, want)])).ok
        got = env.compile(rule).evaluate({"o": {"total": 0}})
        assert {k: getattr(got, k) for k in want} == want


def test_pydantic_dataclasses_decode_like_models() -> None:
    import pydantic.dataclasses as pdc

    @pdc.dataclass(config=ConfigDict(strict=True))
    class PStrict:
        c: Color
        s: frozenset[int]

    @pdc.dataclass
    class PAliased:
        a: int = Field(alias="A")

    env = Env(o=Order, structs=[PStrict, PAliased])
    assert env.compile("PStrict{c: 'r', s: [1]}").evaluate({"o": {"total": 0}}) == PStrict(
        c=Color.R, s=frozenset({1})
    )
    assert env.compile("PAliased{a: 1}").evaluate({"o": {"total": 0}}).a == 1


def test_a_set_of_unhashable_structs_must_be_empty() -> None:
    class Item(BaseModel):
        k: int

    class Bag(BaseModel):
        s: frozenset[Item]

    env = Env(o=Order, structs=[Bag, Item])
    r = env.check_rule("Bag{s: [Item{k: 1}]}", Spec(returns=Bag))
    assert kinds(r) == ["violates"]
    assert "isn't hashable" in str(r)
    assert env.check_rule("Bag{s: []}", Spec(returns=Bag)).ok


def test_inputs_dont_assume_constraints_code_may_undo() -> None:
    from pydantic import BeforeValidator, model_validator

    class Hid(BaseModel):
        n: Annotated[int, Field(le=5), AfterValidator(lambda v: v * 10)]
        m: Annotated[int, Field(le=5), BeforeValidator(lambda v: v)]

    env = Env(h=Hid)
    assert not env.predicate("h.n <= 5").always_true().proved
    assert env.compile("h.n").evaluate({"h": Hid(n=1, m=1)}) == 10
    # a before-validator runs before the checks, so they still hold
    assert env.predicate("h.m <= 5").always_true().proved

    class Mut(BaseModel):
        n: Annotated[int, Field(le=5)]
        k: Annotated[int, Field(le=5)]

        @model_validator(mode="after")
        def bump(self) -> "Mut":
            self.n = 99
            return self

    assert not Env(m=Mut).predicate("m.n <= 5").always_true().proved

    class FieldV(BaseModel):
        n: Annotated[int, Field(le=5)]
        k: Annotated[int, Field(le=5)]

        @field_validator("n")
        @classmethod
        def double(cls, v: int) -> int:
            return v * 2

    env = Env(f=FieldV)
    assert not env.predicate("f.n <= 5").always_true().proved
    assert env.predicate("f.k <= 5").always_true().proved


def test_a_static_model_validate_is_unverified_not_a_crash() -> None:
    class Odd(BaseModel):
        n: int

        @staticmethod
        def model_validate(obj: object, **kw: object) -> "Odd":  # type: ignore[override]
            return Odd.model_construct(n=1)

    r = check(Odd, "Odd{n: 2}")
    assert kinds(r) == ["unverified"]
    assert "model_validate" in str(r)


def test_patterns_pydantic_reads_differently_are_unverified() -> None:
    class P(BaseModel):
        pos: Annotated[str, Field(pattern=r"^[0-9]{3}\s[a-z]$")]

    class N(BaseModel):
        neg: Annotated[str, Field(pattern=r"^\S$")]

    class C(BaseModel):
        cls: Annotated[str, Field(pattern=r"^[^\s]$")]

    # (\d and \w are refused in schema patterns already: as Unicode they are slow to solve)
    # a positive class only grows under Unicode, so CEL's answer holds for Pydantic
    assert check(P, "P{pos: '123 a'}").ok
    for cls, rule in [(N, "N{neg: 'a'}"), (C, "C{cls: 'a'}")]:
        r = check(cls, rule)
        assert kinds(r) == ["unverified"], str(r)
        assert "as Unicode and CEL as ASCII" in str(r)


def test_returns_constrains_a_true_false_rule_too() -> None:
    class In(BaseModel):
        x: int

    r = Env(i=In).check_rule("i.x > 0", Spec(returns=Literal[True]))
    assert [p.kind for p in r.problems] == ["violates"], str(r)
    assert Env(i=In).check_rule("i.x > 0 || true", Spec(returns=Literal[True])).ok


def test_a_set_of_structs_with_their_own_equality_is_unchecked() -> None:
    @dataclasses.dataclass(frozen=True)
    class Item:
        a: int
        b: int = dataclasses.field(compare=False)

    class S(BaseModel):
        items: frozenset[Item]

    src = "S{items: [Item{a: 1, b: 1}, Item{a: 1, b: 2}]}"
    r = Env(s=S).check_rule(src, Spec(returns=S, ensures={"two": "size(result.items) == 2"}))
    assert not r.ok
    assert "unverified" in [p.kind for p in r.problems], str(r)


def test_a_parent_validator_loosens_what_its_children_assume() -> None:
    class Inner(BaseModel):
        x: int = Field(ge=0)

    class Outer(BaseModel):
        inner: Inner

        @model_validator(mode="after")
        def mut(self) -> "Outer":
            self.inner.x = -5
            return self

    assert not Env(o=Outer).predicate("o.inner.x >= 0").always_true().proved

    class Wrapped(BaseModel):
        inner: Annotated[Inner, AfterValidator(lambda v: v)]

    assert not Env(w=Wrapped).predicate("w.inner.x >= 0").always_true().proved


def test_unvalidated_defaults_are_not_assumed() -> None:
    class Bad(BaseModel):
        x: int = Field(default=-1, ge=0)

    class Good(BaseModel):
        x: int = Field(default=1, ge=0)

    class Checked(BaseModel):
        x: int = Field(default=-1, ge=0, validate_default=True)

    # the only counterexample is the default itself, which a witness (all fields given) can't be
    assert not Env(d=Bad).predicate("d.x >= 0").always_true().proved
    assert Env(d=Good).predicate("d.x >= 0").always_true().proved
    assert Env(d=Checked).predicate("d.x >= 0").always_true().proved


def test_a_dataclass_with_an_initvar_is_unchecked() -> None:
    @dataclasses.dataclass
    class WithInit:
        a: int
        b: dataclasses.InitVar[int]

    r = Env(w=WithInit).check_rule("WithInit{a: 1}", Spec(returns=WithInit))
    assert [p.kind for p in r.problems] == ["unverified"], str(r)
