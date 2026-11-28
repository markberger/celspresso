"""Protobuf field presence: implicit and explicit fields, and oneofs.

The evaluator and the verifier must agree on what an unset field reads as and on
what `has()` returns, or a proof can disagree with evaluation.
"""

from __future__ import annotations

import pytest

from celspresso import CelTypeError, Env, Status
from celspresso.schema import Constraints, Field, Struct, T

INNER = Struct("p.Inner", [Field("n", T.int, presence="implicit")])
MSG = Struct(
    "p.Msg",
    [
        Field("count", T.int, Constraints(ge=0), presence="implicit"),
        Field("name", T.string, presence="implicit"),
        Field("tags", T.list(T.string), Constraints(max_length=3), presence="implicit"),
        Field("opt", T.int, Constraints(ge=5), presence="explicit"),
        Field("child", T.struct("p.Inner"), presence="explicit"),
        Field("wrap", T.nullable(T.int), presence="explicit"),
        Field("a", T.string, presence="explicit"),
        Field("b", T.int, presence="explicit"),
    ],
    oneofs={"kind": ["a", "b"]},
)


@pytest.fixture(scope="module")
def env() -> Env:
    return Env(structs=[INNER, MSG], m=T.struct("p.Msg"))


def ev(env: Env, src: str, m: dict | None = None):
    return env.compile(src).evaluate({"m": {} if m is None else m})


def verdict(env: Env, src: str):
    return env.predicate(src).always_true()


@pytest.mark.parametrize(
    ("src", "want"),
    [
        ("has(m.count)", False),
        ("m.count", 0),
        ("m.name", ""),
        ("has(m.opt)", False),
        ("m.opt", 0),
        ("has(m.child)", False),
        ("m.child.n", 0),
        ("m.wrap == null", True),
        ("m.?opt.hasValue()", False),
        ("m.?count.hasValue()", False),
    ],
)
def test_unset_fields_read_as_defaults(env, src, want):
    assert ev(env, src) == want


@pytest.mark.parametrize(
    ("src", "want"),
    [
        ("has(m.count)", True),
        ("has(m.opt)", True),
        ("has(m.child)", True),  # set to an empty message is still set
        ("has(m.wrap)", True),  # set to 0 is still set
        ("has(m.a)", True),
        ("has(m.b)", False),
        ("m.?opt.orValue(-1)", 7),
    ],
)
def test_set_fields(env, src, want):
    m = {"count": 3, "opt": 7, "child": {}, "wrap": 0, "a": "x"}
    assert ev(env, src, m) == want


def test_implicit_zero_is_unset(env):
    assert (
        ev(env, "has(m.count) || has(m.name) || has(m.tags)", {"count": 0, "name": "", "tags": []}) is False
    )


def test_none_means_unset_for_explicit_fields(env):
    assert (
        ev(env, "has(m.opt) || has(m.wrap) || has(m.child)", {"opt": None, "wrap": None, "child": None})
        is False
    )


def test_input_may_set_only_one_oneof_member(env):
    with pytest.raises(ValueError, match="oneof kind"):
        ev(env, "m.count", {"a": "x", "b": 1})


@pytest.mark.parametrize(
    "src",
    [
        "p.Msg{count: 0}.count == 0 && !has(p.Msg{count: 0}.count)",
        "!has(p.Msg{}.opt) && has(p.Msg{opt: 0}.opt)",
        "!has(p.Msg{wrap: null}.wrap) && has(p.Msg{wrap: 0}.wrap)",
        # setting a oneof member unsets the others: the last one wins
        "has(p.Msg{a: 'x', b: 1}.b) && !has(p.Msg{a: 'x', b: 1}.a)",
        "p.Msg{a: 'x', b: 1}.a == ''",
        # equality is protobuf equality: implicit zero equals unset, explicit doesn't
        "p.Msg{} == p.Msg{count: 0}",
        "p.Msg{} != p.Msg{opt: 0}",
        "p.Msg{} != p.Msg{child: p.Inner{}}",
    ],
)
def test_literals(env, src):
    assert ev(env, src) is True
    assert verdict(env, src).status == Status.PROVED


@pytest.mark.parametrize(
    "src",
    [
        "!has(m.opt) || m.opt >= 5",  # constraints hold while the field is set
        "!has(m.opt) ? m.opt == 0 : true",
        "has(m.count) == (m.count != 0)",
        "has(m.tags) == (size(m.tags) > 0)",
        "!(has(m.a) && has(m.b))",
        "has(m.wrap) == (m.wrap != null)",
        "!has(m.child) ? m.child.n == 0 : true",
        "m.?opt.orValue(5) >= 5",
        "m.count >= 0",
    ],
)
def test_proved(env, src):
    v = verdict(env, src)
    assert v.status == Status.PROVED, v


@pytest.mark.parametrize(
    "src",
    [
        "m.opt >= 5",  # unset reads 0, below the constraint
        "!has(m.child)",
        "has(m.count)",
        "m == p.Msg{}",
        "!has(m.b)",
    ],
)
def test_refuted_with_a_counterexample_that_evaluates(env, src):
    v = verdict(env, src)
    assert v.status == Status.REFUTED, v
    # the witness is a real input: evaluating it gives false
    assert ev(env, src, v.counterexample["m"]) is False


def test_counterexample_omits_unset_explicit_fields(env):
    v = verdict(env, "m.opt >= 5")
    m = v.counterexample["m"]
    assert "opt" not in m
    assert not ("a" in m and "b" in m)


def test_implicit_needs_a_type_with_a_zero():
    with pytest.raises((TypeError, ValueError), match="implicit"):
        Struct("p.Bad", [Field("x", T.struct("p.Inner"), presence="implicit")])


@pytest.mark.parametrize(
    ("oneofs", "match"),
    [
        ({"k": ["nope"]}, "nope"),
        ({"k": ["count"]}, "explicit"),
        ({"k": ["a"], "j": ["a"]}, "a"),
    ],
)
def test_oneof_members_are_checked(oneofs, match):
    fields = [Field("count", T.int, presence="implicit"), Field("a", T.string, presence="explicit")]
    with pytest.raises((TypeError, ValueError), match=match):
        Struct("p.Bad", fields, oneofs=oneofs)


def test_literal_may_omit_implicit_and_explicit_fields(env):
    # only declared fields must be given in a literal
    assert env.compile("p.Msg{}.count").evaluate({"m": {}}) == 0


def test_declared_fields_still_must_be_given():
    s = Struct("p.D", [Field("x", T.int)])
    with pytest.raises(Exception, match="x"):
        Env(structs=[s]).compile("p.D{}")


def test_null_for_an_int_field_is_a_type_error(env):
    with pytest.raises(CelTypeError):
        env.compile("p.Msg{count: null}")


@pytest.mark.parametrize(
    "fields",
    [
        [Field("d", T.date, presence="explicit")],
        [Field("p", T.struct("p.Req"), presence="explicit")],
    ],
)
def test_explicit_needs_a_type_with_a_default(fields):
    # reading the unset field would be an evaluation error the prover can't see
    req = Struct("p.Req", [Field("x", T.int)])
    with pytest.raises(ValueError, match="explicit presence"):
        Env(structs=[req, Struct("p.Bad", fields)])


NODE = Struct(
    "p.Node",
    [Field("v", T.int, presence="explicit"), Field("next", T.struct("p.Node"), presence="explicit")],
)
DEEP = Struct(
    "p.Deep",
    [
        Field("k", T.int, Constraints(ge=3), presence="explicit"),
        Field("j", T.int, presence="implicit"),
        Field("b", T.bytes, presence="explicit"),
    ],
)
TOP = Struct("p.Top", [Field("sub", T.struct("p.Deep"), presence="explicit")])


@pytest.mark.parametrize(
    "src",
    [
        "p.Node{v: 1}.v == 1",
        "p.Node{}.v == 0",
        "!has(p.Node{}.next.next)",
        "has(n.next) || n.next.v == 0",
        "has(n.next) || !has(n.next.v)",
        "has(n.next.next) || n.next.next.v == 0",
        "(has(n.next) || has(k.next)) || n.next == k.next",
        "has(t.sub) || t.sub.k == 0",
        "has(t.sub) || t.sub.j == 0",
        "has(t.sub) || !has(t.sub.k)",
        "p.Node{} == p.Node{}",
    ],
)
def test_recursive_and_nested_defaults_prove(src):
    env = Env(structs=[NODE, DEEP, TOP], n=T.struct("p.Node"), k=T.struct("p.Node"), t=T.struct("p.Top"))
    v = env.predicate(src).always_true()
    assert v.status == Status.PROVED, v


@pytest.mark.parametrize(
    "src",
    [
        "has(n.next) || n.next.v == 1",
        "!has(n.next.next.v)",
        "n.next.next.v == 0",
        "has(t.sub) || t.sub.k == 3",
        "!has(t.sub) || t.sub.k >= 4",
        "n == k",
    ],
)
def test_recursive_and_nested_refutations_evaluate(src):
    env = Env(structs=[NODE, DEEP, TOP], n=T.struct("p.Node"), k=T.struct("p.Node"), t=T.struct("p.Top"))
    v = env.predicate(src).always_true()
    assert v.status == Status.REFUTED, v
    assert env.compile(src).evaluate(dict(v.counterexample)) is False
