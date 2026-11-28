use super::presence::*;
use crate::Value;
use celspresso_check::{CelType, FieldDecl, Presence, StructDecl};
use std::collections::BTreeMap;

fn decl() -> StructDecl {
    let f = |name: &str, ty, presence| FieldDecl { name: name.into(), ty, constraints: Default::default(), presence };
    StructDecl {
        name: "M".into(),
        fields: vec![
            f("n", CelType::Int, Presence::Implicit),
            f("o", CelType::Int, Presence::Explicit),
            f("w", CelType::nullable(CelType::Int), Presence::Explicit),
            f("a", CelType::String, Presence::Explicit),
            f("b", CelType::Int, Presence::Explicit),
        ],
        oneofs: vec![("k".into(), vec!["a".into(), "b".into()])],
    }
}

#[test]
fn null_unsets_a_wrapper_but_not_a_scalar() {
    let sd = decl();
    let mut fields = BTreeMap::new();
    store_field(&sd, &mut fields, "w", Value::Int(1)).unwrap();
    store_field(&sd, &mut fields, "w", Value::Null).unwrap();
    assert!(!fields.contains_key("w"));
    assert!(store_field(&sd, &mut fields, "n", Value::Null).is_err());
    assert!(store_field(&sd, &mut fields, "o", Value::Null).is_err());
}

#[test]
fn a_oneof_keeps_the_last_member_set() {
    let sd = decl();
    let mut fields = BTreeMap::new();
    store_field(&sd, &mut fields, "a", Value::String("x".into())).unwrap();
    store_field(&sd, &mut fields, "b", Value::Int(0)).unwrap();
    assert_eq!(fields.keys().collect::<Vec<_>>(), ["b"]);
}

#[test]
fn zero_by_bits() {
    assert!(is_zero(&Value::Double(0.0)));
    assert!(!is_zero(&Value::Double(-0.0)));
    assert!(is_zero(&Value::Int(0)));
    assert!(!is_zero(&Value::Bool(true)));
}
