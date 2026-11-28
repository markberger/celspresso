//! Field presence: what a struct field reads as, and whether `has()` counts it as set.
//!
//! A struct value stores every field with [`Presence::Declared`] or
//! [`Presence::Implicit`], and a field with [`Presence::Explicit`] only while it is set
//! (never as null). Struct equality compares stored fields, so it is protobuf equality:
//! an explicit field set to its default differs from one that is unset.

use crate::value::{StructValue, Value};
use celspresso_check::{CelType, Presence, Schema, StructDecl};
use std::collections::BTreeMap;
use std::sync::Arc;

/// The value of an unset field of type `t`: the zero value, an empty message, or null.
/// `None` for a type without one (a struct with a field that must be set).
pub fn default_value(t: &CelType, schema: &Schema) -> Option<Value> {
    Some(match t {
        CelType::Bool => Value::Bool(false),
        CelType::Int => Value::Int(0),
        CelType::Uint => Value::Uint(0),
        CelType::Double => Value::Double(0.0),
        CelType::String => Value::String(Arc::from("")),
        CelType::Bytes => Value::Bytes(Arc::from(&[][..])),
        CelType::List(_) => Value::list(vec![]),
        CelType::Map(..) => Value::Map(Arc::new(BTreeMap::new())),
        CelType::Timestamp => Value::Timestamp(0),
        CelType::Duration => Value::Duration(0),
        CelType::Nullable(_) | CelType::Null => Value::Null,
        CelType::Struct(name) => return empty_struct(schema.structs.get(name)?, schema).map(|s| Value::Struct(Arc::new(s))),
        _ => return None,
    })
}

/// A struct with no field set: implicit fields hold their zero value, nullable declared
/// fields null. `None` if a declared field must be set.
pub fn empty_struct(sd: &StructDecl, schema: &Schema) -> Option<StructValue> {
    let mut fields = BTreeMap::new();
    for f in &sd.fields {
        match f.presence {
            Presence::Explicit => {}
            Presence::Implicit => {
                fields.insert(f.name.clone(), default_value(&f.ty, schema)?);
            }
            Presence::Declared if matches!(f.ty, CelType::Nullable(_)) => {
                fields.insert(f.name.clone(), Value::Null);
            }
            Presence::Declared => return None,
        }
    }
    Some(StructValue { type_name: sd.name.clone(), fields })
}

/// Whether `v` is its type's zero value, which an implicit field holds when unset.
/// A double counts by its bits, as protobuf does: -0.0 is set.
pub fn is_zero(v: &Value) -> bool {
    match v {
        Value::Bool(b) => !b,
        Value::Int(i) => *i == 0,
        Value::Uint(u) => *u == 0,
        Value::Double(d) => d.to_bits() == 0,
        Value::String(s) => s.is_empty(),
        Value::Bytes(b) => b.is_empty(),
        Value::List(l) => l.is_empty(),
        Value::Map(m) => m.is_empty(),
        Value::Timestamp(t) => *t == 0,
        Value::Duration(d) => *d == 0,
        _ => false,
    }
}

/// `has(s.field)`. `None` if the struct has no such field.
pub fn has_field(sd: Option<&StructDecl>, s: &StructValue, field: &str) -> Option<bool> {
    let stored = s.fields.get(field);
    let presence = match sd {
        Some(sd) => sd.field(field)?.presence,
        // a struct the schema doesn't declare (only in tests): what is stored is set
        None => Presence::Declared,
    };
    Some(match presence {
        Presence::Declared => stored.is_some_and(|v| !matches!(v, Value::Null)),
        Presence::Implicit => stored.is_some_and(|v| !is_zero(v)),
        Presence::Explicit => stored.is_some_and(|v| !matches!(v, Value::Null)),
    })
}

/// `s.field`: the stored value, or the default of an unset field. `Err` names why there
/// is none.
pub fn read_field(sd: Option<&StructDecl>, s: &StructValue, field: &str, schema: &Schema) -> Result<Value, String> {
    if let Some(v) = s.fields.get(field) {
        return Ok(v.clone());
    }
    match sd.and_then(|sd| sd.field(field)) {
        Some(f) if f.presence != Presence::Declared => {
            default_value(&f.ty, schema).ok_or_else(|| format!("field '{field}' is unset and its type {} has no default", f.ty))
        }
        _ => Err(format!("no such field '{field}'")),
    }
}

/// Store `v` in a struct being built: an explicit field set to null is unset, and
/// setting a oneof member unsets the others. `Err` if `v` is null and the field can't
/// hold or be unset by it (a scalar, list or map), which only an unchecked expression
/// can attempt.
pub fn store_field(sd: &StructDecl, fields: &mut BTreeMap<String, Value>, field: &str, v: Value) -> Result<(), String> {
    let decl = sd.field(field);
    let explicit = decl.is_some_and(|f| f.presence == Presence::Explicit);
    if matches!(v, Value::Null) {
        let takes_null = decl.is_none_or(|f| match &f.ty {
            CelType::Nullable(_) | CelType::Null | CelType::Dyn => true,
            CelType::Struct(_) | CelType::Timestamp | CelType::Duration => explicit,
            _ => false,
        });
        if !takes_null {
            return Err(format!("field '{field}' can't be set to null"));
        }
    }
    if let Some((_, members)) = sd.oneof_of(field) {
        for m in members {
            fields.remove(m);
        }
    }
    if explicit && matches!(v, Value::Null) {
        fields.remove(field);
    } else {
        fields.insert(field.to_string(), v);
    }
    Ok(())
}
