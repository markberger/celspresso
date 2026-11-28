//! The conformance suite's protobuf messages as celspresso structs and values.
//!
//! Each message becomes a struct declaration whose fields carry protobuf presence:
//! repeated, map and proto3 scalar fields are implicit; message, `optional`, oneof and
//! proto2 fields are explicit. A message value stores an explicit field only when it is
//! set, as celspresso's evaluator does.

use celspresso_check::{CelType, FieldDecl, Presence, Schema, StructDecl};
use celspresso_eval::{Key, StructValue, Value};
use prost_reflect::{DescriptorPool, DynamicMessage, FieldDescriptor, Kind, MapKey, MessageDescriptor, Value as PV};
use std::collections::BTreeMap;
use std::sync::{Arc, OnceLock};

const DESCRIPTORS: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/cel_spec.bin"));

pub fn pool() -> &'static DescriptorPool {
    static POOL: OnceLock<DescriptorPool> = OnceLock::new();
    POOL.get_or_init(|| DescriptorPool::decode(DESCRIPTORS).expect("descriptor set"))
}

/// Declare every test message (`cel.expr.conformance.proto2/3`, nested ones included).
pub fn declare_messages(schema: &mut Schema) {
    for md in pool().all_messages() {
        if md.is_map_entry() || !md.full_name().starts_with("cel.expr.conformance.proto") {
            continue;
        }
        let fields = md
            .fields()
            .map(|fd| FieldDecl {
                name: fd.name().to_string(),
                ty: field_type(&fd),
                constraints: Default::default(),
                presence: presence(&fd),
            })
            .collect();
        let oneofs = md
            .oneofs()
            .filter(|o| !o.is_synthetic())
            .map(|o| (o.name().to_string(), o.fields().map(|f| f.name().to_string()).collect()))
            .collect();
        let name = md.full_name().to_string();
        schema.structs.insert(name.clone(), StructDecl { name, fields, oneofs });
    }
}

fn presence(fd: &FieldDescriptor) -> Presence {
    if fd.is_list() || fd.is_map() {
        Presence::Implicit
    } else if fd.supports_presence() {
        Presence::Explicit
    } else {
        Presence::Implicit
    }
}

/// The CEL type of a message type by name, for well-known types and test messages.
pub fn message_type(name: &str) -> Option<CelType> {
    let prim = |t| CelType::Nullable(Box::new(t));
    Some(match name {
        "google.protobuf.Timestamp" => CelType::Timestamp,
        "google.protobuf.Duration" => CelType::Duration,
        "google.protobuf.BoolValue" => prim(CelType::Bool),
        "google.protobuf.Int32Value" | "google.protobuf.Int64Value" => prim(CelType::Int),
        "google.protobuf.UInt32Value" | "google.protobuf.UInt64Value" => prim(CelType::Uint),
        "google.protobuf.FloatValue" | "google.protobuf.DoubleValue" => prim(CelType::Double),
        "google.protobuf.StringValue" => prim(CelType::String),
        "google.protobuf.BytesValue" => prim(CelType::Bytes),
        "google.protobuf.Value" | "google.protobuf.Struct" | "google.protobuf.ListValue" | "google.protobuf.Any" => CelType::Dyn,
        n if n.starts_with("cel.expr.conformance.proto") => CelType::Struct(n.to_string()),
        _ => return None,
    })
}

fn kind_type(kind: &Kind) -> CelType {
    match kind {
        Kind::Double | Kind::Float => CelType::Double,
        Kind::Int32 | Kind::Int64 | Kind::Sint32 | Kind::Sint64 | Kind::Sfixed32 | Kind::Sfixed64 | Kind::Enum(_) => CelType::Int,
        Kind::Uint32 | Kind::Uint64 | Kind::Fixed32 | Kind::Fixed64 => CelType::Uint,
        Kind::Bool => CelType::Bool,
        Kind::String => CelType::String,
        Kind::Bytes => CelType::Bytes,
        Kind::Message(md) => message_type(md.full_name()).unwrap_or(CelType::Dyn),
    }
}

fn field_type(fd: &FieldDescriptor) -> CelType {
    if fd.is_map() {
        let Kind::Message(entry) = fd.kind() else { unreachable!() };
        let k = kind_type(&entry.map_entry_key_field().kind());
        let v = kind_type(&entry.map_entry_value_field().kind());
        return CelType::Map(Box::new(k), Box::new(v));
    }
    let t = kind_type(&fd.kind());
    if fd.is_list() {
        CelType::list(t)
    } else {
        t
    }
}

/// A message as a celspresso value: well-known types unwrap, test messages become
/// structs storing implicit fields always and explicit fields only when set.
pub fn message_value(m: &DynamicMessage) -> Result<Value, String> {
    let md = prost_reflect::ReflectMessage::descriptor(m);
    match md.full_name() {
        "google.protobuf.Timestamp" | "google.protobuf.Duration" => {
            let secs = match m.get_field_by_name("seconds").map(|c| c.into_owned()) {
                Some(PV::I64(s)) => s,
                _ => 0,
            };
            let nanos = match m.get_field_by_name("nanos").map(|c| c.into_owned()) {
                Some(PV::I32(n)) => n,
                _ => 0,
            };
            let ns = i128::from(secs) * 1_000_000_000 + i128::from(nanos);
            return Ok(if md.full_name().ends_with("Duration") { Value::Duration(ns) } else { Value::Timestamp(ns) });
        }
        "google.protobuf.Value" => return json_value(m),
        "google.protobuf.Struct" => return json_struct(m),
        "google.protobuf.ListValue" => return json_list(m),
        "google.protobuf.Any" => return Err("google.protobuf.Any fields are not supported".into()),
        n if n.starts_with("google.protobuf.") && n.ends_with("Value") => {
            let v = m.get_field_by_name("value").map(|c| c.into_owned()).ok_or("wrapper without value")?;
            return scalar(&v, &md.get_field_by_name("value").unwrap().kind());
        }
        _ => {}
    }
    let mut fields = BTreeMap::new();
    for fd in md.fields() {
        if presence(&fd) == Presence::Explicit && !m.has_field(&fd) {
            continue;
        }
        let v = m.get_field(&fd).into_owned();
        fields.insert(fd.name().to_string(), field_value(&fd, &v)?);
    }
    Ok(Value::Struct(Arc::new(StructValue { type_name: md.full_name().to_string(), fields })))
}

fn field_value(fd: &FieldDescriptor, v: &PV) -> Result<Value, String> {
    if fd.is_map() {
        let Kind::Message(entry) = fd.kind() else { unreachable!() };
        let vk = entry.map_entry_value_field().kind();
        let PV::Map(m) = v else { return Err("map field without a map".into()) };
        let mut out = BTreeMap::new();
        for (k, x) in m {
            let k = match k {
                MapKey::Bool(b) => Value::Bool(*b),
                MapKey::I32(i) => Value::Int(i64::from(*i)),
                MapKey::I64(i) => Value::Int(*i),
                MapKey::U32(u) => Value::Uint(u64::from(*u)),
                MapKey::U64(u) => Value::Uint(*u),
                MapKey::String(s) => Value::String(s.as_str().into()),
            };
            out.insert(Key::from_value(&k).ok_or("bad map key")?, scalar(x, &vk)?);
        }
        return Ok(Value::Map(Arc::new(out)));
    }
    if let PV::List(xs) = v {
        let k = fd.kind();
        return Ok(Value::List(Arc::new(xs.iter().map(|x| scalar(x, &k)).collect::<Result<_, _>>()?)));
    }
    scalar(v, &fd.kind())
}

fn scalar(v: &PV, kind: &Kind) -> Result<Value, String> {
    Ok(match v {
        PV::Bool(b) => Value::Bool(*b),
        PV::I32(i) => Value::Int(i64::from(*i)),
        PV::I64(i) => Value::Int(*i),
        PV::U32(u) => Value::Uint(u64::from(*u)),
        PV::U64(u) => Value::Uint(*u),
        PV::F32(f) => Value::Double(f64::from(*f)),
        PV::F64(f) => Value::Double(*f),
        PV::String(s) => Value::String(s.as_str().into()),
        PV::Bytes(b) => Value::Bytes(b.to_vec().into()),
        PV::EnumNumber(n) => Value::Int(i64::from(*n)),
        PV::Message(m) => message_value(m)?,
        PV::List(_) | PV::Map(_) => return Err(format!("nested collection of {kind:?}")),
    })
}

fn json_value(m: &DynamicMessage) -> Result<Value, String> {
    let field = |n: &str| m.has_field_by_name(n).then(|| m.get_field_by_name(n).unwrap().into_owned());
    Ok(if let Some(PV::F64(d)) = field("number_value") {
        Value::Double(d)
    } else if let Some(PV::String(s)) = field("string_value") {
        Value::String(s.into())
    } else if let Some(PV::Bool(b)) = field("bool_value") {
        Value::Bool(b)
    } else if let Some(PV::Message(s)) = field("struct_value") {
        json_struct(&s)?
    } else if let Some(PV::Message(l)) = field("list_value") {
        json_list(&l)?
    } else {
        Value::Null
    })
}

fn json_struct(m: &DynamicMessage) -> Result<Value, String> {
    let mut out = BTreeMap::new();
    if let Some(PV::Map(fs)) = m.get_field_by_name("fields").map(|c| c.into_owned()) {
        for (k, v) in fs {
            let (MapKey::String(k), PV::Message(v)) = (k, v) else { return Err("bad Struct entry".into()) };
            out.insert(Key::String(k.into()), json_value(&v)?);
        }
    }
    Ok(Value::Map(Arc::new(out)))
}

fn json_list(m: &DynamicMessage) -> Result<Value, String> {
    let mut out = Vec::new();
    if let Some(PV::List(xs)) = m.get_field_by_name("values").map(|c| c.into_owned()) {
        for x in xs {
            let PV::Message(x) = x else { return Err("bad ListValue entry".into()) };
            out.push(json_value(&x)?);
        }
    }
    Ok(Value::List(Arc::new(out)))
}

/// An `Any` (a test's binding or expected value) as a celspresso value.
pub fn any_value(type_url: &str, bytes: &[u8]) -> Result<Value, String> {
    let name = type_url.rsplit('/').next().unwrap_or(type_url);
    let md: MessageDescriptor = pool().get_message_by_name(name).ok_or_else(|| format!("unknown message {name}"))?;
    let m = DynamicMessage::decode(md, bytes).map_err(|e| format!("decoding {name}: {e}"))?;
    message_value(&m)
}
