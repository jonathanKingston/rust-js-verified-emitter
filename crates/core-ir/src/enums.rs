//! Nominal fieldless enums with an explicit u32 discriminant representation.
use crate::{RecordLayout, Type};
use std::collections::BTreeSet;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct EnumId(pub usize);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumLayout {
    pub discriminants: Vec<u32>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EnumError {
    Empty(EnumId),
    DuplicateDiscriminant { layout: EnumId, discriminant: u32 },
    Unknown(EnumId),
}

pub(crate) fn validate_layouts(
    enums: &[EnumLayout],
    records: &[RecordLayout],
) -> Result<(), EnumError> {
    for (index, schema) in enums.iter().enumerate() {
        let layout = EnumId(index);
        if schema.discriminants.is_empty() {
            return Err(EnumError::Empty(layout));
        }
        let mut known = BTreeSet::new();
        for &discriminant in &schema.discriminants {
            if !known.insert(discriminant) {
                return Err(EnumError::DuplicateDiscriminant {
                    layout,
                    discriminant,
                });
            }
        }
    }
    for record in records {
        for field in &record.fields {
            if let Type::Enum(layout) = field.ty
                && layout.0 >= enums.len()
            {
                return Err(EnumError::Unknown(layout));
            }
        }
    }
    Ok(())
}
