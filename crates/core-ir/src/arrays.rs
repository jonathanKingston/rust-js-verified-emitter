//! Flat immutable unsigned array values. No storage identity or public JS ABI.
use crate::{Trap, UInt, Value};
use std::sync::Arc;

/// Immutable sharing is not observable through Core array operations.
/// ```compile_fail
/// use core_ir::ArrayValue;
/// fn mutate(value: &ArrayValue) { value.elements()[0] = core_ir::Value::Unit; }
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArrayValue(Arc<ArrayData>);
#[derive(Debug, PartialEq, Eq)]
struct ArrayData {
    element: UInt,
    elements: Vec<Value>,
}
impl ArrayValue {
    pub(crate) fn new(element: UInt, elements: Vec<Value>) -> Self {
        Self(Arc::new(ArrayData { element, elements }))
    }
    pub fn element_type(&self) -> UInt {
        self.0.element
    }
    pub fn elements(&self) -> &[Value] {
        &self.0.elements
    }
    pub fn length(&self) -> u64 {
        u64::try_from(self.0.elements.len()).expect("32/64-bit host length fits Core u64")
    }
    fn checked_index(&self, index: u64) -> Result<usize, Trap> {
        // Compare the entire admitted source index before host conversion.
        if index >= self.length() {
            return Err(Trap::IndexOutOfBounds);
        }
        Ok(usize::try_from(index).expect("index below a host-backed length fits usize"))
    }
    pub(crate) fn get(&self, index: u64) -> Result<Value, Trap> {
        let index = self.checked_index(index)?;
        Ok(self.0.elements[index].clone())
    }
    pub(crate) fn set_copy(&self, index: u64, value: &Value) -> Result<Self, Trap> {
        // Bounds precede the payload clone, allocation and replacement.
        let index = self.checked_index(index)?;
        let mut elements = self.0.elements.clone();
        elements[index] = value.clone();
        Ok(Self::new(self.0.element, elements))
    }
}
