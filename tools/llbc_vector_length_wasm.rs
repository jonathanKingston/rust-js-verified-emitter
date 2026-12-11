//! Handwritten native-Wasm fixture adapter, not a generated compiler ABI.
#[path="llbc_vector_length_fixture.rs"]
mod fixture;
#[unsafe(no_mangle)]
pub extern "C" fn scalar_length() -> usize { fixture::local_length().length }
#[unsafe(no_mangle)]
pub extern "C" fn record_length() -> usize { fixture::record_length().length }
