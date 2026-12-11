import EnumEvidence

open Aeneas.Std AeneasScalar AeneasCallsArtifact

theorem nominal_enum_guard :
    decodePrivateEnum0 (.enumeration 1 7#u32) = none := rfl

theorem no_ordinal_fallback :
    decodePrivateEnum0 (.enumeration 0 1#u32) = none := rfl

theorem adjacent_wide_tag_is_rejected :
    decodePrivateEnum0 (.enumeration 0 2147483648#u32) = none := rfl

theorem exact_wide_tag :
    decodePrivateEnum0 (.enumeration 0 2147483649#u32) = some PrivateEnumsSource.Mode.Busy := rfl

theorem exact_maximum_tag :
    decodePrivateEnum0 (.enumeration 0 4294967295#u32) = some PrivateEnumsSource.Mode.Done := rfl

theorem bad_enum_refuses_at_callee :
    calls "PrivateEnumsSource.set_ready"
      [.record 0 [.enumeration 0 1#u32, .boolean false], .boolean true] = .fail .undef := rfl

#print axioms nominal_enum_guard
#print axioms no_ordinal_fallback
#print axioms adjacent_wide_tag_is_rejected
#print axioms exact_wide_tag
#print axioms exact_maximum_tag
#print axioms bad_enum_refuses_at_callee
