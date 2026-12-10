function $s0_checkU32($s1_value) {
	if (Number.isInteger($s1_value)) {
		if ($s1_value < 0) {
			throw new RangeError("Expected a Rust u32");
		}
		if ($s1_value > 0xffffffff) {
			throw new RangeError("Expected a Rust u32");
		}
	} else {
		throw new RangeError("Expected a Rust u32");
	}
}
function $s2_checkBool($s3_value) {
	if (typeof $s3_value !== "boolean") {
		throw new TypeError("Expected a Rust bool");
	}
}
function $s4_block($s5_argument, $s6_argument) {
	const $s7_value = 10;
	const $s8_value = $s7_value;
	return $s8_value;
}
function $s9_block($s10_argument, $s11_argument) {
	const $s12_value = 20;
	const $s13_value = $s12_value;
	return $s13_value;
}
function $s14_block($s15_argument, $s16_argument) {
	if ($s16_argument) {
		return $s4_block($s15_argument, $s16_argument);
	} else {
		return $s9_block($s15_argument, $s16_argument);
	}
}
function $s17_entry($s18_argument, $s19_argument) {
	$s0_checkU32($s18_argument);
	$s2_checkBool($s19_argument);
	return $s14_block($s18_argument, $s19_argument);
}
export { $s17_entry as run };
