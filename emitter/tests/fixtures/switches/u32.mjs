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
	const $s7_value = 20;
	const $s8_value = $s7_value;
	return $s8_value;
}
function $s9_block($s10_argument, $s11_argument) {
	const $s12_value = 10;
	const $s13_value = $s12_value;
	return $s13_value;
}
function $s14_block($s15_argument, $s16_argument, $s17_argument) {
	const $s18_value = 8;
	const $s19_value = $s17_argument === $s18_value;
	if ($s19_value) {
		return $s4_block($s15_argument, $s16_argument);
	} else {
		return $s4_block($s15_argument, $s16_argument);
	}
}
function $s20_block($s21_argument, $s22_argument) {
	const $s23_value = 7;
	const $s24_value = $s21_argument === $s23_value;
	if ($s24_value) {
		return $s9_block($s21_argument, $s22_argument);
	} else {
		return $s14_block($s21_argument, $s22_argument, $s21_argument);
	}
}
function $s25_entry($s26_argument, $s27_argument) {
	$s0_checkU32($s26_argument);
	$s2_checkBool($s27_argument);
	return $s20_block($s26_argument, $s27_argument);
}
export { $s25_entry as run };
