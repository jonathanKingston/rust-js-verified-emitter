import JsCoreParse
import AeneasJsCoreScalar
import AeneasScalarArtifact
import Bounded

set_option Aeneas.customDoElab false
set_option maxRecDepth 100000

namespace AeneasCounterArtifact
open Aeneas Aeneas.Std JsCore JsCore.Parse JsCore.Scalar AeneasJsCoreScalar

-- Exact module bytes read by the driver; everything below is kernel-checked.
def javascript : String := "function $s0_checkU32($s1_value) {\n\tif (Number.isInteger($s1_value)) {\n\t\tif ($s1_value < 0) {\n\t\t\tthrow new RangeError(\"Expected a Rust u32\");\n\t\t}\n\t\tif ($s1_value > 0xffffffff) {\n\t\t\tthrow new RangeError(\"Expected a Rust u32\");\n\t\t}\n\t} else {\n\t\tthrow new RangeError(\"Expected a Rust u32\");\n\t}\n}\nfunction $s2_checkBool($s3_value) {\n\tif (typeof $s3_value !== \"boolean\") {\n\t\tthrow new TypeError(\"Expected a Rust bool\");\n\t}\n}\nfunction $s4_checkedAddU32($s5_left, $s6_right) {\n\tconst $s7_sum = $s5_left + $s6_right;\n\tif ($s7_sum > 0xffffffff) {\n\t\tthrow new Error(\"Rust panic\");\n\t} else {}\n\treturn $s7_sum;\n}\nfunction $s8_checkedSubU32($s9_left, $s10_right) {\n\tconst $s11_sum = $s9_left - $s10_right;\n\tif ($s11_sum < 0) {\n\t\tthrow new Error(\"Rust panic\");\n\t} else {}\n\treturn $s11_sum;\n}\nfunction $s12_block($s13_argument, $s14_argument) {\n\treturn $s13_argument;\n}\nfunction $s15_block($s16_argument, $s17_argument) {\n\tconst $s18_value = 1;\n\tconst $s19_value = $s8_checkedSubU32($s16_argument, $s18_value);\n\treturn $s19_value;\n}\nfunction $s20_block($s21_argument, $s22_argument) {\n\tconst $s23_value = 0;\n\tconst $s24_value = $s21_argument > $s23_value;\n\tif ($s24_value) {\n\t\treturn $s15_block($s21_argument, $s22_argument);\n\t} else {\n\t\treturn $s12_block($s21_argument, $s22_argument);\n\t}\n}\nfunction $s25_block($s26_argument, $s27_argument) {\n\treturn $s26_argument;\n}\nfunction $s28_block($s29_argument, $s30_argument) {\n\tconst $s31_value = 1;\n\tconst $s32_value = $s4_checkedAddU32($s29_argument, $s31_value);\n\treturn $s32_value;\n}\nfunction $s33_block($s34_argument, $s35_argument) {\n\tconst $s36_value = 10;\n\tconst $s37_value = $s34_argument < $s36_value;\n\tif ($s37_value) {\n\t\treturn $s28_block($s34_argument, $s35_argument);\n\t} else {\n\t\treturn $s25_block($s34_argument, $s35_argument);\n\t}\n}\nfunction $s38_block($s39_argument, $s40_argument) {\n\tif ($s40_argument) {\n\t\treturn $s33_block($s39_argument, $s40_argument);\n\t} else {\n\t\treturn $s20_block($s39_argument, $s40_argument);\n\t}\n}\nfunction $s41_entry($s42_argument, $s43_argument) {\n\t$s0_checkU32($s42_argument);\n\t$s2_checkBool($s43_argument);\n\treturn $s38_block($s42_argument, $s43_argument);\n}\nfunction $s44_entry($s45_argument, $s46_argument) {\n\t$s0_checkU32($s45_argument);\n\t$s2_checkBool($s46_argument);\n\treturn $s38_block($s45_argument, $s46_argument);\n}\nexport { $s41_entry as update };\nexport { $s44_entry as update_mut };\n"

def characters : List Char := ['f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '0', '_', 'c', 'h', 'e', 'c', 'k', 'U', '3', '2', '(', '$', 's',
 '1', '_', 'v', 'a', 'l', 'u', 'e', ')', ' ', '{', '\n', '\t', 'i', 'f', ' ', '(', 'N', 'u', 'm', 'b', 'e', 'r', '.',
 'i', 's', 'I', 'n', 't', 'e', 'g', 'e', 'r', '(', '$', 's', '1', '_', 'v', 'a', 'l', 'u', 'e', ')', ')', ' ', '{',
 '\n', '\t', '\t', 'i', 'f', ' ', '(', '$', 's', '1', '_', 'v', 'a', 'l', 'u', 'e', ' ', '<', ' ', '0', ')', ' ', '{',
 '\n', '\t', '\t', '\t', 't', 'h', 'r', 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'R', 'a', 'n', 'g', 'e', 'E', 'r', 'r', 'o',
 'r', '(', '\"', 'E', 'x', 'p', 'e', 'c', 't', 'e', 'd', ' ', 'a', ' ', 'R', 'u', 's', 't', ' ', 'u', '3', '2', '\"',
 ')', ';', '\n', '\t', '\t', '}', '\n', '\t', '\t', 'i', 'f', ' ', '(', '$', 's', '1', '_', 'v', 'a', 'l', 'u', 'e',
 ' ', '>', ' ', '0', 'x', 'f', 'f', 'f', 'f', 'f', 'f', 'f', 'f', ')', ' ', '{', '\n', '\t', '\t', '\t', 't', 'h', 'r',
 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'R', 'a', 'n', 'g', 'e', 'E', 'r', 'r', 'o', 'r', '(', '\"', 'E', 'x', 'p', 'e',
 'c', 't', 'e', 'd', ' ', 'a', ' ', 'R', 'u', 's', 't', ' ', 'u', '3', '2', '\"', ')', ';', '\n', '\t', '\t', '}', '\n',
 '\t', '}', ' ', 'e', 'l', 's', 'e', ' ', '{', '\n', '\t', '\t', 't', 'h', 'r', 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'R',
 'a', 'n', 'g', 'e', 'E', 'r', 'r', 'o', 'r', '(', '\"', 'E', 'x', 'p', 'e', 'c', 't', 'e', 'd', ' ', 'a', ' ', 'R',
 'u', 's', 't', ' ', 'u', '3', '2', '\"', ')', ';', '\n', '\t', '}', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o',
 'n', ' ', '$', 's', '2', '_', 'c', 'h', 'e', 'c', 'k', 'B', 'o', 'o', 'l', '(', '$', 's', '3', '_', 'v', 'a', 'l', 'u',
 'e', ')', ' ', '{', '\n', '\t', 'i', 'f', ' ', '(', 't', 'y', 'p', 'e', 'o', 'f', ' ', '$', 's', '3', '_', 'v', 'a',
 'l', 'u', 'e', ' ', '!', '=', '=', ' ', '\"', 'b', 'o', 'o', 'l', 'e', 'a', 'n', '\"', ')', ' ', '{', '\n', '\t', '\t',
 't', 'h', 'r', 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'T', 'y', 'p', 'e', 'E', 'r', 'r', 'o', 'r', '(', '\"', 'E', 'x',
 'p', 'e', 'c', 't', 'e', 'd', ' ', 'a', ' ', 'R', 'u', 's', 't', ' ', 'b', 'o', 'o', 'l', '\"', ')', ';', '\n', '\t',
 '}', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '4', '_', 'c', 'h', 'e', 'c', 'k', 'e',
 'd', 'A', 'd', 'd', 'U', '3', '2', '(', '$', 's', '5', '_', 'l', 'e', 'f', 't', ',', ' ', '$', 's', '6', '_', 'r', 'i',
 'g', 'h', 't', ')', ' ', '{', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '7', '_', 's', 'u', 'm', ' ', '=',
 ' ', '$', 's', '5', '_', 'l', 'e', 'f', 't', ' ', '+', ' ', '$', 's', '6', '_', 'r', 'i', 'g', 'h', 't', ';', '\n',
 '\t', 'i', 'f', ' ', '(', '$', 's', '7', '_', 's', 'u', 'm', ' ', '>', ' ', '0', 'x', 'f', 'f', 'f', 'f', 'f', 'f',
 'f', 'f', ')', ' ', '{', '\n', '\t', '\t', 't', 'h', 'r', 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'E', 'r', 'r', 'o', 'r',
 '(', '\"', 'R', 'u', 's', 't', ' ', 'p', 'a', 'n', 'i', 'c', '\"', ')', ';', '\n', '\t', '}', ' ', 'e', 'l', 's', 'e',
 ' ', '{', '}', '\n', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '7', '_', 's', 'u', 'm', ';', '\n', '}', '\n',
 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '8', '_', 'c', 'h', 'e', 'c', 'k', 'e', 'd', 'S', 'u', 'b', 'U',
 '3', '2', '(', '$', 's', '9', '_', 'l', 'e', 'f', 't', ',', ' ', '$', 's', '1', '0', '_', 'r', 'i', 'g', 'h', 't', ')',
 ' ', '{', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '1', '1', '_', 's', 'u', 'm', ' ', '=', ' ', '$', 's',
 '9', '_', 'l', 'e', 'f', 't', ' ', '-', ' ', '$', 's', '1', '0', '_', 'r', 'i', 'g', 'h', 't', ';', '\n', '\t', 'i',
 'f', ' ', '(', '$', 's', '1', '1', '_', 's', 'u', 'm', ' ', '<', ' ', '0', ')', ' ', '{', '\n', '\t', '\t', 't', 'h',
 'r', 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'E', 'r', 'r', 'o', 'r', '(', '\"', 'R', 'u', 's', 't', ' ', 'p', 'a', 'n',
 'i', 'c', '\"', ')', ';', '\n', '\t', '}', ' ', 'e', 'l', 's', 'e', ' ', '{', '}', '\n', '\t', 'r', 'e', 't', 'u', 'r',
 'n', ' ', '$', 's', '1', '1', '_', 's', 'u', 'm', ';', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ',
 '$', 's', '1', '2', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '1', '3', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't',
 ',', ' ', '$', 's', '1', '4', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ' ', '{', '\n', '\t', 'r', 'e', 't',
 'u', 'r', 'n', ' ', '$', 's', '1', '3', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ';', '\n', '}', '\n', 'f', 'u',
 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '1', '5', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '1', '6', '_', 'a',
 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '1', '7', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ' ',
 '{', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '1', '8', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '1',
 ';', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '1', '9', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '$',
 's', '8', '_', 'c', 'h', 'e', 'c', 'k', 'e', 'd', 'S', 'u', 'b', 'U', '3', '2', '(', '$', 's', '1', '6', '_', 'a', 'r',
 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '1', '8', '_', 'v', 'a', 'l', 'u', 'e', ')', ';', '\n', '\t', 'r',
 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '1', '9', '_', 'v', 'a', 'l', 'u', 'e', ';', '\n', '}', '\n', 'f', 'u', 'n',
 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '2', '0', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '2', '1', '_', 'a', 'r',
 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '2', '2', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ' ', '{',
 '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '2', '3', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '0', ';',
 '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '2', '4', '_', 'v', 'a', 'l', 'u', 'e', ' ', '=', ' ', '$', 's',
 '2', '1', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ' ', '>', ' ', '$', 's', '2', '3', '_', 'v', 'a', 'l', 'u', 'e',
 ';', '\n', '\t', 'i', 'f', ' ', '(', '$', 's', '2', '4', '_', 'v', 'a', 'l', 'u', 'e', ')', ' ', '{', '\n', '\t', '\t',
 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '1', '5', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '2', '1', '_', 'a',
 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '2', '2', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ';',
 '\n', '\t', '}', ' ', 'e', 'l', 's', 'e', ' ', '{', '\n', '\t', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '1',
 '2', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '2', '1', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$',
 's', '2', '2', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ';', '\n', '\t', '}', '\n', '}', '\n', 'f', 'u', 'n',
 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '2', '5', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '2', '6', '_', 'a', 'r',
 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '2', '7', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ' ', '{',
 '\n', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '2', '6', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ';',
 '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '2', '8', '_', 'b', 'l', 'o', 'c', 'k', '(',
 '$', 's', '2', '9', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '3', '0', '_', 'a', 'r', 'g', 'u',
 'm', 'e', 'n', 't', ')', ' ', '{', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '3', '1', '_', 'v', 'a', 'l',
 'u', 'e', ' ', '=', ' ', '1', ';', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '3', '2', '_', 'v', 'a', 'l',
 'u', 'e', ' ', '=', ' ', '$', 's', '4', '_', 'c', 'h', 'e', 'c', 'k', 'e', 'd', 'A', 'd', 'd', 'U', '3', '2', '(', '$',
 's', '2', '9', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '3', '1', '_', 'v', 'a', 'l', 'u', 'e',
 ')', ';', '\n', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '3', '2', '_', 'v', 'a', 'l', 'u', 'e', ';', '\n',
 '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '3', '3', '_', 'b', 'l', 'o', 'c', 'k', '(', '$',
 's', '3', '4', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '3', '5', '_', 'a', 'r', 'g', 'u', 'm',
 'e', 'n', 't', ')', ' ', '{', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '3', '6', '_', 'v', 'a', 'l', 'u',
 'e', ' ', '=', ' ', '1', '0', ';', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '3', '7', '_', 'v', 'a', 'l',
 'u', 'e', ' ', '=', ' ', '$', 's', '3', '4', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ' ', '<', ' ', '$', 's', '3',
 '6', '_', 'v', 'a', 'l', 'u', 'e', ';', '\n', '\t', 'i', 'f', ' ', '(', '$', 's', '3', '7', '_', 'v', 'a', 'l', 'u',
 'e', ')', ' ', '{', '\n', '\t', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '2', '8', '_', 'b', 'l', 'o', 'c',
 'k', '(', '$', 's', '3', '4', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '3', '5', '_', 'a', 'r',
 'g', 'u', 'm', 'e', 'n', 't', ')', ';', '\n', '\t', '}', ' ', 'e', 'l', 's', 'e', ' ', '{', '\n', '\t', '\t', 'r', 'e',
 't', 'u', 'r', 'n', ' ', '$', 's', '2', '5', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '3', '4', '_', 'a', 'r', 'g',
 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '3', '5', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ';', '\n',
 '\t', '}', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '3', '8', '_', 'b', 'l', 'o', 'c',
 'k', '(', '$', 's', '3', '9', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '4', '0', '_', 'a', 'r',
 'g', 'u', 'm', 'e', 'n', 't', ')', ' ', '{', '\n', '\t', 'i', 'f', ' ', '(', '$', 's', '4', '0', '_', 'a', 'r', 'g',
 'u', 'm', 'e', 'n', 't', ')', ' ', '{', '\n', '\t', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '3', '3', '_',
 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '3', '9', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '4',
 '0', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ';', '\n', '\t', '}', ' ', 'e', 'l', 's', 'e', ' ', '{', '\n',
 '\t', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '2', '0', '_', 'b', 'l', 'o', 'c', 'k', '(', '$', 's', '3',
 '9', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '4', '0', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n',
 't', ')', ';', '\n', '\t', '}', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '4', '1', '_',
 'e', 'n', 't', 'r', 'y', '(', '$', 's', '4', '2', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '4',
 '3', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ' ', '{', '\n', '\t', '$', 's', '0', '_', 'c', 'h', 'e', 'c',
 'k', 'U', '3', '2', '(', '$', 's', '4', '2', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ';', '\n', '\t', '$',
 's', '2', '_', 'c', 'h', 'e', 'c', 'k', 'B', 'o', 'o', 'l', '(', '$', 's', '4', '3', '_', 'a', 'r', 'g', 'u', 'm', 'e',
 'n', 't', ')', ';', '\n', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '3', '8', '_', 'b', 'l', 'o', 'c', 'k',
 '(', '$', 's', '4', '2', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '4', '3', '_', 'a', 'r', 'g',
 'u', 'm', 'e', 'n', 't', ')', ';', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '4', '4',
 '_', 'e', 'n', 't', 'r', 'y', '(', '$', 's', '4', '5', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's',
 '4', '6', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ' ', '{', '\n', '\t', '$', 's', '0', '_', 'c', 'h', 'e',
 'c', 'k', 'U', '3', '2', '(', '$', 's', '4', '5', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ')', ';', '\n', '\t',
 '$', 's', '2', '_', 'c', 'h', 'e', 'c', 'k', 'B', 'o', 'o', 'l', '(', '$', 's', '4', '6', '_', 'a', 'r', 'g', 'u', 'm',
 'e', 'n', 't', ')', ';', '\n', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '3', '8', '_', 'b', 'l', 'o', 'c',
 'k', '(', '$', 's', '4', '5', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't', ',', ' ', '$', 's', '4', '6', '_', 'a', 'r',
 'g', 'u', 'm', 'e', 'n', 't', ')', ';', '\n', '}', '\n', 'e', 'x', 'p', 'o', 'r', 't', ' ', '{', ' ', '$', 's', '4',
 '1', '_', 'e', 'n', 't', 'r', 'y', ' ', 'a', 's', ' ', 'u', 'p', 'd', 'a', 't', 'e', ' ', '}', ';', '\n', 'e', 'x',
 'p', 'o', 'r', 't', ' ', '{', ' ', '$', 's', '4', '4', '_', 'e', 'n', 't', 'r', 'y', ' ', 'a', 's', ' ', 'u', 'p', 'd',
 'a', 't', 'e', '_', 'm', 'u', 't', ' ', '}', ';', '\n']

theorem characters_match : String.ofList characters = javascript := by rfl

-- Independently read the browser artifact during elaboration.
theorem bytes_match : javascript = include_str "../../dist/counter-aeneas.mjs" := by rfl

def modules : List (String × List Char) := [("counter-aeneas.mjs", characters)]

/-- The module the shared JsCore parser reads from those bytes. -/
def program : Program := (parseProgramChars modules).getD []

theorem parses : parseProgramChars modules = some program :=
  eq_some_getD (by decide +kernel)

/-- The tree Aeneas exported for `CounterModel.update_count`. -/
def tree : JsCore.Scalar.Tree := (toTree AeneasScalarArtifact.program).getD JsCore.Scalar.Tree.panic

theorem translates : toTree AeneasScalarArtifact.program = some tree :=
  eq_some_getD (by decide +kernel)

theorem update_accepted :
    checkExport 256 program "counter-aeneas.mjs" "update" [.u32, .bool] tree = true := by
  decide +kernel

theorem update_mut_accepted :
    checkExport 256 program "counter-aeneas.mjs" "update_mut" [.u32, .bool] tree = true := by
  decide +kernel

theorem tree_spec (count : U32) (increment : Bool) :
    CounterModel.update_count count increment ⦃ n =>
      evalT [.num count.val, .bool increment] [] tree = .ok (.num n.val) ⦄ := by
  have ht : tree = .branch (.atom (.param 1)) (.branch (.less (.param 0) (.lit 10)) (.arith .add (.param 0) (.lit 1)) (.ret (.param 0))) (.branch (.greater (.param 0) (.lit 0)) (.arith .sub (.param 0) (.lit 1)) (.ret (.param 0))) := by
    simp [tree, toTree, toExpr, toCond, AeneasScalarArtifact.program]
  rw [ht]
  have hc : count.val ≤ 4294967295 := by scalar_tac
  have one : (1#u32 : U32).val = 1 := rfl
  have zero : (0#u32 : U32).val = 0 := rfl
  unfold CounterModel.update_count
  cases increment
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i h
      have h' : 0 < count.val := by simpa [UScalar.lt_equiv] using h
      apply WP.spec_mono (UScalar.sub_spec (x := count) (y := 1#u32) (by rw [one]; omega))
      intro n hn
      have hn' : (n.val : Int) = count.val - 1 := by rw [hn.1, one]; omega
      simp only [evalT, evalE, Cond.expr, compareNum, checked, Op.apply, List.getElem?_cons_succ,
        List.getElem?_cons_zero]
      simp [hn', u32Max, hc, h']
      omega
    · rename_i h
      have h' : count.val = 0 := by simp [UScalar.lt_equiv] at h; omega
      rw [WP.spec_ok]
      simp [evalT, evalE, Cond.expr, compareNum, h', u32Max]
  · simp only [↓reduceIte]
    split
    · rename_i h
      have h' : count.val < 10 := by simpa [UScalar.lt_equiv] using h
      apply WP.spec_mono (UScalar.add_spec (x := count) (y := 1#u32) (by rw [one]; scalar_tac))
      intro n hn
      have hn' : (n.val : Int) = count.val + 1 := by rw [hn, one]; omega
      have hlt : (count.val : Int) < 10 := by omega
      simp [evalT, evalE, Cond.expr, compareNum, checked, Op.apply, u32Max, hlt, hn', hc]
      have hb : 0 ≤ (count.val : Int) + 1 ∧ (count.val : Int) + 1 ≤ 4294967295 := by omega
      simp only [hb, and_self, ↓reduceIte]
    · rename_i h
      have h' : 10 ≤ count.val := by simp [UScalar.lt_equiv] at h; omega
      have hge : ¬ ((count.val : Int) < 10) := by omega
      rw [WP.spec_ok]
      simp [evalT, evalE, Cond.expr, compareNum, u32Max, hge]

theorem typed (count : U32) (increment : Bool) :
    allOk (pad 2 (allocateAll [] [.num count.val, .bool increment]).1) [.u32, .bool] = true := by
  have hc : count.val ≤ 4294967295 := by scalar_tac
  simp [allocateAll, allocate, pad, allOk, okTy, u32Max]
  omega

theorem update_implements_model (count : U32) (increment : Bool) (fuel : Nat) (enough : 6200 ≤ fuel) :
    Implements (CounterModel.update_count count increment)
      (callExport fuel program "counter-aeneas.mjs" "update" [.num count.val, .bool increment]) :=
  implements_of_spec update_accepted _ (typed count increment) fuel (by unfold cost; simp; omega)
    (tree_spec count increment)

theorem update_mut_implements_model (count : U32) (increment : Bool) (fuel : Nat) (enough : 6200 ≤ fuel) :
    Implements (CounterModel.update_mut count increment)
      (callExport fuel program "counter-aeneas.mjs" "update_mut" [.num count.val, .bool increment]) := by
  have : CounterModel.update_mut count increment = CounterModel.update_count count increment := by
    simp [CounterModel.update_mut, CounterModel.Counter.update]
  rw [this]
  exact implements_of_spec update_mut_accepted _ (typed count increment) fuel (by unfold cost; simp; omega)
    (tree_spec count increment)

/-- Any other arguments (wrong types, out of range, missing) are refused with a thrown error. -/
theorem update_rejects (inputs : List Input) (fuel : Nat) (enough : 6200 ≤ fuel)
    (bad : allOk (pad 2 (allocateAll [] inputs).1) [.u32, .bool] = false) :
    callExport fuel program "counter-aeneas.mjs" "update" inputs = .error .thrown :=
  (checkExport_sound update_accepted inputs fuel (by unfold cost; simp; omega)).2 bad

theorem update_mut_rejects (inputs : List Input) (fuel : Nat) (enough : 6200 ≤ fuel)
    (bad : allOk (pad 2 (allocateAll [] inputs).1) [.u32, .bool] = false) :
    callExport fuel program "counter-aeneas.mjs" "update_mut" inputs = .error .thrown :=
  (checkExport_sound update_mut_accepted inputs fuel (by unfold cost; simp; omega)).2 bad

/-- The bound the old reference proof stated, now for the shipped bytes. -/
theorem update_mut_bounded (count : U32) (increment : Bool) (valid : count.val ≤ 10) (fuel : Nat)
    (enough : 6200 ≤ fuel) :
    ∃ n : U32, n.val ≤ 10 ∧ ∃ h,
      callExport fuel program "counter-aeneas.mjs" "update_mut" [.num count.val, .bool increment] =
        .ok (.num n.val, h) := by
  have spec := WP.spec_and (update_mut_implements_model count increment fuel enough)
    (_root_.update_mut_bounded count increment valid)
  obtain ⟨n, ⟨h, hcall⟩, hn⟩ := WP.spec_exists spec
  exact ⟨n, hn, h, hcall⟩

end AeneasCounterArtifact
#print axioms AeneasCounterArtifact.update_implements_model
#print axioms AeneasCounterArtifact.update_mut_implements_model
#print axioms AeneasCounterArtifact.update_rejects
#print axioms AeneasCounterArtifact.update_mut_rejects
#print axioms AeneasCounterArtifact.update_mut_bounded
