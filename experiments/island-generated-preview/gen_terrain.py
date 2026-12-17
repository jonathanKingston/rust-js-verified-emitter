"""Pack the 16 deployed terrain maps, independent of the Vetch output."""
from math import cos, sin

print("pub fn map_word(i: u32) -> u32 { match i {")
i = 0
for seed in range(16):
    for y in range(20):
        for half_row in range(2):
            word = 0
            for j in range(16):
                x = half_row * 16 + j
                theta = seed * .83
                shore = ((x - 15.5) / 15)**2 + ((y - 9.5) / 9)**2
                ripple = sin(x * .36 + theta) * cos(y * .52 - theta)
                ridge = sin(x * .44 + y * .21 + theta) + cos(y * .65 - x * .13 - theta)
                kind = 0 if shore > .94 + ripple * .21 else 3 if ridge > .95 else 2 if ridge > .15 else 1
                word |= kind << (j * 2)
            print(f"{i} => {word},")
            i += 1
print("_ => 0 }}")
