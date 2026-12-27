"""Exact finite checks for the first candidate in BATCH5.md.

The infinite-ray step is proved in the written argument. This script checks
the finite residue table by two different constructions.
"""

from itertools import product


def shortcut(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def affine_survivors(depth: int) -> set[int]:
    modulus = 1 << depth
    survivors = set()
    for residue in range(modulus):
        # n = residue + modulus*q, q >= 0; exclude n=0 and n=1.
        slope, intercept = modulus, residue
        min_q = int(residue in (0, 1))
        survives = True
        for _ in range(depth):
            assert slope % 2 == 0
            if intercept % 2:
                slope = 3 * slope // 2
                intercept = (3 * intercept + 1) // 2
            else:
                slope //= 2
                intercept //= 2
            delta_at_min = (slope - modulus) * min_q + intercept - residue
            if slope < modulus:
                assert delta_at_min < 0
                survives = False
                break
            assert delta_at_min >= 0
        if survives:
            survivors.add(residue)
    return survivors


def parity_survivors(depth: int) -> set[int]:
    modulus = 1 << depth
    survivors = set()
    seen = set()
    for word in product((0, 1), repeat=depth):
        residue, numerator_slope, numerator_offset = 0, 1, 0
        expansive = True
        for j, bit in enumerate(word):
            residue = next(
                value
                for value in (residue, residue + (1 << j))
                if ((numerator_slope * value + numerator_offset) // (1 << j)) % 2
                == bit
            )
            if bit:
                numerator_slope *= 3
                numerator_offset = 3 * numerator_offset + (1 << j)
            expansive &= numerator_slope > (1 << (j + 1))
        assert residue not in seen
        seen.add(residue)
        if expansive:
            survivors.add(residue)
    assert seen == set(range(modulus))
    return survivors


def main() -> None:
    survivors = affine_survivors(8)
    assert survivors == parity_survivors(8)
    assert survivors == {
        27, 31, 47, 63, 71, 91, 103, 111, 127, 155,
        159, 167, 191, 207, 223, 231, 239, 251, 255,
    }
    allowed = {
        d
        for d in range(0, 256, 4)
        if any(
            all((r + j * d) % 256 in survivors for j in range(8))
            for r in survivors
        )
    }
    assert allowed == {0, 64, 128, 192}
    triple = {
        d
        for d in range(0, 256, 4)
        if any(
            all((r + j * d) % 256 in survivors for j in range(3))
            for r in survivors
        )
    }
    assert 24 in triple and 24 not in allowed
    assert all((k * 96) % 256 in triple for k in (1, 2, 3))
    assert 96 not in allowed
    assert {63, 127, 191, 255} <= survivors
    survivors7 = affine_survivors(7)
    assert all((63 + j * 96) % 128 in survivors7 for j in range(8))
    assert any(
        iterate(shortcut, 63 + j * 96, 8) < 63 + j * 96
        for j in range(8)
    )

    # Regression examples only; the infinite claim rests on the affine proof.
    for h in (192, 384, 576, 768, 960):
        for x in (63, 63 + 768, 63 + 1536):
            assert all(
                n % 3 == 0
                and all(
                    iterate(shortcut, n, j) >= n
                    for j in range(1, 9)
                )
                for n in (x + i * h for i in range(8))
            )
    print("PASS: independent affine/parity S8, AP8 difference set, strict AP3 gap, depth-7 sharpness")


def iterate(f, x: int, k: int) -> int:
    for _ in range(k):
        x = f(x)
    return x

if __name__ == '__main__':
    main()
