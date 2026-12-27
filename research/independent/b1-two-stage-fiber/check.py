"""Exact affine replay and full four-clock inverse fiber for a B1 target ray."""

def normalized_ray(t_slope: int, t_offset: int, clocks: int) -> tuple[int, int, int]:
    heights = (0, 0, 0, 1, 0, 0, 1)
    a, b, phase = 6 * t_slope, 6 * t_offset, 1
    for _ in range(clocks):
        assert a % 2 == 0 and b > 0
        bit = b % 2
        multiplier = 3 if bit == heights[phase] else 1
        a, b = multiplier * a // 2, (multiplier * b + bit) // 2
        phase = (phase + 1) % 7
    return a, b, phase


def physical_ray(t_slope: int, t_offset: int, clocks: int) -> tuple[int, int, int]:
    heights = (0, 0, 0, 1, 0, 0, 1)
    impulses = (0, 0, 1, -1, 0, 1, -1)
    a, b, phase = 6 * t_slope, 6 * t_offset - 1, 1
    for _ in range(clocks):
        assert a % 2 == 0 and b > 0
        if b % 2:
            a, b = 3 * a // 2, (3 * b + 1) // 2 + impulses[phase]
        else:
            a, b = a // 2, b // 2 + impulses[phase]
        phase = (phase + 1) % 7
    return a, b + 1 - heights[phase], phase


def check_two_stage() -> None:
    # t -> u is an 11/4-clock merger; u -> w is a 4/4-clock merger.
    rays = ((1024, 28, 11), (648, 18, 4), (216, 6, 4))
    for ray in rays:
        assert normalized_ray(*ray) == (6561, 183, 5)
        assert physical_ray(*ray) == (6561, 183, 5)
    # Pullback of u = 18 (mod 24) is satisfied for the entire t-ray.
    assert 648 % 24 == 0 and 18 % 24 == 18
    # Original-rank gap is positive for every nonnegative parameter.
    assert 28 - 6 > 0 and 1024 - 216 > 0
    # The first-stage ray t=8+1024v meets u=5+648v, but its u violates
    # the second guard. At v=0 the false partner w=1 does not meet u=5.
    assert normalized_ray(0, 8, 11) == normalized_ray(0, 5, 4)
    assert normalized_ray(0, 5, 4) != normalized_ray(0, 1, 4)
    # Complete four-step inverse fiber over the target endpoint ray.
    fiber_rows = {
        1: (81, 12), 2: (81, 21), 3: (9, 4), 4: (27, 14),
        5: (27, 18), 6: (243, 183), 7: (27, 24), 8: (81, 81),
    }
    for r, (a, b) in fiber_rows.items():
        assert normalized_ray(8, r, 4) == (a, b, 5)
        assert physical_ray(8, r, 4) == (a, b, 5)
        if r in (2, 6):
            assert (183 - b) % a == 0 and 6561 % a == 0
        else:
            assert (183 - b) % a != 0 and 6561 % a == 0
    # The two exact solutions for every v>=0 are u=18+648v and w=6+216v.
    assert (183 - 21) // 81 == 2 and 6561 // 81 == 81
    assert (183 - 183) // 243 == 0 and 6561 // 243 == 27
    print("PASS: two-stage whole rays, independent normalized/physical replay, guard counterexample")


if __name__ == "__main__":
    check_two_stage()
