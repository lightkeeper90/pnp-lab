"""E06. How much does a quantum computer speed up a blind search?

Branch: quantum computing.
Plain words: hide one prize in N closed boxes. A normal computer has to open
about N/2 boxes on average. This script simulates Grover's quantum search
exactly, amplitude by amplitude, and counts how many quantum steps it takes
before the prize is found almost surely. The count grows like the square root
of N: a real saving, but a quadratic one, not an exponential one.

Run:  python experiments/e06_grover.py
"""
import math

from common import Rng, run

SEED = 20261126
KS = list(range(4, 15))   # N = 2^4 .. 2^14 boxes


def r4(x):
    """Round a float to 4 decimals, refusing values that sit on a rounding edge."""
    scaled = x * 1e4
    assert abs(scaled - math.floor(scaled) - 0.5) > 1e-6, "value sits on a rounding edge"
    return round(x, 4)


def grover_step(amp, marked):
    """One Grover iteration on a real state vector: oracle, then inversion about the mean."""
    amp[marked] = -amp[marked]                 # the oracle call: flip the marked amplitude
    twice_mean = 2.0 * math.fsum(amp) / len(amp)
    return [twice_mean - a for a in amp]       # inversion about the mean


def search(k, marked):
    """Run Grover until the success probability first drops. Returns (steps, peak probability)."""
    size = 1 << k
    amp = [1.0 / math.sqrt(size)] * size       # equal superposition
    theta = math.asin(1.0 / math.sqrt(size))
    prev = amp[marked] ** 2
    assert abs(prev - 1.0 / size) < 1e-12
    t = 0
    while True:
        amp = grover_step(amp, marked)
        t += 1
        p = amp[marked] ** 2
        # check 1: the state stays a unit vector
        assert abs(math.fsum(a * a for a in amp) - 1.0) < 1e-9, "state vector lost its length"
        # check 2: the simulated probability equals the textbook closed form
        assert abs(p - math.sin((2 * t + 1) * theta) ** 2) < 1e-9, "simulation disagrees with the closed form"
        # check 3: every unmarked box has the same amplitude
        other = amp[0] if marked != 0 else amp[1]
        assert max(abs(a - other) for i, a in enumerate(amp) if i != marked) < 1e-12
        if p < prev:
            return t - 1, prev
        prev = p


def compute():
    rng = Rng(SEED)
    rows = []
    for k in KS:
        size = 1 << k
        marked = rng.below(size)
        steps, peak = search(k, marked)
        predicted = math.floor(math.pi / 4 * math.sqrt(size))
        assert abs(steps - predicted) <= 1, "peak is not at about (pi/4)*sqrt(N)"
        assert peak > 0.9, "peak probability is unexpectedly low"
        classical = size // 2
        rows.append({"k": k, "boxes": size, "marked_box": marked,
                     "grover_steps_at_first_peak": steps,
                     "peak_success_probability": r4(peak),
                     "floor_pi_over_4_sqrt_n": predicted,
                     "classical_average_checks_n_over_2": classical,
                     # exact integer rounding of classical / steps to 4 decimals
                     "classical_over_grover": (2 * classical * 10000 + steps) // (2 * steps) / 10000})
    # growth: when N is multiplied by 4, the step count should double, the classical count quadruple
    growth = []
    for a, b in zip(rows, rows[2:]):
        s0, s1 = a["grover_steps_at_first_peak"], b["grover_steps_at_first_peak"]
        growth.append({"from_boxes": a["boxes"], "to_boxes": b["boxes"],
                       "grover_steps_ratio": (2 * s1 * 10000 + s0) // (2 * s0) / 10000,
                       "classical_checks_ratio": 4.0})
    data = {"seed": SEED, "rows": rows, "growth_when_boxes_times_4": growth}
    summary = ["N=2^%d=%d: Grover peaks after %d steps (prob %.4f), floor(pi/4*sqrt(N))=%d, classical average %d"
               % (r["k"], r["boxes"], r["grover_steps_at_first_peak"], r["peak_success_probability"],
                  r["floor_pi_over_4_sqrt_n"], r["classical_average_checks_n_over_2"]) for r in rows]
    summary.append("boxes x4 -> Grover steps x%s (last pair), classical checks x4"
                   % growth[-1]["grover_steps_ratio"])
    return data, summary


if __name__ == "__main__":
    run("e06_grover", "quantum-computing",
        "How many steps does Grover's quantum search need to find one marked item among N, compared with the N/2 checks of a classical search?",
        compute)
