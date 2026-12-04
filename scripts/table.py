#!/usr/bin/env python3
"""Print the tables of NOTE.md from the constants proved in Lean.

Standard library only. The exception counts are those of the Lean lemmas
`G512.FriThreeFold.foldingError_le_{zero,one,two}` (ours) and
`G512.FriThreeFoldTheta.johnson_le_{zero,one,two}` (Johnson baseline). Exact comparisons with
2^-128 use rational arithmetic; the log2 columns are floating point, for reading only. Lean proves
each statement's total is at most 2^-128; this script does not replace that proof.
"""
from fractions import Fraction as Fr
from math import log2

P = 2**64 - 2**32 + 1           # Goldilocks
K = P**3                        # |K|, K = GF(p^3)
OURS = (968363869378722615, 18131151965624, 264359890920)
JOHNSON = (1135616881923825356, 549629263, 35154512)
TARGET = Fr(1, 2**128)


def total(counts, theta, delta, l):
    """Folding bound plus query term: sum(counts)/|K| + (1 - min(theta, delta))^l."""
    q = (1 - min(theta, delta)) ** l
    return Fr(sum(counts), K) + q, q


def show(x):
    """Write x over 8192 or 2048 when it fits, as in NOTE.md."""
    if x.denominator == 2048:
        return str(x)
    if (x * 8192).denominator == 1:
        return f"{x * 8192}/8192"
    return str(x)


def lg(x):
    return log2(x.numerator) - log2(x.denominator)


ROWS = [  # (Lean statement, bound, theta, delta, l)
    ("ours_116", OURS, Fr(4383, 8192), Fr(4383, 8192), 116),
    ("johnson_127_delta_4383", JOHNSON, Fr(1031, 2048), Fr(4383, 8192), 127),
    ("ours_116_delta_4382", OURS, Fr(4382, 8192), Fr(4382, 8192), 116),
    ("johnson_127_delta_4382", JOHNSON, Fr(1031, 2048), Fr(4382, 8192), 127),
    ("johnson_127_delta_4121", JOHNSON, Fr(4121, 8192), Fr(4121, 8192), 127),
]


def main():
    print("Folding bounds (sum of the three rounds, divided by |K|):")
    for name, c in (("ours", OURS), ("Johnson", JOHNSON)):
        print(f"  {name:8} {sum(c)} / |K|  ~ 2^{lg(Fr(sum(c), K)):.3f}   rounds ~ "
              + ", ".join(f"2^{log2(x):.2f}" for x in c))
    print()
    print(f"{'statement':26} {'bound':8} {'theta':10} {'delta':10} {'l':>4}  {'query term':>11}"
          f"  {'total':>11}  total <= 2^-128")
    for name, c, th, de, l in ROWS:
        t, q = total(c, th, de, l)
        print(f"{name:26} {'ours' if c is OURS else 'Johnson':8} {show(th):10} {show(de):10} {l:>4}"
              f"  2^{lg(q):.3f}  2^{lg(t):.3f}  {t <= TARGET}")
    print()
    print("Grid limits of the bound formulas (theta = delta; not limits of the verifier):")
    for name, c, d, l in (("ours, 116 queries", OURS, Fr(4381, 8192), 116),
                          ("Johnson, 127 queries", JOHNSON, Fr(4120, 8192), 127)):
        t, _ = total(c, d, d, l)
        print(f"  {name:22} at delta = {show(d)}: total ~ 2^{lg(t):.3f}, <= 2^-128: {t <= TARGET}")
    print()
    print("Query-term floors (query term alone, at the agreement limits):")
    print(f"  ours:    (238/512)^115 ~ 2^{115 * log2(238 / 512):.2f}; "
          f"{-log2(238 / 512):.3f} bits per query")
    print(f"  Johnson: (254/512)^126 ~ 2^{126 * log2(254 / 512):.2f}; "
          f"{-log2(254 / 512):.3f} bits per query")


if __name__ == "__main__":
    main()
