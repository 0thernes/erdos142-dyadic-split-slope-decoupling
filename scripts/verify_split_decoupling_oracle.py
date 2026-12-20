#!/usr/bin/env python3
"""Finite consistency checks for the linear charge, periodic model and finite witnesses.
The universal inequalities require the Lean proofs.
"""
from fractions import Fraction
import sys


def verify_charge_and_countermodel() -> None:
    # Tight vertices
    d, b, c, l = Fraction(3, 5), Fraction(1, 5), Fraction(1), Fraction(4, 5)
    if not ((2 - d) * c <= b + 2 * d and l <= b + d and (l <= Fraction(4, 5))):
        raise ValueError('Check failed: (2 - d) * c <= b + 2 * d and l <= b + d and (l <= Fraction(4, 5))')
    if not (l == 2 * (b - c) + Fraction(34, 5) * (2 * d / (4 - d))):
        raise ValueError('Check failed: l == 2 * (b - c) + Fraction(34, 5) * (2 * d / (4 - d))')

    d0, b0, c0, l0 = Fraction(0), Fraction(4, 5), Fraction(2, 5), Fraction(4, 5)
    if not ((2 - d0) * c0 <= b0 + 2 * d0 and l0 <= b0 + d0 and (l0 <= Fraction(4, 5))):
        raise ValueError('Check failed: (2 - d0) * c0 <= b0 + 2 * d0 and l0 <= b0 + d0 and (l0 <= Fraction(4, 5))')
    if not (l0 == 2 * (b0 - c0) + Fraction(34, 5) * (2 * d0 / (4 - d0))):
        raise ValueError('Check failed: l0 == 2 * (b0 - c0) + Fraction(34, 5) * (2 * d0 / (4 - d0))')

    # Grid check of 34/5 bound
    for di in range(0, 40):
        dd = Fraction(di, 20)
        for ci in range(0, 11):
            cc = Fraction(ci, 10)
            for li in range(0, 9):
                ll = Fraction(li, 10)
                if ll > Fraction(4, 5):
                    continue
                bb = max(ll - dd, (2 - dd) * cc - 2 * dd)
                rhs = 2 * (bb - cc) + Fraction(34, 5) * (2 * dd / (4 - dd))
                if not (ll <= rhs):
                    raise ValueError('Check failed: ll <= rhs')

    # Exact periodic Nat countermodel rPeriodic(M, n) under FULL mono + sub + glue_tight + 4/3 doubling!
    def rPeriodic(M: int, n: int) -> int:
        return 2 * M * (n // (3 * M)) + min(2 * M, n % (3 * M))

    for M in [1, 2, 3, 5]:
        N = 8 * M
        if not (rPeriodic(M, 0) == 0):
            raise ValueError('Check failed: rPeriodic(M, 0) == 0')
        for a in range(N + 1):
            if a >= 1:
                if not (rPeriodic(M, a) > 0):
                    raise ValueError('Check failed: rPeriodic(M, a) > 0')
            if not (4 * rPeriodic(M, a) <= 3 * rPeriodic(M, 2 * a)):
                raise ValueError('Check failed: 4 * rPeriodic(M, a) <= 3 * rPeriodic(M, 2 * a)')
            if not (160 * rPeriodic(M, a) <= 137 * rPeriodic(M, 2 * a)):
                raise ValueError('Check failed: 160 * rPeriodic(M, a) <= 137 * rPeriodic(M, 2 * a)')
            for b_i in range(N + 1):
                if a <= b_i:
                    if not (rPeriodic(M, a) <= rPeriodic(M, b_i)):
                        raise ValueError('Check failed: rPeriodic(M, a) <= rPeriodic(M, b_i)')
                if not (rPeriodic(M, a + b_i) <= rPeriodic(M, a) + rPeriodic(M, b_i)):
                    raise ValueError('Check failed: rPeriodic(M, a + b_i) <= rPeriodic(M, a) + rPeriodic(M, b_i)')
        for a in range(3 * M + 2):
            for b_i in range(a + 2):
                for c_i in range(a + 2):
                    if not (rPeriodic(M, b_i) + rPeriodic(M, c_i) <= rPeriodic(M, a + b_i + c_i)):
                        raise ValueError('Check failed: rPeriodic(M, b_i) + rPeriodic(M, c_i) <= rPeriodic(M, a + b_i + c_i)')
        if not (rPeriodic(M, 3 * M) == 2 * M):
            raise ValueError('Check failed: rPeriodic(M, 3 * M) == 2 * M')
        if not (rPeriodic(M, 6 * M) == 2 * rPeriodic(M, 3 * M)):
            raise ValueError('Check failed: rPeriodic(M, 6 * M) == 2 * rPeriodic(M, 3 * M)')
        if not (3 * rPeriodic(M, 2 * M) == 2 * rPeriodic(M, 3 * M) + rPeriodic(M, 3 * M)):
            raise ValueError('Check failed: 3 * rPeriodic(M, 2 * M) == 2 * rPeriodic(M, 3 * M) + rPeriodic(M, 3 * M)')
    print("[PASS] Two tight vertices, finite charge grid and periodic samples verified.")


def verify_decoupling_quartet() -> None:
    def is_3ap_free(S):
        s = set(S)
        return not any(x < y and (2 * y - x) in s for x in S for y in S)

    def r3_exact(n):
        best = 0
        for mask in range(1 << n):
            S = [i for i in range(n) if (mask >> i) & 1]
            if len(S) > best and is_3ap_free(S):
                best = len(S)
        return best

    if not ((r3_exact(3), r3_exact(4), r3_exact(5), r3_exact(7), r3_exact(8), r3_exact(9), r3_exact(10)) == (2, 3, 4, 4, 4, 5, 5)):
        raise ValueError('Check failed: (r3_exact(3), r3_exact(4), r3_exact(5), r3_exact(7), r3_exact(8), r3_exact(9), r3_exact(10)) == (2, 3, 4, 4, 4, 5, 5)')
    if not (5 > 2 * 2):
        raise ValueError('Check failed: 5 > 2 * 2')
    if not (Fraction(5, 9) < Fraction(4, 7)):
        raise ValueError('Check failed: Fraction(5, 9) < Fraction(4, 7)')
    if not (Fraction(40) * Fraction(5, 9) + Fraction(4, 9) == Fraction(68, 3) < 24):
        raise ValueError('Check failed: Fraction(40) * Fraction(5, 9) + Fraction(4, 9) == Fraction(68, 3) < 24')

    # Triangular weight at k=3, n=9
    best4, best5 = -1, -1
    for mask in range(512):
        S = [i for i in range(9) if (mask >> i) & 1]
        if is_3ap_free(S):
            w = sum(2 * (9 - i) - 1 for i in S)
            if len(S) == 4:
                best4 = max(best4, w)
            elif len(S) == 5:
                best5 = max(best5, w)
    if not ((best4, best5) == (52, 47)):
        raise ValueError('Check failed: (best4, best5) == (52, 47)')

    # Prefix poisoning k=9, N=17 -> 26
    def is_9ap_free(S, N):
        s = set(S)
        for a in range(1, N + 1):
            for d in range(1, (N - a) // 8 + 1):
                if all(a + j * d in s for j in range(9)):
                    return False
        return True

    base17 = [i for i in range(1, 18) if i != 9]
    if not (is_9ap_free(base17, 17)):
        raise ValueError('Check failed: is_9ap_free(base17, 17)')
    for x in range(1, 18):
        if x != 9:
            if not (not is_9ap_free([i for i in range(1, 18) if i != x], 17)):
                raise ValueError('Check failed: not is_9ap_free([i for i in range(1, 18) if i != x], 17)')
    max_ext = max(
        16 + bin(m).count("1")
        for m in range(512)
        if is_9ap_free(base17 + [18 + j for j in range(9) if (m >> j) & 1], 26)
    )
    if not (max_ext == 22):
        raise ValueError('Check failed: max_ext == 22')
    fresh23 = [i for i in range(1, 27) if i not in (4, 11, 18)]
    if not (len(fresh23) == 23 and is_9ap_free(fresh23, 26)):
        raise ValueError('Check failed: len(fresh23) == 23 and is_9ap_free(fresh23, 26)')

    # Strong-doubling subadditive ramp2
    for M in [Fraction(2), Fraction(5), Fraction(10), Fraction(50)]:
        def ramp2(x: Fraction) -> Fraction:
            b = 1 + (1 - Fraction(1, 2) / M) * x
            return x if x <= b else b

        for k in range(1, 100):
            x = Fraction(k, 4)
            if not (ramp2(2 * x) >= (2 - 1 / M) * ramp2(x)):
                raise ValueError('Check failed: ramp2(2 * x) >= (2 - 1 / M) * ramp2(x)')
        if not (ramp2(2 * M) / ramp2(M) == 2):
            raise ValueError('Check failed: ramp2(2 * M) / ramp2(M) == 2')
        if not (ramp2(4 * M) / ramp2(2 * M) == 2 - 1 / (2 * M) < 2):
            raise ValueError('Check failed: ramp2(4 * M) / ramp2(2 * M) == 2 - 1 / (2 * M) < 2')

    print("[PASS] Finite decoupling checks and ramp samples passed.")


def main() -> int:
    verify_charge_and_countermodel()
    verify_decoupling_quartet()
    return 0


if __name__ == "__main__":
    sys.exit(main())
