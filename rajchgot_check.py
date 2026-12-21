#!/usr/bin/env python3
"""Check and compute the series in Dugan, Park and Selover, arXiv:2612.29788.

No dependencies beyond Python 3.10+.  Run without arguments for the checks.
For a single numerator use e.g. python rajchgot_check.py 2 2
The denominator convention is (1-2x)^(i+1) (1-x)^j, with zero constant
term in the series itself.  The program uses exact integers throughout.

The primary computation prepends letters using LIS lengths of nested
subwords. A separate computation groups histories of right insertions
as in the companion note. LIS means longest increasing subsequence.
The polynomial degree bound in the note makes coefficient extraction finite.
Brute-force tests and extra coefficients act only as consistency checks.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import comb, factorial
import argparse


def statistics(w):
    """Evaluate the definitions by a right-to-left LIS calculation."""
    n = len(w)
    length = [1] * n
    inv = maj = 0
    for s in range(n - 1, -1, -1):
        for t in range(s + 1, n):
            if w[t] < w[s]:
                inv += 1
            elif length[t] >= length[s]:
                length[s] = 1 + length[t]
        if s + 1 < n and w[s] > w[s + 1]:
            maj += s + 1
    raj = n * (n + 1) // 2 - sum(length)
    return raj - inv, raj - maj


def coefficients(imax, jmax, cap):
    """Return counts by n and (i,j), only within the given nonnegative limits.

    For a nonempty permutation of length n, the state stores its number a
    of ascents, number f of letters above its first letter, profile L, I, J.
    L[t] is the LIS length in the subword made of the largest t values.

    Prepend a letter with t larger old letters. Only its own codes are new.
    The new letter begins a longest subsequence of length 1+L[t]. Its
    contributions to I,J are t-L[t] and a+(t>f)-L[t]. Both are nonnegative.
    For the new top s letters, if s<=t the old profile stays. Otherwise the
    longest subsequence either skips the new letter or starts with it.
    """
    counts = [Counter() for _ in range(cap + 1)]
    states = Counter({(0, 0, (0, 1), 0, 0): 1})
    for n in range(1, cap + 1):
        new = Counter()
        for (a, f, L, i, j), multiplicity in states.items():
            counts[n][i, j] += multiplicity
            if n == cap:
                continue
            # L[t] <= t and L[t] <= a+1 give these safe pruning bounds.
            t_min = max(0, a - (jmax - j))
            t_max = min(n, a + 1 + (imax - i))
            for t in range(t_min, t_max + 1):
                asc = a + int(t > f)
                ii, jj = i + t - L[t], j + asc - L[t]
                if ii > imax or jj > jmax:
                    continue
                head = L[t] + 1
                profile = L[:t + 1] + tuple(max(head, v) for v in L[t:])
                new[asc, t, profile, ii, jj] += multiplicity
        states = new
    return counts


def degree_bound(i, j):
    return 3 * i + 2 * j + 2


def numerator(counts, i, j):
    """Multiply a series by the proposed denominator, through the last input."""
    coeffs = [row[i, j] for row in counts]
    for c in [2] * (i + 1) + [1] * j:
        coeffs = [coeffs[0]] + [v - c * u for u, v in zip(coeffs, coeffs[1:])]
    while coeffs and coeffs[-1] == 0:
        coeffs.pop()
    return coeffs


def half_limit(p, j):
    """Value of (1-2x)^(i+1) V_ij at x=1/2."""
    return 2**j * sum(Fraction(c, 2**k) for k, c in enumerate(p))


def append_rank(w, k):
    """Append rank k and preserve the order of the old letters."""
    return tuple(v + int(v >= k) for v in w) + (k,)


def compositions(r):
    """Ordered positive summands, with the empty tuple for r=0."""
    if not r:
        yield ()
    for k in range(1, r + 1):
        for rest in compositions(r - k):
            yield (k,) + rest


def lower_blocks(w, budget):
    """All possible strings of positive-cost lower steps, including empty."""
    yield w, 0, 0
    for r in range(1, min(budget + 1, w[-1])):
        for z, used, steps in lower_blocks(append_rank(w, r + 1), budget - r):
            yield z, used + r, steps + 1


def by_histories(i, j, extra_minima=0):
    """Independent implementation of the finite sum in the proof.

    Each term (r,s,t) means x^r (1-2x)^s (1-x)^t AFTER clearing
    the common denominator. For the upper steps we evaluate the statistics
    on a representative of each family. Replacing the shortest legal runs
    by longer ones (extra_minima) should never change their contributions.
    This implementation is for small i,j since it enumerates all N! prefixes.
    """
    N = i + j + 1
    terms = Counter()

    def extend(w, a, b, q, prior_d, power):
        # w is the representative. power uses the shortest possible runs.
        if b == j:
            # No more positive-cost upper steps. Enumerate the tail.
            for tail in compositions(i - a):
                optional = 0
                last = w[-1]
                for r in tail:
                    optional += int(last >= r + 1)
                    last = r + 1
                terms[power + 2 * len(tail) - optional,
                      i - len(tail), j - q + optional] += 1
            return
        for z, used, steps in lower_blocks(w, i - a):
            for d in range(1, min(prior_d, j - b) + 1):
                # If an upper step cannot follow z immediately, insert a minimum.
                epsilon = int(z[-1] >= len(z) + 1 - d)
                if q > 0 or steps > 0:
                    assert not epsilon
                y = z
                for _ in range(epsilon + extra_minima):
                    y = append_rank(y, 1)
                k = len(y) + 1 - d
                assert k > y[-1]
                y = append_rank(y, k)
                aa, bb = statistics(y)
                assert bb - b - d == aa - a - used >= 0
                if aa <= i and bb <= j:
                    extend(y, aa, bb, q + 1, d, power + steps + epsilon + 1)

    for n in range(1, N + 1):
        for w in permutations(range(1, n + 1)):
            a, b = statistics(w)
            if n == N and a <= i and b <= j:
                extend(w, a, b, 0, j, N)
            if n < N and (a, b) == (i, j):
                terms[n, i + 1, j] += 1
    result = [0] * (degree_bound(i, j) + 1)
    for (r, s, t), multiplicity in terms.items():
        for u in range(s + 1):
            for v in range(t + 1):
                result[r + u + v] += (multiplicity * comb(s, u) * (-2)**u
                                       * comb(t, v) * (-1)**v)
    while result and not result[-1]:
        result.pop()
    return result


def check():
    # Compare every observed pair, without pruning, on all permutations up to 9.
    total = 0
    size = 9
    all_pairs = coefficients(size * size, size * size, size)
    for n in range(1, size + 1):
        direct = Counter(statistics(w) for w in permutations(range(n)))
        assert direct == all_pairs[n], n
        assert sum(direct.values()) == factorial(n)
        total += factorial(n)
    print(f"Direct check passed for all {total:,} nonempty permutations up to n={size}.")
    cap, imax, jmax = 38, 5, 5
    counts = coefficients(imax, jmax, cap)
    for n in range(1, size + 1):
        assert counts[n] == Counter({(i, j): c for (i, j), c in all_pairs[n].items()
                                     if i <= imax and j <= jmax})
    examples = {
        (0, 0): [0, 1],
        (0, 1): [0, 0, 0, 1],
        (1, 0): [0, 0, 0, 1],
        (1, 1): [0, 0, 0, 0, 2, -3],
        (2, 2): [0, 0, 0, 0, 0, 4, 1, -45, 66, -20],
    }
    for j in range(jmax + 1):
        base = half_limit(numerator(counts, 0, j), j)
        for i in range(imax + 1):
            p = numerator(counts, i, j)
            assert cap > degree_bound(i, j)
            assert len(p) - 1 <= degree_bound(i, j), (i, j, p)
            assert 0 < half_limit(p, j) == base / (4**i), (i, j)
            if j:
                assert (-1)**i * sum(p) > 0, (i, j)
            if (i, j) in examples:
                assert p == examples[i, j], (i, j, p)
    print(f"Checked degree bounds and pole evaluations for 0 <= i,j <= 5 through n={cap}.")
    for i in range(4):
        for j in range(4):
            expected = numerator(counts, i, j)
            for extra in (0, 3):
                assert by_histories(i, j, extra) == expected, (i, j, extra)
    print("Grouped histories match the independent calculation for 0 <= i,j <= 3.")
    print("P_22, coefficients in ascending order:", numerator(counts, 2, 2))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the consistency checks use assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("indices", type=int, nargs="*", help="optional nonnegative i j")
    args = parser.parse_args()
    if not args.indices:
        check()
    elif len(args.indices) != 2 or min(args.indices) < 0:
        parser.error("supply two nonnegative indices or omit both")
    else:
        i, j = args.indices
        table = coefficients(i, j, degree_bound(i, j))
        p = numerator(table, i, j)
        print("P (constant term first):", p)
        print(f"Denominator: (1 - 2x)^{i+1} (1 - x)^{j}")
        print("Leading pole coefficient at x = 1/2:", half_limit(p, j))
