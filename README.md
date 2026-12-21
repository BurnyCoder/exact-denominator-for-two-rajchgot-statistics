# The exact denominator for two Rajchgot statistics

[Read the proof (PDF)](rajchgot.pdf) · [Inspect the Lean theorem](Conjecture511/PowerSeries511.lean) · [Verification log](Conjecture511/verification.txt)

This repository contains a proof of Conjecture 5.11 from Dugan, Park and Selover,
[*A note on enumerating permutations by their Rajchgot index*](https://arxiv.org/abs/2612.29788v1).
It includes a five-page mathematical argument, a Lean 4 formalization and an independent Python calculation.

## Result

Let $v_{i,j}(n)$ count permutations of length $n$ whose Rajchgot index exceeds the inversion number by $i$ and the major index by $j$.
For all nonnegative integers $i,j$, the generating function satisfies

$$
V_{i,j}(x) = \sum_{n\ge 1} v_{i,j}(n)x^n
= \frac{P_{i,j}(x)}{(1-2x)^{i+1}(1-x)^j},
\qquad P_{i,j}\in\mathbb Z[x], \quad \deg P_{i,j}\le 3i+2j+2.
$$

**What Lean verifies.** The theorem `Raj.conjecture511_ordinary` proves the generating function identity and the degree bound using ordinary permutations of $1,\ldots,n$. Lean writes the factors as $2X-1$ and $X-1$, which changes the numerator by an overall sign. The [formalization guide](Conjecture511/README.md) explains the proof and both conventions for the empty permutation.

**What the written proof adds.** Section 4 of the [PDF](rajchgot.pdf) argues that no denominator factor cancels and derives an asymptotic formula. These stronger claims remain outside the Lean formalization. The [LaTeX source](rajchgot.tex) is included.

## Reproduce the checks

With Lean 4.19.0, check the coefficient proof and replay its declarations using only the Lean standard library.

```sh
cd Conjecture511
bash verify.sh --core
```

For the full Mathlib build, follow the [project instructions](Conjecture511/README.md#reproduce-the-checks). The [original project archive](Conjecture511-Lean4.zip) contains the same files as the [unpacked directory](Conjecture511/).

From the repository root, run the [Python checks](rajchgot_check.py) with Python 3.10 or later. The second command computes a single numerator.

```sh
python3 rajchgot_check.py
python3 rajchgot_check.py 2 2
```

For example, the first nonzero counts for $i=j=2$ are $4,33,119$ at lengths $5,6,7$. The corresponding numerator is

$$
P_{2,2}(x) = x^5 (4+x-45x^2+66x^3-20x^4).
$$
