# Conjecture 5.11 in Lean 4

This project proves equation (25) from William T. Dugan, GaYee Park and Jesse Selover,
[A note on enumerating permutations by their Rajchgot index](https://arxiv.org/abs/2612.29788).
The main statement is `Raj.conjecture511_ordinary` in [PowerSeries511.lean](PowerSeries511.lean).

For all nonnegative integers $i,j$, let $V_{i,j}$ count nonempty permutations by length with $\mathrm{raj}-\mathrm{inv}=i$ and $\mathrm{raj}-\mathrm{maj}=j$. Lean proves the following identity in $\mathbb Z[[X]]$ for some $h\in\mathbb Z[X]$.

$$
(2X-1)^{i+1}(X-1)^j V_{i,j}(X) = h(X),
\qquad \deg h \le 3i+2j+2.
$$

The degree estimate strengthens (25). The project does not cover the claims about absence of cancellation, exact pole orders or asymptotic growth from the accompanying informal draft.

## Reproduce the checks

Use Lean 4.19.0. The `lean-toolchain` file selects this version with elan. Run the commands from the unpacked project directory.

The coefficient proof uses only Lean's standard library. The following command checks the whole combinatorial argument for all indices, including the bound.

```sh
lean -DwarningAsError=true Conjecture511.lean
```

For the additional kernel replay of this proof, run `bash verify.sh --core`. No Mathlib installation is needed for either core check.

The full project uses Mathlib v4.19.0. With Git, Lake and network access, fetch the cached dependencies, build the three theorem modules and run the checks.

```sh
lake exe cache get Mathlib.Data.List.Permutation Mathlib.Data.List.Sublists Mathlib.RingTheory.PowerSeries.Trunc Mathlib.RingTheory.PowerSeries.Inverse
lake --wfail build
lake env bash verify.sh
```

The cache command can also be run as `lake exe cache get` to download all of Mathlib's prebuilt files. The dependency versions are pinned in `lake-manifest.json`. This archive includes sources only. The recorded runs used the pinned dependency sources and binary caches already installed locally, with Lake's package-path overrides. Those overrides are specific to the verification machine and are unnecessary with a normal checkout.

## What to inspect

| Declaration | Role |
|---|---|
| `Raj.Ordinary.count` | Direct definition using Mathlib permutations of the list $[1,\ldots,n]$. |
| `Raj.Ordinary.anchored` | Enumerates all subsequences of the suffix and takes the longest whose extension by the starting letter is strictly increasing. |
| `Raj.Ordinary.count_eq_V` | Proves that the direct definition agrees with the rank representation at every length. |
| `Raj.best_exact` | Establishes both attainability and maximality of the subsequence length used in the recurrence. |
| `Raj.mem_perms`, `Raj.perms_nodup` | Show that insertion histories enumerate every permutation exactly once. |
| `Raj.degree_bound`, `Raj.conjecture511` | Prove coefficient vanishing above the degree bound and give an integer list for the numerator. |
| `Raj.conjecture511_ordinary` | Expresses the result for the direct count as an equality in Mathlib's power series ring. |
| `Raj.denom_unit`, `Raj.conjecture511_quotient` | Establish invertibility over the integers and give the quotient form using the inverse of a unit. |
| `Raj.conjecture511_with_empty` | Includes the empty permutation. This changes only the constant term for $(i,j)=(0,0)$. |

The introduction of the paper starts the sum at $n=1$. The entry for $(0,0)$ in Table 1 has constant coefficient one. Both conventions are covered.

## How the proof works

1. Encode a letter of value $x$ by its rank $n-x$. Appending rank zero inserts the new maximum, and appending rank $n$ inserts the new minimum. The proof calculates the changes in the three statistics directly.
2. Keep a row for each starting position, recording its longest increasing subsequence length when the largest $d$ letters are excluded. Rows that are constant over all affordable cutoffs can be ignored in comparisons. This replaces the informal argument about increasing ascent tops and the lengths of intervening runs.
3. After $i+j+1$ letters, the affordable insertion ranks lie in two disjoint ranges. Each non-extreme choice reduces at least one remaining budget. Theorems `frozen`, `identical` and `DD` control repetitions of zero-cost choices. When a positive major-index difference remains to be earned, appending a maximum makes that target unreachable.
4. For a sequence $f$, define $D_k f(n)=k f(n)-f(n+1)$. Induction on the sum of remaining budgets shows that $D_2^{i+1}D_1^j V_{i,j}$ vanishes from index $2i+j+2$ on. Multiplication by $kX-1$ gives $D_k$ after dropping one coefficient. Restoring all $i+1+j$ shifts gives zero coefficients from $3i+2j+3$ on.
5. Mathlib truncation constructs the polynomial. The denominator is a unit since the constant coefficient is $1$ or $-1$.

## Verification record

`verification.txt` records a clean compilation, axiom reports, kernel replay and example checks. `standalone.txt` records the core check in isolation and `build.txt` records the Lake build. `SHA256SUMS` covers the project files and logs.

[Replay511.lean](Replay511.lean) starts from each module's imports and submits the compiled logical declarations to Lean's kernel again using `Lean.Environment.replay`. It rejects newly introduced axioms and checks that the requested theorem names were absent before replay and present afterwards. The skipped entries in the log are compiler-generated executable helpers. Replay uses Lean's own kernel. The named theorems report only `propext`, `Classical.choice` and `Quot.sound`.

[Examples511.lean](Examples511.lean) contains executable checks and prints the types of the principal theorems. None of the proof modules imports the examples or the replay script.
