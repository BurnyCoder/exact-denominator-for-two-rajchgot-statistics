import Permutations511
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Conjecture 5.11 as an identity of formal power series over the integers

See Raj.conjecture511_powerSeries and Raj.conjecture511_quotient.
The first clears the denominator. The second explicitly divides by a
unit in the power series ring, whose constant coefficient is 1 or -1.
-/

namespace Raj
open PowerSeries

/-- The generating function of permutations with the specified differences. -/
def generating (i j : ℕ) : PowerSeries ℤ := PowerSeries.mk (V i j)

theorem series_mulLinear (k : ℤ) (f : Seq) :
    PowerSeries.mk (mulLinear k f) =
    (PowerSeries.C ℤ k * X - 1) * PowerSeries.mk f := by
  rw [sub_mul, one_mul, mul_assoc]
  apply PowerSeries.ext
  intro n
  rw [map_sub, coeff_C_mul, coeff_mk, coeff_mk]
  cases n with
  | zero => rw [coeff_zero_X_mul, mul_zero, zero_sub, mulLinear]
  | succ n => rw [coeff_succ_X_mul, coeff_mk, mulLinear]

theorem series_powLinear (k : ℤ) (a : ℕ) (f : Seq) :
    PowerSeries.mk (powLinear k a f) =
    (PowerSeries.C ℤ k * X - 1)^a * PowerSeries.mk f := by
  induction a with
  | zero => simp [powLinear]
  | succ a ih =>
    rw [powLinear, series_mulLinear, ih, pow_succ', mul_assoc]

theorem product_eq (i j : ℕ) (s : Seq) :
    (2 * X - 1)^(i+1) * (X - 1)^j * PowerSeries.mk s =
      PowerSeries.mk (powLinear 2 (i+1) (powLinear 1 j s)) := by
  rw [series_powLinear, series_powLinear, map_ofNat, map_one, one_mul, mul_assoc]

/-- The same degree estimate works for any choice of constant term. -/
theorem bounded_of_tail (i j : ℕ) (s : Seq) (hs : ∀ n, s (n+1) = V i j (n+1)) :
    ∃ h : Polynomial ℤ, h.natDegree ≤ 3*i+2*j+2 ∧
      (2 * X - 1)^(i+1) * (X - 1)^j * PowerSeries.mk s = (h : PowerSeries ℤ) := by
  have ht := (good_V i j).shift 1
  rw [← funext hs] at ht
  have hg : Good (i+1) j (i+1+(i+j+1)) s :=
    (Good.ofShift (f := s) (t := 1) ht).later (by omega)
  rw [product_eq]
  let f := powLinear 2 (i+1) (powLinear 1 j s)
  refine ⟨trunc (3*i+2*j+2+1) (PowerSeries.mk f), ?_, ?_⟩
  · exact Nat.le_of_lt_succ (natDegree_trunc_lt _ _)
  apply PowerSeries.ext
  intro n
  rw [Polynomial.coeff_coe, coeff_trunc]
  split
  · rfl
  · let m := n - (j+(i+1))
    have he : n = m+j+(i+1) := by omega
    rw [coeff_mk, he, denom_rep, hg m (by omega)]

/-- An explicit degree bound in addition to the stated conjecture. -/
theorem conjecture511_bounded (i j : ℕ) :
    ∃ h : Polynomial ℤ, h.natDegree ≤ 3*i+2*j+2 ∧
      (2 * X - 1)^(i+1) * (X - 1)^j * generating i j = (h : PowerSeries ℤ) :=
  bounded_of_tail i j (V i j) (fun _ => rfl)

/-- The variant where the empty permutation is also counted. -/
theorem conjecture511_with_empty (i j : ℕ) :
    ∃ h : Polynomial ℤ, h.natDegree ≤ 3*i+2*j+2 ∧
      (2 * X - 1)^(i+1) * (X - 1)^j * PowerSeries.mk (Ordinary.countWithEmpty i j) =
        (h : PowerSeries ℤ) := by
  apply bounded_of_tail
  intro n
  exact Ordinary.count_eq_V i j (n+1)

/-- Conjecture 5.11 (25) of Dugan, Park and Selover. -/
theorem conjecture511_powerSeries (i j : ℕ) :
    ∃ h : Polynomial ℤ, (2 * X - 1)^(i+1) * (X - 1)^j * generating i j =
      (h : PowerSeries ℤ) := by
  obtain ⟨h,_,hh⟩ := conjecture511_bounded i j
  exact ⟨h,hh⟩

theorem denom_unit (i j : ℕ) :
    IsUnit ((2 * X - 1)^(i+1) * (X - 1)^j : PowerSeries ℤ) := by
  rw [isUnit_iff_constantCoeff]
  simp
  exact (isUnit_one.neg).pow j

/-- The quotient formulation, with d the denominator viewed as a unit. -/
theorem conjecture511_quotient (i j : ℕ) :
    ∃ (h : Polynomial ℤ) (d : (PowerSeries ℤ)ˣ),
      (d : PowerSeries ℤ) = (2 * X - 1)^(i+1) * (X - 1)^j ∧
      generating i j = (h : PowerSeries ℤ) * ↑(d⁻¹) := by
  obtain ⟨h,hh⟩ := conjecture511_powerSeries i j
  obtain ⟨d,hd⟩ := denom_unit i j
  refine ⟨h,d,hd,?_⟩
  rw [← hh, ← hd, mul_comm (d : PowerSeries ℤ), mul_assoc, Units.mul_inv, mul_one]

/-- Statement with the ordinary permutations 1,...,n and Mathlib's
formal power series. The numerator degree estimate is additional. -/
theorem conjecture511_ordinary (i j : ℕ) :
    ∃ h : Polynomial ℤ, h.natDegree ≤ 3*i+2*j+2 ∧
      (2 * X - 1)^(i+1) * (X - 1)^j * PowerSeries.mk (Ordinary.count i j) =
        (h : PowerSeries ℤ) := by
  rw [funext (Ordinary.count_eq_V i j)]
  exact conjecture511_bounded i j

end Raj

#print axioms Raj.conjecture511_ordinary
#print axioms Raj.conjecture511_with_empty
#print axioms Raj.conjecture511_bounded
#print axioms Raj.conjecture511_powerSeries
#print axioms Raj.conjecture511_quotient
