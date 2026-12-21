import Conjecture511
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Sublists

/-!
# An alternative definition using all permutations of 1,...,n

Here the letters have their ordinary order. For each initial letter
we enumerate all subsequences of the remaining suffix and take a
maximum over the strictly increasing ones that follow this letter.
This file proves that the resulting coefficients equal Raj.V.
-/
namespace Raj.Ordinary

/-- Longest increasing subsequence anchored at the first letter x. -/
def anchored (x : ℕ) (xs : List ℕ) : ℕ :=
  1 + (((xs.sublists.filter (fun t => decide ((x :: t).Pairwise (· < ·)))).map
    List.length).max?).getD 0

def rajchgot : List ℕ → ℕ
  | [] => 0
  | x :: xs => (xs.length + 1 - anchored x xs) + rajchgot xs

def inversions : List ℕ → ℕ
  | [] => 0
  | x :: xs => (xs.filter (· < x)).length + inversions xs

def majorFrom (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: xs => (if x > y then p else 0) + majorFrom (p+1) (y :: xs)

def major (w : List ℕ) := majorFrom 1 w

/-- List.range' 1 n is the list [1,2,...,n]. -/
def countWithEmpty (i j n : ℕ) : ℤ :=
    (((List.range' 1 n).permutations.filter (fun w => decide
      ((rajchgot w : ℤ) - inversions w = i ∧ (rajchgot w : ℤ) - major w = j))).length : ℤ)

/-- The generating series in the paper's introduction starts at n=1. -/
def count (i j n : ℕ) : ℤ := if n = 0 then 0 else countWithEmpty i j n

def decode (n : ℕ) (w : Word) : List ℕ := w.map (fun x => n-x)

theorem decode_range (n : ℕ) : (decode n (List.range n)).Perm (List.range' 1 n) := by
  induction n with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    rw [List.range_succ_eq_map, List.range'_1_concat, Nat.add_comm 1 n]
    have he : decode (n+1) (0 :: (List.range n).map Nat.succ) =
        (n+1) :: decode n (List.range n) := by
      simp [decode,List.map_map,Function.comp_def]
    rw [he]
    exact (ih.cons _).trans (List.perm_append_comm (l₁ := [n+1]))

theorem decode_enumeration (n : ℕ) :
    ((perms n).map (decode n)).Perm (List.range' 1 n).permutations := by
  have he : (perms n).Perm (List.range n).permutations := by
    apply (List.perm_ext_iff_of_nodup (perms_nodup n)
      (List.nodup_permutations _ List.nodup_range)).mpr
    intro w
    rw [mem_perms, List.mem_permutations]
    constructor
    · rintro ⟨hw,hl⟩
      unfold Valid at hw
      rwa [hl] at hw
    · intro hw
      have hl := hw.length_eq.trans List.length_range
      exact ⟨by unfold Valid; rwa [hl],hl⟩
  apply (he.map (decode n)).trans
  unfold decode
  rw [List.map_permutations]
  exact (decode_range n).permutations

theorem chain_iff {n x : ℕ} (hx : x < n) (z : Word) :
    Chain 0 x z ↔ ((n-x) :: decode n z).Pairwise (· < ·) := by
  induction z generalizing x with
  | nil => simp [decode,Chain]
  | cons y ys ih =>
    have he : decode n (y :: ys) = (n-y) :: decode n ys := rfl
    rw [he,Chain,List.pairwise_cons]
    constructor
    · rintro ⟨⟨_,hy⟩,hc⟩
      have hp := (ih (by omega : y < n)).mp hc
      refine ⟨?_,hp⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · omega
      · have := (List.pairwise_cons.mp hp).1 a ha
        omega
    · rintro ⟨h,hp⟩
      have := h (n-y) (List.mem_cons_self ..)
      exact ⟨⟨Nat.zero_le _,by omega⟩,(ih (by omega)).mpr hp⟩

theorem anchored_decode {n x : ℕ} (hx : x < n) (xs : Word) :
    anchored (n-x) (decode n xs) = 1 + best 0 x xs := by
  obtain ⟨⟨z,hz,hc,hl⟩,hub⟩ := best_exact 0 x xs
  let lens := (((decode n xs).sublists.filter
    (fun t => decide (((n-x) :: t).Pairwise (· < ·)))).map List.length)
  have he : lens.max? = some (best 0 x xs) := by
    apply List.max?_eq_some_iff'.mpr
    constructor
    · apply List.mem_map.mpr
      refine ⟨decode n z, List.mem_filter.mpr ⟨?_, ?_⟩, by simp [decode,hl]⟩
      · exact List.mem_sublists.mpr (hz.map _)
      · exact decide_eq_true ((chain_iff hx z).mp hc)
    · intro b hb
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hb
      obtain ⟨hs,hp⟩ := List.mem_filter.mp ht
      obtain ⟨y,hy,rfl⟩ := List.sublist_map_iff.mp (List.mem_sublists.mp hs)
      rw [List.length_map]
      exact hub _ hy ((chain_iff hx y).mpr (of_decide_eq_true hp))
  change 1 + lens.max?.getD 0 = _
  rw [he]
  rfl

theorem raj_decode (n : ℕ) (w : Word) (hw : ∀ a ∈ w, a < n) :
    rajchgot (decode n w) = raj w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have hx := hw x (by simp)
    change rajchgot ((n-x) :: decode n xs) = _
    rw [rajchgot, anchored_decode hx, ih (fun a ha => hw a (by simp [ha])), raj]
    simp only [decode,List.length_map]
    omega

theorem inv_decode (n : ℕ) (w : Word) (hw : ∀ a ∈ w, a < n) :
    inversions (decode n w) = inv w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have hx := hw x (by simp)
    change inversions ((n-x) :: decode n xs) = _
    rw [inversions, ih (fun a ha => hw a (by simp [ha])), inv]
    unfold decode
    rw [List.filter_map,List.length_map]
    have he : (fun a : ℕ => decide (a < n-x)) ∘ (fun y => n-y) =
        (fun y : ℕ => decide (x < y)) := by
      funext y
      simp only [Function.comp_apply,decide_eq_decide]
      omega
    rw [he]

theorem major_decode (n : ℕ) (w : Word) (hw : ∀ a ∈ w, a < n) (p : ℕ) :
    majorFrom p (decode n w) = majFrom p w := by
  induction w generalizing p with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hx := hw x (by simp)
      have hy := hw y (by simp)
      change majorFrom p ((n-x) :: (n-y) :: decode n ys) = _
      rw [majorFrom, majFrom]
      simp only [show n-x > n-y ↔ x < y by omega]
      exact congrArg (_ + ·) (ih (fun a ha => hw a (by simp [ha])) (p+1))

/-- The two counts agree for every length and every pair of indices. -/
theorem count_eq_V (i j n : ℕ) : count i j n = V i j n := by
  unfold count countWithEmpty V
  split
  · rfl
  · let test (w : List ℕ) := decide
      ((rajchgot w : ℤ) - inversions w = i ∧ (rajchgot w : ℤ) - major w = j)
    rw [← ((decode_enumeration n).filter test).length_eq, List.filter_map, List.length_map]
    congr 2
    apply List.filter_congr
    intro w hw
    obtain ⟨hv,hl⟩ := mem_perms.mp hw
    have h : ∀ a ∈ w, a < n := by
      intro a ha
      rw [← hl]
      exact List.mem_range.mp (hv.mem_iff.mp ha)
    simp only [Function.comp_apply,test,major,raj_decode _ _ h,inv_decode _ _ h,
      major_decode _ _ h,I,J,maj]

end Raj.Ordinary
#print axioms Raj.Ordinary.count_eq_V
