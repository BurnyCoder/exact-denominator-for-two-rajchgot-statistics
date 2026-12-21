import Std

/-!
# Conjecture 5.11 of Dugan, Park and Selover

A note on enumerating permutations by their Rajchgot index
https://arxiv.org/abs/2612.29788, equation (25).

This file is self-contained with the Lean 4.19.0 standard library.
Run `lean -DwarningAsError=true Conjecture511.lean`.
The conclusion is `Raj.conjecture511`, at the end of the file.
The optional companions Permutations511.lean and PowerSeries511.lean
express the same theorem using Mathlib's `Polynomial ℤ` and `PowerSeries ℤ`.

A permutation is a list of the ranks 0 through n-1, where 0 is the
largest letter. The sequence V counts nonempty permutations with
raj - inv = i and raj - maj = j. Its constant coefficient is zero.

After i+j+1 letters we can separate all affordable insertions into
two disjoint ranges. To control repeated free moves we keep a profile
of longest subsequences, one row per starting position. The key
equalities are frozen, identical and DD. The continuation recurrence
then gives the two linear factors by induction on the remaining budgets.
-/

/-! ## 1. Unique enumeration by successive insertions -/

/-! A word lists the ranks of the letters from largest (0) to smallest.
The actual value at rank a in a permutation of size n is n-a.
The time order is the usual left-to-right order. -/
namespace Raj
abbrev Word := List Nat
def Valid (w : Word) := w.Perm (List.range w.length)
def bump (d x : Nat) := if d ≤ x then x+1 else x
def push (w : Word) (d : Nat) := w.map (bump d) ++ [d]
def last (w : Word) := w.getLast?.getD 0

@[simp] theorem push_len (w : Word) (d) : (push w d).length = w.length+1 := by simp [push]
@[simp] theorem last_push (w : Word) (d) : last (push w d) = d := by simp [last, push]
@[simp] theorem push_cons (x d) (w : Word) :
    push (x::w) d = bump d x :: push w d := rfl
theorem bump_inj (d x y : Nat) (h : bump d x = bump d y) : x = y := by
  unfold bump at h; split at h <;> split at h <;> omega
theorem bump_lt (x y d : Nat) : bump d x < bump d y ↔ x < y := by
  unfold bump; split <;> split <;> omega
theorem push_right {w v d e} (h : push w d = push v e) : d = e := by
  simpa using congrArg last h
theorem push_left {w v d e} (h : push w d = push v e) : w = v := by
  have he := push_right h
  subst e
  apply (List.map_inj_right (bump_inj d)).mp
  exact List.append_cancel_right h

theorem range_bump {d n : Nat} (h : d ≤ n) :
    (d :: (List.range n).map (bump d)).Perm (List.range (n+1)) := by
  induction n with
  | zero => have : d = 0 := by omega
            subst d; exact List.Perm.refl _
  | succ n ih =>
    rw [List.range_succ (n:=n+1)]
    by_cases v : d = n+1
    · subst d
      have hh : (List.range (n+1)).map (bump (n+1)) = List.range (n+1) := by
        conv => rhs; rw [← List.map_id (List.range (n+1))]
        apply List.map_inj_left.mpr
        intro a ha
        simp [bump, Nat.not_le.mpr (List.mem_range.mp ha)]
      rw [hh]
      exact List.perm_append_comm (l₁ := [n+1])
    · have h' : d ≤ n := by omega
      rw [List.range_succ (n:=n), List.map_append]
      simpa only [List.map_cons, List.map_nil, bump, if_pos h', List.cons_append,List.range_succ (n:=n)] using
        (ih h').append_right [n+1]

theorem valid_push {w : Word} (h : Valid w) {d} (hd : d ≤ w.length) :
    Valid (push w d) := by
  unfold Valid
  rw [push_len]
  exact List.perm_append_comm.trans
    ((List.Perm.cons d (List.Perm.map (bump d) h)).trans (range_bump hd))

theorem valid_last {w} (hw : Valid w) (hne : 0 < w.length) : last w < w.length := by
  have h : last w ∈ w := by
    have ne : w ≠ [] := by intro e; simp [e] at hne
    simp [last, List.getLast?_eq_getLast ne, List.getLast_mem ne]
  exact List.mem_range.mp (List.Perm.mem_iff hw |>.mp h)

theorem unsnoc {w : Word} (hw : 0 < w.length) : ∃ v a, w = v ++ [a] := by
  exact ⟨_, _, (List.getLast?_eq_some_iff.mp
    (List.getLast?_eq_getLast (show w ≠ [] from by intro e; simp [e] at hw))).choose_spec⟩

theorem valid_unpush {w : Word} (hw : Valid w) (hne : 0 < w.length) :
    ∃ v d, Valid v ∧ d ≤ v.length ∧ w = push v d := by
  obtain ⟨l,d,rfl⟩ := unsnoc hne
  unfold Valid at hw
  simp only [List.length_append, List.length_cons,List.length_nil] at hw
  have pp := (List.perm_append_comm (l₁:=[d]) (l₂:=l)).trans hw
  have hd : d ≤ l.length := Nat.le_of_lt_succ (List.mem_range.mp (pp.mem_iff.mp (by simp)))
  have hp := (List.perm_cons d).mp (pp.trans (range_bump hd).symm)
  let un := fun z : Nat => if z ≤ d then z else z-1
  have a : ∀ x, un (bump d x) = x := by
    intro x; unfold un bump; split <;> split <;> omega
  have b : ∀ x ∈ l, bump d (un x) = x := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hx)
    rw [a]
  refine ⟨l.map un,d,?_,by simpa,?_⟩
  · have hh := hp.map un
    have feq : un ∘ bump d = id := funext a
    simpa [Valid,List.map_map,feq] using hh
  · have hh : (l.map un).map (bump d) = l := by
      rw [List.map_map]; conv => rhs; rw [← List.map_id l]
      exact List.map_inj_left.mpr b
    rw [push, hh]

def children (w : Word) := (List.range (w.length+1)).map (push w)
def perms : Nat → List Word
 | 0 => [[]]
 | n+1 => (perms n).flatMap children

theorem mem_perms {w n} : w ∈ perms n ↔ Valid w ∧ w.length = n := by
  induction n generalizing w with
  | zero => simp [perms]; rintro rfl; exact List.Perm.refl _
  | succ n ih =>
    simp only [perms, List.mem_flatMap, children, List.mem_map, List.mem_range, ih]
    constructor
    · rintro ⟨v,⟨hv,hl⟩,d,hd,rfl⟩
      exact ⟨valid_push hv (by omega),by simp [hl]⟩
    · rintro ⟨hw,hl⟩
      obtain ⟨v,d,hv,hd,rfl⟩ := valid_unpush hw (by omega)
      rw [push_len] at hl
      exact ⟨v,⟨hv,by omega⟩,d,by omega,rfl⟩

theorem perms_nodup (n) : (perms n).Nodup := by
  induction n with
  | zero => simp [perms]
  | succ n ih =>
    rw [perms, List.Nodup, List.pairwise_flatMap]
    constructor
    · intro w _
      rw [children,List.pairwise_map]
      exact List.nodup_range.imp (by intro a b hab he; exact hab (push_right he))
    · apply List.Pairwise.imp _ ih
      intro v w h x hx y hy hxy
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      exact h (push_left hxy)
end Raj

/-! ## 2. Maximum lengths of increasing subsequences with a rank cutoff -/

namespace Raj
/-- Maximum length of a decreasing subsequence of ranks in [lo,hi). -/
def best (lo hi : Nat) : Word → Nat
 | [] => 0
 | x :: xs =>
    if lo ≤ x ∧ x < hi then max (best lo hi xs) (best lo x xs + 1)
    else best lo hi xs

def Chain (r h : Nat) : Word → Prop
 | [] => True
 | x :: xs => (r ≤ x ∧ x < h) ∧ Chain r x xs

theorem best_exact (r h : Nat) (w : Word) :
    (∃ z, z.Sublist w ∧ Chain r h z ∧ z.length = best r h w) ∧
    ∀ z, z.Sublist w → Chain r h z → z.length ≤ best r h w := by
  induction w generalizing h with
  | nil =>
    simp [best,Chain]
  | cons x xs ih =>
    obtain ⟨⟨a,ha,ca,la⟩,ba⟩ := ih h
    obtain ⟨⟨b,hb,cb,lb⟩,bb⟩ := ih x
    constructor
    · by_cases hx : r ≤ x ∧ x < h
      · by_cases hle : best r h xs ≤ best r x xs+1
        · exact ⟨x::b,hb.cons₂ x,⟨hx,cb⟩, by simp [best,hx,lb,Nat.max_eq_right hle]⟩
        · exact ⟨a,ha.cons x,ca,by simp [best,hx,la,Nat.max_eq_left (Nat.le_of_not_ge hle)]⟩
      · exact ⟨a,ha.cons x,ca, by simp [best,hx,la]⟩
    · intro z hz hc
      cases hz with
      | cons _ hz =>
        have hh := ba _ hz hc
        rw [best]; split <;> omega
      | cons₂ _ hz =>
        rw [Chain] at hc
        have hh := bb _ hz hc.2
        rw [best,if_pos hc.1,List.length_cons]; omega

theorem best_mono {r s} (h : r ≤ s) (x) (w : Word) :
    best s x w ≤ best r x w := by
  induction w generalizing x with
  | nil => simp [best]
  | cons y ys ih =>
    have a := ih x
    have b := ih y
    rw [best,best]
    split <;> split <;> omega

theorem best_push (w : Word) (x r d : Nat) (hr : r ≤ d) :
    best r (bump d x) (push w d) =
      if d ≤ x then max (best r x w) (best d x w + 1) else best r x w := by
  induction w generalizing x with
  | nil =>
    simp [push,best,bump,hr]
    split <;> simp_all <;> omega
  | cons y ys ih =>
    have h1 : r ≤ bump d y ∧ bump d y < bump d x ↔ r ≤ y ∧ y < x := by
      rw [bump_lt]; unfold bump; split <;> omega
    simp only [push_cons,best,h1,ih]
    by_cases hxy : r ≤ y ∧ y < x
    · rw [if_pos hxy, if_pos hxy]
      by_cases hy : d ≤ y
      · have hx : d ≤ x := by omega
        simp only [if_pos hx, if_pos hy, if_pos (And.intro hy hxy.2)]
        omega
      · simp only [if_neg hy, if_neg (show ¬(d ≤ y ∧ y < x) by omega)]
        split <;> omega
    · simp [hxy,show ¬(d ≤ y ∧ y < x) by omega]

theorem best_skip (w : Word) (x d r : Nat) (h : d < r) :
    best r (bump d x) (push w d) = best (r-1) x w := by
  induction w generalizing x with
  | nil => simp [best,push,show ¬ r ≤ d by omega]
  | cons y ys ih =>
    have h1 : r ≤ bump d y ↔ r-1 ≤ y := by unfold bump; split <;> omega
    simp only [push_cons,best,h1,bump_lt,ih]

/-- A row records the best anchored length when ranks below the
argument are excluded. It is zero when the anchor itself is excluded. -/
abbrev Row := Nat → Nat
def row (x : Nat) (xs : Word) : Row := fun r =>
  if r ≤ x then best r x xs + 1 else 0
def rows : Word → List Row
 | [] => []
 | x::xs => row x xs :: rows xs
def single (d : Nat) : Row := fun r => if r ≤ d then 1 else 0
def update (d : Nat) (a : Row) : Row := fun r =>
  if r ≤ d then if a d = 0 then a r else max (a r) (a d + 1)
  else a (r-1)

@[simp] theorem rows_length (w : Word) : (rows w).length = w.length := by
  induction w <;> simp_all [rows]
theorem row_push (w : Word) (x d : Nat) :
    row (bump d x) (push w d) = update d (row x w) := by
  funext r
  by_cases hr : r ≤ d
  · have hh : r ≤ bump d x ↔ r ≤ x := by unfold bump; split <;> omega
    simp only [row, update,if_pos hr,hh,best_push w x r d hr]
    by_cases hx : d ≤ x
    · simp [hx,Nat.le_trans hr hx]
    · simp [hx]
  · have hh : r ≤ bump d x ↔ r-1 ≤ x := by unfold bump; split <;> omega
    simp only [row,update,if_neg hr,hh,best_skip w x d r (by omega)]

theorem rows_push (w : Word) (d) :
    rows (push w d) = (rows w).map (update d) ++ [single d] := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp only [push_cons,rows,row_push,ih,List.map_cons,List.cons_append]

def Nice (a : Row) := 0 < a 0 ∧ ∀ {r s}, r ≤ s → a s ≤ a r
theorem rows_nice {w : Word} {a} (h : a ∈ rows w) : Nice a := by
  induction w with
  | nil => simp [rows] at h
  | cons x xs ih =>
    rw [rows,List.mem_cons] at h
    rcases h with rfl | h
    · refine ⟨by simp [row],?_⟩
      intro r s hrs
      have := best_mono hrs x xs
      unfold row
      split <;> split <;> omega
    · exact ih h

theorem last_dom {w : Word} {a} (h : a ∈ rows w) {r d : Nat} (hr : r ≤ last w)
    (hd : last w < d) (hp : a d ≠ 0) : a d + 1 ≤ a r := by
  induction w with
  | nil => simp [rows] at h
  | cons x xs ih =>
    rcases xs with _|⟨y,ys⟩
    · simp [last] at hd
      simp [rows] at h; subst a
      simp [row,show ¬ d ≤ x by omega] at hp
    · rw [rows,List.mem_cons] at h
      rcases h with rfl|h
      · have H : ∀ (z : Word) (t : Nat), r ≤ last z → last z < d → 0 < z.length →
            d ≤ t → best d t z + 1 ≤ best r t z := by
          intro z
          induction z with
          | nil => simp
          | cons b bs ih =>
            intro t hr hd hn ht
            rw [best,best]
            rcases bs with _|⟨c,cs⟩
            · simp [last] at hr hd
              simp [best,hr,show ¬d ≤ b by omega,show b < t by omega]
            · have u := ih t hr hd (by simp) ht
              by_cases hb : d ≤ b
              · have v := ih b hr hd (by simp) hb
                split <;> split <;> omega
              · split <;> split <;> omega
        have hx : d ≤ x := by unfold row at hp; split at hp <;> omega
        have hm := H (y::ys) x hr hd (by simp) hx
        have : r ≤ x := by omega
        simp [row,hx,this]; omega
      · exact ih h hr hd
end Raj

/-! ## 3. Statistics and their exact increments -/

namespace Raj

def below (d : Nat) : Word → Nat
 | [] => 0
 | x::xs => (if x < d then 1 else 0) + below d xs

theorem below_eq (d : Nat) (w : Word) :
    below d w = (w.filter (· < d)).length := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x < d <;> simp [below,List.filter,ih,h,Nat.add_comm]

theorem below_range (n d : Nat) : below d (List.range n) = min n d := by
  induction n with
  | zero => simp [below,List.range_zero]
  | succ n ih =>
    rw [List.range_succ,below_eq,List.filter_append,List.length_append,← below_eq,ih]
    by_cases h : n < d <;> simp [List.filter,h] <;> omega

theorem below_valid {w : Word} (h : Valid w) {d} (hd : d ≤ w.length) :
    below d w = d := by
  rw [below_eq, (List.Perm.filter _ h).length_eq, ← below_eq,below_range,Nat.min_eq_right hd]

/-- Number of omitted letters, summed over all starting positions. -/
def raj : Word → Nat
 | [] => 0
 | x::xs => (xs.length - best 0 x xs) + raj xs

/-- Smaller numerical rank means larger letter. -/
def inv : Word → Nat
 | [] => 0
 | x::xs => (xs.filter (x < ·)).length + inv xs

def majFrom (p : Nat) : Word → Nat
 | [] => 0
 | [_] => 0
 | x::y::xs => (if x < y then p else 0) + majFrom (p+1) (y::xs)

def maj (w : Word) := majFrom 1 w
def I (w : Word) : Int := (raj w : Int) - inv w
def J (w : Word) : Int := (raj w : Int) - maj w

theorem inv_push (w : Word) (d) : inv (push w d) = inv w + below d w := by
  induction w with
  | nil => simp [inv,push,below]
  | cons x xs ih =>
    have fl : ∀ l : Word,
        ((l.map (bump d)).filter (bump d x < ·)).length = (l.filter (x < ·)).length := by
      intro l
      induction l with
      | nil => rfl
      | cons a l u =>
        by_cases h : x < a <;> simp [List.filter,bump_lt,h,u]
    rw [push_cons,inv,inv,ih,below]
    unfold push
    rw [List.filter_append,List.length_append,fl]
    have hb : bump d x < d ↔ x < d := by unfold bump; split <;> omega
    by_cases h : x < d <;> simp [List.filter,hb,h] <;> omega

theorem majFrom_push (w : Word) (p d) : majFrom p (push w d) =
    majFrom p w + if last w < d ∧ 0 < w.length then p + w.length - 1 else 0 := by
  induction w generalizing p with
  | nil => simp [push,majFrom]
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hb : bump d x < d ↔ x < d := by unfold bump; split <;> omega
      simp [push,majFrom,last,hb]
    | cons y ys =>
      have h := ih (p+1)
      rw [push_cons] at h
      rw [push_cons,push_cons,majFrom,majFrom,h]
      have hL : last (x::y::ys) = last (y::ys) := rfl
      simp only [hL,bump_lt,List.length_cons,Nat.succ_pos, and_true]
      split <;> split <;> omega

theorem maj_push (w : Word) (d) :
    maj (push w d) = maj w + if last w < d then w.length else 0 := by
  unfold maj
  rw [majFrom_push]
  split <;> split <;> omega

def total (g : Row → Nat) : List Row → Nat
 | [] => 0
 | a::as => g a + total g as

theorem total_congr {f g : Row → Nat} {ps : List Row} (h : ∀ a ∈ ps, f a = g a) :
    total f ps = total g ps := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    rw [total,total,h a (by simp),ih (fun b hb => h b (by simp [hb]))]

theorem total_mono {f g : Row → Nat} {ps : List Row} (h : ∀ a ∈ ps, f a ≤ g a) :
    total f ps ≤ total g ps := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons a ps ih =>
    exact Nat.add_le_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

theorem total_add (f g : Row → Nat) (ps : List Row) :
    total (fun a => f a + g a) ps = total f ps + total g ps := by
  induction ps <;> simp_all [total] <;> omega

@[simp] theorem total_one (ps : List Row) : total (fun _ => 1) ps = ps.length := by
  induction ps <;> simp_all [total,Nat.add_comm]
@[simp] theorem total_zero (ps : List Row) : total (fun _ => 0) ps = 0 := by
  induction ps <;> simp_all [total]

theorem total_push (w : Word) (d) (f : Row → Nat) :
    total f (rows (push w d)) = total (fun a => f (update d a)) (rows w) + f (single d) := by
  rw [rows_push]
  generalize rows w = ps
  induction ps <;> simp_all [total,Nat.add_assoc]

/-- A position fails to extend when removing the d largest letters
strictly decreases its best length, including the case of a removed start. -/
def lost (d : Nat) (a : Row) : Nat := if a d < a 0 then 1 else 0
def miss (w : Word) (d : Nat) : Nat := total (lost d) (rows w)

theorem best_le (x : Nat) (w : Word) : best 0 x w ≤ w.length := by
  induction w generalizing x with
  | nil => simp [best]
  | cons y ys ih =>
    have a := ih x
    have b := ih y
    rw [best,List.length_cons]; split <;> omega

theorem raj_push (w : Word) (d : Nat) : raj (push w d) = raj w + miss w d := by
  unfold miss
  induction w with
  | nil => simp [push,raj,best,rows,total]
  | cons x xs ih =>
    rw [push_cons,raj,raj,ih,rows,total,push_len,best_push xs x 0 d (by omega)]
    have hl := best_le x xs
    have hm := best_mono (Nat.zero_le d) x xs
    by_cases hd : d ≤ x
    · simp [lost,row,hd]; split <;> omega
    · simp [lost,row,hd]; omega

theorem miss_mono (w : Word) {r s : Nat} (h : r ≤ s) : miss w r ≤ miss w s := by
  apply total_mono
  intro a ha
  have hh := (rows_nice ha).2 h
  unfold lost; split <;> split <;> omega

@[simp] theorem miss_zero (w : Word) : miss w 0 = 0 := by
  have : lost 0 = (fun _ => 0) := by funext a; simp [lost]
  simp [miss,this]

def absent (r : Nat) (a : Row) : Nat := if a r = 0 then 1 else 0
def present (r : Nat) (a : Row) : Nat := if a r = 0 then 0 else 1

theorem abs_count (w : Word) (d) : total (absent d) (rows w) = below d w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [rows,total,below,ih]
    by_cases h : d ≤ x <;> simp [absent,row,h, Nat.lt_of_not_ge, Nat.not_lt_of_ge]

theorem pres_count (w : Word) (d) :
    total (present d) (rows w) + below d w = w.length := by
  rw [← abs_count, ← total_add, ← rows_length w]
  suffices total (fun a => present d a + absent d a) (rows w) = total (fun _ => 1) (rows w) by
    simpa using this
  apply total_congr
  intro a _
  unfold present absent; split <;> rfl

theorem miss_lb {w : Word} (h : Valid w) {d} (hd : d ≤ w.length) :
    d ≤ miss w d := by
  have h1 : total (absent d) (rows w) ≤ miss w d := by
    apply total_mono
    intro a ha
    have := (rows_nice ha).1
    unfold absent lost; split <;> split <;> omega
  rwa [abs_count,below_valid h hd] at h1

theorem miss_lower (w : Word) {d} (hd : last w < d) : miss w d = w.length := by
  have h : miss w d = total (fun _ => 1) (rows w) := by
    apply total_congr
    intro a ha
    have h1 := (rows_nice ha).1
    have h2 := last_dom ha (Nat.zero_le _) hd
    unfold lost; split <;> simp_all <;> omega
  rw [h,total_one,rows_length]


theorem I_push {w : Word} (h : Valid w) {d} (hd : d ≤ w.length) :
    I (push w d) = I w + ((miss w d - d : Nat) : Int) := by
  unfold I
  rw [inv_push,below_valid h hd,raj_push]
  have := miss_lb h hd
  omega

theorem J_push (w : Word) (d) :
    J (push w d) = J w + ((if last w < d then 0 else miss w d : Nat) : Int) := by
  unfold J
  rw [raj_push,maj_push]
  by_cases h : last w < d
  · rw [if_pos h,if_pos h,miss_lower w h]; omega
  · rw [if_neg h,if_neg h]; omega
end Raj

/-! ## 4. Comparing future insertions after an ascent -/

namespace Raj

/-! Compare the profiles up to a cutoff u, ignoring rows which remain
constant on [0,u]. A new increasing run head at rank d resets the
cutoff to d. A descent preserves the comparison. -/

def Same (u : Nat) (a b : Row) := ∀ r ≤ u, a r = b r
def Flat (u : Nat) (a : Row) := ∀ r ≤ u, a r = a 0
def Match (u : Nat) (w v : Word) : Prop :=
  ∀ g : Row → Nat, (∀ a b, Same u a b → g a = g b) →
    (∀ a, Flat u a → g a = 0) → total g (rows w) = total g (rows v)

theorem match_miss {w v : Word} {u} (h : Match u w v) {d} (hd : d ≤ u) :
    miss w d = miss v d := by
  apply h
  · intro a b he
    unfold lost
    rw [he d hd, he 0 (Nat.zero_le _)]
  · intro a hf
    simp [lost,hf d hd]

theorem match_zero (w v : Word) : Match 0 w v := by
  intro g _ hz
  have hh : g = fun _ => 0 := by
    funext a
    apply hz; intro r hr
    rw [show r = 0 by omega]
  simp [hh]

theorem match_upper {w v : Word} {u} (h : Match u w v) {d} (hd : d ≤ u) :
    Match d (push w d) (push v d) := by
  intro g hg hz
  rw [total_push,total_push]
  apply congrArg (· + g (single d))
  apply h
  · intro a b he
    apply hg
    intro r hr
    simp only [update,if_pos hr,he d hd,he r (Nat.le_trans hr hd)]
  · intro a hf
    apply hz
    intro r hr
    simp only [update,if_pos hr,if_pos (Nat.zero_le _),hf r (Nat.le_trans hr hd)]

theorem match_lower (w : Word) {u d} (hu : u ≤ last w) (hd : last w < d) :
    Match u w (push w d) := by
  intro g hg hz
  have hf : Flat u (single d) := by
    intro r hr
    simp [single,show r ≤ d by omega]
  rw [total_push,hz _ hf,Nat.add_zero]
  apply total_congr
  intro a ha
  apply hg
  intro r hr
  have h := last_dom ha (Nat.le_trans hr hu) hd
  rw [update,if_pos (show r ≤ d by omega)]
  split <;> omega

theorem match_lowers {w v : Word} {u} (h : Match u w v)
    {d e} (hu : u ≤ last w) (hv : u ≤ last v)
    (hd : last w < d) (he : last v < e) :
    Match u (push w d) (push v e) := by
  intro g hg hz
  exact ((match_lower w hu hd g hg hz).symm.trans (h g hg hz)).trans
    (match_lower v hv he g hg hz)

/-- After the new top, all starts which just extended are forced
to use it. Excluding that top makes each such start fail. -/
theorem blocked_after (w : Word) (d : Nat) :
    w.length + 1 ≤ miss (push w d) (d+1) + miss w d := by
  have h : total (fun _ => 1) (rows w) ≤
      total (fun a => lost (d+1) (update d a) + lost d a) (rows w) := by
    apply total_mono
    intro a ha
    have := (rows_nice ha).1
    have := (rows_nice ha).2 (Nat.zero_le d)
    simp only [lost,update,Nat.not_succ_le_self,if_false,Nat.add_sub_cancel,
      Nat.zero_le,if_true]
    split <;> split <;> (try split) <;> omega
  rw [total_one,rows_length,total_add] at h
  unfold miss
  rw [total_push]
  have hs : lost (d+1) (single d) = 1 := by simp [lost,single]
  rw [hs]; omega

/-- Only starts below a new letter can stop being blocked. -/
theorem blocked_lower {w : Word} (hv : Valid w) {d r} (hd : d ≤ w.length) (hr : r ≤ d) :
    miss w r ≤ miss (push w d) r + (w.length-d) := by
  have h : total (lost r) (rows w) ≤
      total (fun a => lost r (update d a) + present d a) (rows w) := by
    apply total_mono
    intro a _
    by_cases hz : a d = 0
    · simp [present,lost,update,hz,hr]
    · simp [present,lost,hz]
      split <;> split <;> omega
  have h' := pres_count w d
  rw [below_valid hv hd] at h'
  rw [total_add] at h
  unfold miss
  rw [total_push]; omega

structure Big (w : Word) (i j : Nat) : Prop where
  valid : Valid w
  size : i+j < w.length

theorem Big.last_lt {w i j} (b : Big w i j) : last w < w.length :=
  valid_last b.valid (by have := b.size; omega)
theorem Big.more {w i j d i' j'} (b : Big w i j)
    (hd : d ≤ w.length) (hi : i' ≤ i) (hj : j' ≤ j) :
    Big (push w d) i' j' := by
  exact ⟨valid_push b.valid hd, by have := b.size; rw [push_len]; omega⟩

/-- No affordable upper insertion can have more than u larger predecessors. -/
structure Ready (w : Word) (i j u : Nat) : Prop extends Big w i j where
  level : u ≤ last w
  bound : j ≤ u ∨ i+j < miss w (u+1)

theorem Ready.stop {w i j u} (b : Ready w i j u) {d} (hd : d ≤ last w)
    (h : miss w d ≤ j) : d ≤ u := by
  have hl := miss_lb b.valid (Nat.le_trans hd (Nat.le_of_lt b.last_lt))
  by_cases hu : u < d
  · have := miss_mono w (r:=u+1) (s:=d) hu
    rcases b.bound with hb|hb <;> omega
  · omega

theorem Big.upper {w i j} (b : Big w i j) {d} (hd : d ≤ last w)
    (hj : miss w d ≤ j) :
    Ready (push w d) (i-(miss w d-d)) (j-miss w d) d := by
  have hd' := Nat.le_trans hd (Nat.le_of_lt b.last_lt)
  refine ⟨b.more hd' (by omega) (by omega),by simp,Or.inr ?_⟩
  have := blocked_after w d
  have := b.size
  omega

theorem Ready.lower {w i j u} (b : Ready w i j u) {d}
    (hd : d ≤ w.length) (hl : last w < d) (hi : w.length-d ≤ i) :
    Ready (push w d) (i-(w.length-d)) j u := by
  have hu := b.level
  refine ⟨b.toBig.more hd (by omega) (by omega), by rw [last_push]; omega,?_⟩
  rcases b.bound with h|h
  · exact Or.inl h
  · have := blocked_lower (r:=u+1) b.valid hd (by omega)
    right
    omega
end Raj

/-! ## 5. Counting continuations at prescribed values of the statistics -/

namespace Raj
abbrev Seq := Nat → Int

def sumN (f : Nat → Int) : Nat → Int
 | 0 => 0
 | k+1 => sumN f k + f k

theorem sumN_congr {f g : Nat → Int} {n} (h : ∀ i < n, f i = g i) :
    sumN f n = sumN g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN,sumN,h n (by omega),ih (fun i hi => h i (by omega))]
theorem sumN_zero {f : Nat → Int} {n} (h : ∀ i < n, f i = 0) : sumN f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN,h n (by omega),ih (fun i hi => h i (by omega)),Int.add_zero]
theorem sumN_head (f : Nat → Int) (n) :
    sumN f (n+1) = f 0 + sumN (fun d => f (d+1)) n := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    conv => lhs; rw [sumN,ih]
    conv => rhs; arg 2; rw [sumN]
    rw [Int.add_assoc]
theorem sumN_cut (f : Nat → Int) {k m} (hm : k ≤ m)
    (hz : ∀ d, k ≤ d → d < m → f d = 0) : sumN f m = sumN f k := by
  induction m with
  | zero => rw [show k = 0 by omega]
  | succ m ih =>
    by_cases h : k = m+1
    · rw [h]
    · rw [sumN,hz m (by omega) (by omega),Int.add_zero]
      exact ih (by omega) (fun d h1 h2 => hz d h1 (by omega))
theorem sumN_ends (f : Nat → Int) {k m l} (hm : k+l ≤ m+1) (hl : l ≤ m)
    (hz : ∀ d, k ≤ d → d < m+1-l → f d = 0) :
    sumN f (m+1) = sumN f k + sumN (fun r => f (m-r)) l := by
  have H : ∀ t ≤ l, sumN f (m+1-l+t) =
      sumN f (m+1-l) + sumN (fun r => f (m-l+t-r)) t := by
    intro t ht
    induction t with
    | zero => simp [sumN]
    | succ t ih =>
      conv => lhs; rw [←Nat.add_assoc,sumN,ih (by omega)]
      conv => rhs; arg 2; rw [sumN_head]
      have he : (fun r => f (m-l+(t+1)-(r+1))) = (fun r => f (m-l+t-r)) := by
        funext r; congr 1; omega
      rw [he]
      have he2 : m-l+(t+1)-0 = m+1-l+t := by omega
      rw [he2]; omega
  have h := H l (by omega)
  rw [show m+1-l+l=m+1 by omega, sumN_cut f (k:=k) (m:=m+1-l) (by omega) hz] at h
  rw [show m-l+l=m by omega] at h
  exact h

def sumW {α : Type} (f : α → Int) : List α → Int
 | [] => 0
 | a::as => f a + sumW f as

theorem sumW_append {α : Type} (f : α → Int) (a b : List α) :
    sumW f (a++b) = sumW f a + sumW f b := by
  induction a <;> simp_all [sumW, Int.add_assoc]
theorem sumW_map {α β : Type} (f : α → Int) (g : β → α) (a : List β) :
    sumW f (a.map g) = sumW (fun x => f (g x)) a := by
  induction a <;> simp_all [sumW]
theorem sumW_flatMap {α β : Type} (f : α → Int) (g : β → List α) (a : List β) :
    sumW f (a.flatMap g) = sumW (fun x => sumW f (g x)) a := by
  induction a <;> simp_all [sumW,sumW_append]
theorem sumW_range (f : Nat → Int) (m) : sumW f (List.range m) = sumN f m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ,sumW_append,ih]; simp [sumW,sumN]

/-- At index n, count the ways to append n letters with final
statistics i and j. The targets here are absolute. -/
def ext (w : Word) (i j : Int) : Seq
 | 0 => if I w = i ∧ J w = j then 1 else 0
 | n+1 => sumN (fun d => ext (push w d) i j n) (w.length+1)

/-- The literal count of nonempty permutations. -/
def V (i j : Nat) (n : Nat) : Int :=
  if n = 0 then 0 else
    ((perms n).filter (fun w => decide (I w = (i:Int) ∧ J w = (j:Int)))).length

theorem count_eq (ws : List Word) (i j : Int) :
    (((ws.filter (fun w => decide (I w = i ∧ J w = j))).length : Nat) : Int) =
      sumW (fun w => ext w i j 0) ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [sumW,← ih]; by_cases h : I w = i ∧ J w = j <;> simp [List.filter,ext,h,Int.add_comm]

theorem V_at (i j N n : Nat) (h : 0 < N) :
    V i j (n+N) = sumW (fun w => ext w i j n) (perms N) := by
  induction n generalizing N with
  | zero => rw [Nat.zero_add,V,if_neg (Nat.ne_of_gt h),count_eq]
  | succ n ih =>
    rw [show n.succ+N=n+(N+1) by omega,ih _ (by omega),perms,sumW_flatMap]
    simp only [children,sumW_map,sumW_range,ext]

theorem no_ext {w : Word} (hw : Valid w) {i j : Int}
    (h : i < I w ∨ j < J w) (n) : ext w i j n = 0 := by
  induction n generalizing w with
  | zero => rw [ext,if_neg]; omega
  | succ n ih =>
    rw [ext]
    apply sumN_zero
    intro d hd
    have hu : d ≤ w.length := by omega
    apply ih (valid_push hw hu)
    rw [I_push hw hu,J_push]
    omega

theorem nonneg {w : Word} (hw : Valid w) : 0 ≤ I w ∧ 0 ≤ J w := by
  suffices ∀ n : Nat, ∀ z ∈ perms n, 0 ≤ I z ∧ 0 ≤ J z from
    this w.length w (mem_perms.mpr ⟨hw,rfl⟩)
  intro n
  induction n with
  | zero =>
    simp [perms,I,J,raj,inv,maj,majFrom]
  | succ n ih =>
    intro z hz
    rw [perms,List.mem_flatMap] at hz
    obtain ⟨v,hv,hz⟩ := hz
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hz
    have hd' : d ≤ v.length := Nat.le_of_lt_succ (List.mem_range.mp hd)
    have h := ih v hv
    rw [I_push (mem_perms.mp hv).1 hd',J_push]; omega

/-- Count completions using exactly i and j more units of the statistics. -/
def C (w : Word) (i j : Nat) : Seq := ext w (I w + i) (J w + j)
def low (w : Word) (i j r : Nat) : Seq :=
  if last w < w.length-r then C (push w (w.length-r)) (i-r) j else fun _ => 0
def high (w : Word) (i j d : Nat) : Seq :=
  if d ≤ last w ∧ miss w d ≤ j ∧ miss w d - d ≤ i then
    C (push w d) (i-(miss w d-d)) (j-miss w d)
  else fun _ => 0

def branch (w : Word) (i j d n : Nat) : Int :=
  ext (push w d) (I w+i) (J w+j) n

theorem branch_upper {w i j} (b : Big w i j) {d} (hd : d ≤ j) (n) :
    branch w i j d n = high w i j d n := by
  have := b.size
  have hd' : d ≤ w.length := by omega
  have hi := I_push b.valid hd'
  have hj := J_push w d
  unfold branch high
  split
  · next h =>
      rw [if_neg (show ¬ last w < d by omega)] at hj
      unfold C; congr 1 <;> omega
  · apply no_ext (valid_push b.valid hd')
    by_cases hh : last w < d
    · rw [miss_lower w hh] at hi; omega
    · rw [if_neg hh] at hj; omega

theorem branch_lower {w i j} (b : Big w i j) {r} (hr : r ≤ i) (n) :
    branch w i j (w.length-r) n = low w i j r n := by
  have := b.size
  have hd : w.length-r ≤ w.length := by omega
  have hi := I_push b.valid hd
  have hj := J_push w (w.length-r)
  unfold branch low
  split
  · next h =>
      rw [if_pos h] at hj
      rw [miss_lower w h] at hi
      unfold C; congr 1 <;> omega
  · next h =>
      rw [if_neg h] at hj
      have := miss_lb b.valid hd
      apply no_ext (valid_push b.valid hd); omega

theorem split_C {w i j} (b : Big w i j) (n) :
    C w i j (n+1) = sumN (fun d => high w i j d n) (j+1) +
                     sumN (fun r => low w i j r n) (i+1) := by
  have hh := b.size
  have h : ∀ d, j+1 ≤ d → d < w.length+1-(i+1) → branch w i j d n = 0 := by
    intro d h1 h2
    have hd : d ≤ w.length := by omega
    apply no_ext (valid_push b.valid hd)
    rw [I_push b.valid hd,J_push]
    have := miss_lb b.valid hd
    by_cases hc : last w < d
    · rw [miss_lower w hc]; omega
    · rw [if_neg hc]; omega
  unfold C
  rw [ext]
  change sumN (fun d => branch w i j d n) (w.length+1) = _
  rw [sumN_ends _ (by omega) (by omega) h]
  congr 1
  · apply sumN_congr; intro d hd; apply branch_upper b (by omega)
  · apply sumN_congr; intro r hr; apply branch_lower b (by omega)

end Raj

/-! ## 6. The free maximum and minimum insertions -/

namespace Raj

/-- Append a new minimum. -/
def D (w : Word) := push w w.length
/-- Append a new maximum. -/
def U (w : Word) := push w 0
@[simp] theorem D_last (w : Word) : last (D w) = w.length := last_push _ _
@[simp] theorem U_last (w : Word) : last (U w) = 0 := last_push _ _
@[simp] theorem D_len (w : Word) : (D w).length = w.length+1 := push_len _ _
@[simp] theorem U_len (w : Word) : (U w).length = w.length+1 := push_len _ _
theorem Big.down {w i j} (b : Big w i j) : Big (D w) i j :=
  b.more (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
theorem Big.up {w i j} (b : Big w i j) : Big (U w) i j :=
  b.more (Nat.zero_le _) (Nat.le_refl _) (Nat.le_refl _)
theorem Big.reset {w i j} (b : Big w i j) : Ready (U w) i j 0 := by
  simpa [U] using b.upper (Nat.zero_le (last w)) (by simp)

theorem low_D {w i j} (b : Big w i j) : low w i j 0 = C (D w) i j := by
  simp [low,b.last_lt,D]
theorem high_U (w i j) : high w i j 0 = C (U w) i j := by
  simp [high,U]

@[simp] theorem C_zero (w i j) : C w i j 0 = if i=0 ∧ j=0 then 1 else 0 := by
  simp [C,ext]; split <;> split <;> omega

/-- At cutoff zero every nonzero upper step is unaffordable, permanently. -/
theorem frozen {w i j} (b : Ready w i j 0) (hj : 0 < j) (n) :
    C w i j n = 0 := by
  induction n generalizing w i with
  | zero => simp [Nat.ne_of_gt hj]
  | succ n ih =>
    rw [split_C b.toBig]
    have h1 : sumN (fun d => high w i j d n) (j+1) = 0 := by
      apply sumN_zero
      intro d hd
      by_cases he : d = 0
      · subst d; rw [high_U]; exact ih b.toBig.reset
      · unfold high
        split
        · next h => have := b.stop h.1 h.2.1; omega
        · rfl
    rw [h1,Int.zero_add]
    apply sumN_zero
    intro r hr
    unfold low
    split
    · next h =>
      apply ih
      have hh := b.size
      have h' := b.lower (Nat.sub_le _ r) h (by omega)
      rwa [show w.length-(w.length-r)=r by omega] at h'
    · rfl

/-- The prefixes allow exactly the same descent costs up to i. -/
def SameLow (i : Nat) (w v : Word) :=
  ∀ r ≤ i, (last w < w.length-r ↔ last v < v.length-r)

theorem same_high {w v : Word} {u i j}
    (b : Ready w i j u) (c : Ready v i j u) (hp : Match u w v) (d n : Nat)
    (ih : ∀ {w v u i j}, Ready w i j u → Ready v i j u → Match u w v →
      SameLow i w v → C w i j n = C v i j n) :
    high w i j d n = high v i j d n := by
  have bw := b.size
  have bv := c.size
  by_cases hu : d ≤ u
  · have he := match_miss hp hu
    have hw := Nat.le_trans hu b.level
    have hv := Nat.le_trans hu c.level
    have hd := miss_lb c.valid (Nat.le_trans hv (Nat.le_of_lt c.last_lt))
    unfold high
    simp only [hw,hv,he,true_and]
    split
    · next h =>
      have h1 := b.toBig.upper hw (show miss w d ≤ j by omega)
      rw [he] at h1
      apply ih h1 (c.toBig.upper hv h.1) (match_upper hp hu)
      intro r hr
      rw [last_push,last_push,push_len,push_len]
      omega
    · rfl
  · have h1 : ¬ (d ≤ last w ∧ miss w d ≤ j ∧ miss w d - d ≤ i) :=
      fun h => hu (b.stop h.1 h.2.1)
    have h2 : ¬ (d ≤ last v ∧ miss v d ≤ j ∧ miss v d - d ≤ i) :=
      fun h => hu (c.stop h.1 h.2.1)
    simp only [high,if_neg h1,if_neg h2]

/-- Combining the descent test with matching nonconstant rows
at all affordable upper ranks gives equality of continuation counts. -/
theorem identical {w v : Word} {u i j}
    (b : Ready w i j u) (c : Ready v i j u) (hp : Match u w v)
    (hl : SameLow i w v) (n) : C w i j n = C v i j n := by
  induction n generalizing w v u i j with
  | zero => simp
  | succ n ih =>
    have bw := b.size
    have bv := c.size
    rw [split_C b.toBig,split_C c.toBig]
    congr 1
    · apply sumN_congr
      intro d hd
      exact same_high b c hp d n (fun b' c' hp' hl' => ih b' c' hp' hl')
    · apply sumN_congr
      intro r hr
      have he := hl r (by omega)
      unfold low
      by_cases hw : last w < w.length - r
      · have hv := he.mp hw
        rw [if_pos hw,if_pos hv]
        have h1 := b.lower (Nat.sub_le _ r) hw (by omega)
        have h2 := c.lower (Nat.sub_le _ r) hv (by omega)
        rw [show w.length-(w.length-r)=r by omega] at h1
        rw [show v.length-(v.length-r)=r by omega] at h2
        apply ih h1 h2 (match_lowers hp b.level c.level hw hv)
        intro t ht
        rw [last_push,last_push,push_len,push_len]
        omega
      · rw [if_neg hw,if_neg (mt he.mpr hw)]

/-- Once a cutoff is available, a new minimum has no effect on the
other upper choices. A positive-cost lower move can still be lost. -/
theorem high_D {w i j u} (b : Ready w i j u) (d n : Nat) :
    high w i j d n = high (D w) i j d n := by
  have c : Ready (D w) i j u := by
    simpa [D] using b.lower (Nat.le_refl _) b.toBig.last_lt (by omega)
  exact same_high b c (match_lower w b.level b.toBig.last_lt) d n
    (fun b' c' hp hl => identical b' c' hp hl n)

theorem DD {w i j} (b : Big w i j) :
    C (D (D w)) i j = C (D w) i j := by
  symm
  have hw := b.size
  have h1 : Ready (D w) i j j := ⟨b.down, by rw [D_last]; omega,Or.inl (Nat.le_refl _)⟩
  have h2 : Ready (D (D w)) i j j :=
    ⟨b.down.down,by rw [D_last,D_len]; omega,Or.inl (Nat.le_refl _)⟩
  funext n
  apply identical h1 h2 (match_lower _ h1.level b.down.last_lt)
  intro r _
  simp only [D_len,D_last]; omega

theorem ready0 {w i} (b : Big w i 0) : Ready w i 0 0 :=
  ⟨b,Nat.zero_le _,Or.inl (Nat.le_refl _)⟩

theorem constD {w v i} (b : Big w i 0) (c : Big v i 0) :
    C (D w) i 0 = C (D v) i 0 := by
  funext n
  apply identical (ready0 b.down) (ready0 c.down) (match_zero _ _)
  intro r _
  simp only [D_len,D_last]; omega
theorem constU {w v i} (b : Big w i 0) (c : Big v i 0) :
    C (U w) i 0 = C (U v) i 0 := by
  funext n
  apply identical b.reset c.reset (match_zero _ _)
  intro r hr
  have := b.size
  have := c.size
  simp only [U_len,U_last]; omega

end Raj

/-! ## 7. Forward differences of integer sequences -/

namespace Raj

/-! A forward difference is multiplication by kX-1, with the
constant term discarded. We keep track of the discarded prefix
explicitly when we return to power series. -/
def dif (k : Int) (f : Seq) : Seq := fun n => k * f n - f (n+1)
def rep (k : Int) : Nat → Seq → Seq
  | 0, f => f
  | a+1, f => dif k (rep k a f)

theorem rep_dif (k l : Int) (a : Nat) (f : Seq) :
    rep k a (dif l f) = dif l (rep k a f) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [rep, ih, rep]
    funext n
    simp only [dif, Int.mul_sub, ← Int.mul_assoc, Int.mul_comm l k]
    omega

theorem rep_shift (k : Int) (a : Nat) (f : Seq) (t : Nat) :
    rep k a (fun n => f (n+t)) = fun n => rep k a f (n+t) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext n
    simp only [rep, ih, dif, show n+1+t = n+t+1 by omega]

theorem rep_add (k : Int) (a : Nat) (f g : Seq) :
    rep k a (fun n => f n + g n) = fun n => rep k a f n + rep k a g n := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext n
    simp only [rep, ih, dif, Int.mul_add]
    omega

theorem rep_neg (k : Int) (a : Nat) (f : Seq) :
    rep k a (fun n => -f n) = fun n => -rep k a f n := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext n
    simp only [rep, ih, dif, Int.mul_neg]
    omega

theorem rep_zero (k : Int) (a : Nat) :
    rep k a (fun _ => 0) = fun _ => 0 := by
  induction a with
  | zero => rfl
  | succ a ih => funext n; simp [rep, ih, dif]

/-- All the specified differences vanish starting at index N. -/
def Good (a b N : Nat) (f : Seq) : Prop :=
  ∀ n ≥ N, rep 2 a (rep 1 b f) n = 0

namespace Good
variable {a b N : Nat} {f g : Seq}

theorem zero : Good a b N (fun _ => 0) := by
  intro n _
  rw [rep_zero, rep_zero]

theorem add (h : Good a b N f) (h' : Good a b N g) :
    Good a b N (fun n => f n + g n) := by
  intro n hn
  simp only [rep_add,h n hn,h' n hn,Int.add_zero]

theorem neg (h : Good a b N f) : Good a b N (fun n => -f n) := by
  intro n hn
  simp only [rep_neg,h n hn,Int.neg_zero]

theorem shift (h : Good a b N f) (t : Nat) : Good a b (N-t) (fun n => f (n+t)) := by
  intro n hn
  simp only [rep_shift,h (n+t) (by omega)]

theorem ofShift {t : Nat} (h : Good a b N (fun n => f (n+t))) : Good a b (N+t) f := by
  unfold Good at h
  rw [rep_shift,rep_shift] at h
  intro n hn
  simpa only [Nat.sub_add_cancel (show t ≤ n by omega)] using h (n-t) (by omega)

theorem later (h : Good a b N f) {M : Nat} (hm : N ≤ M) : Good a b M f :=
  fun n hn => h n (Nat.le_trans hm hn)

theorem of_difTwo (h : Good a b N (dif 2 f)) : Good (a+1) b N f := by
  unfold Good at *
  rw [rep_dif,rep_dif] at h
  exact h

theorem of_difOne (h : Good a b N (dif 1 f)) : Good a (b+1) N f := by
  unfold Good at *
  rw [rep_dif] at h
  exact h

theorem diff (h : Good a b N f) (k : Int) : Good a b N (dif k f) := by
  intro n hn
  rw [rep_dif, rep_dif]
  simp [dif, h n hn, h (n+1) (by omega)]

theorem weaken (h : Good a b N f) {c d : Nat} (ha : a ≤ c) (hb : b ≤ d) :
    Good c d N f := by
  have hc : Good c b N f := by
    induction ha with
    | refl => exact h
    | step _ ih => exact (ih.diff 2).of_difTwo
  induction hb with
  | refl => exact hc
  | step _ ih => exact (ih.diff 1).of_difOne

theorem sumNat {p : Nat → Seq} {m : Nat} (h : ∀ t < m, Good a b N (p t)) :
    Good a b N (fun n => sumN (fun t => p t n) m) := by
  induction m with
  | zero => exact zero
  | succ m ih => exact (ih fun t ht => h t (by omega)).add (h m (by omega))

theorem sumWords {p : Word → Seq} {ws : List Word} (h : ∀ w ∈ ws, Good a b N (p w)) :
    Good a b N (fun n => sumW (fun w => p w n) ws) := by
  induction ws with
  | nil => exact zero
  | cons w ws ih =>
    exact (h w (by simp)).add (ih fun v hv => h v (by simp [hv]))

end Good
end Raj

/-! ## 8. Induction on the remaining budgets -/

namespace Raj

/-- The non-extreme choices at either end of the range of ranks. -/
def lowPay (w : Word) (i j : Nat) : Seq :=
  fun n => sumN (fun r => low w i j (r+1) n) i
def highPay (w : Word) (i j : Nat) : Seq :=
  fun n => sumN (fun d => high w i j (d+1) n) j

theorem step_C {w i j} (b : Big w i j) (n) :
    C w i j (n+1) = C (U w) i j n + highPay w i j n +
      (C (D w) i j n + lowPay w i j n) := by
  rw [split_C b, sumN_head, sumN_head _ i, high_U, low_D b]
  rfl

theorem lowPay_D (w i j n) : lowPay (D w) i j n = 0 := by
  apply sumN_zero
  intro r _
  unfold low
  rw [D_last,D_len,if_neg (by omega)]

theorem step_zero {w i} (b : Big w i 0) (n) :
    C w i 0 (n+1) = C (U w) i 0 n + C (D w) i 0 n + lowPay w i 0 n := by
  rw [step_C b, show highPay w i 0 n = 0 by rfl]
  omega

theorem step_pos {w i j} (b : Big w i j) (hj : 0 < j) (n) :
    C w i j (n+1) = highPay w i j n + C (D w) i j n + lowPay w i j n := by
  rw [step_C b, frozen b.reset hj n]
  omega

/-- Induction hypothesis for a strictly smaller sum of the two remaining budgets. -/
def Smaller (s : Nat) : Prop :=
  ∀ (i j : Nat) (w : Word) (u : Nat), i+j < s →
    Ready w i j u → Good (i+1) j i (C w i j)

theorem low_good {w i j} (b : Big w i j) (ih : Smaller (i+j)) :
    Good i j (i-1) (lowPay w i j) := by
  apply Good.sumNat (p := fun r => low w i j (r+1))
  intro r hr
  unfold low
  split
  · have c := b.more (Nat.sub_le _ (r+1)) (Nat.sub_le _ (r+1)) (Nat.le_refl j)
    have h : Ready (push w (w.length-(r+1))) (i-(r+1)) j j := by
      exact ⟨c, by rw [last_push]; have := b.size; omega, Or.inl (Nat.le_refl _)⟩
    exact ((ih _ _ _ _ (by omega) h).later (by omega)).weaken (by omega) (by omega)
  · exact Good.zero

theorem high_good {w i j} (b : Big w i j) (ih : Smaller (i+j)) :
    Good (i+1) (j-1) i (highPay w i j) := by
  apply Good.sumNat (p := fun d => high w i j (d+1))
  intro d hd
  unfold high
  split
  · next h =>
    have hd' : d+1 ≤ w.length := by have := b.last_lt; omega
    have := miss_lb b.valid hd'
    have c := b.upper h.1 h.2.1
    exact ((ih _ _ _ _ (by omega) c).later (by omega)).weaken (by omega) (by omega)
  · exact Good.zero

/-- Neither budget can change, so the two extreme moves are the only choices. -/
theorem good_empty {w} (b : Big w 0 0) : Good 1 0 0 (C w 0 0) := by
  have he (v) (c : Big v 0 0) (n) : C v 0 0 n = C w 0 0 n := by
    apply identical (ready0 c) (ready0 b) (match_zero _ _)
    intro r hr
    rw [show r = 0 by omega, Nat.sub_zero, Nat.sub_zero]
    exact iff_of_true c.last_lt b.last_lt
  apply Good.of_difTwo
  have hz : dif 2 (C w 0 0) = fun _ => 0 := by
    funext n
    unfold dif
    rw [step_zero b, he _ b.up, he _ b.down, show lowPay w 0 0 n = 0 by rfl]
    omega
  rw [hz]
  exact Good.zero

/-- Once an upper cutoff is available, all terms other than positive-cost
lower moves are those of the continuation after one extra minimum. -/
theorem step_ready {w i j u} (b : Ready w i j u) (n) :
    C w i j (n+1) = C (D w) i j (n+1) + lowPay w i j n := by
  have hi : highPay w i j n = highPay (D w) i j n := by
    apply sumN_congr
    intro d _
    exact high_D b (d+1) n
  have hu : C (U w) i j n = C (U (D w)) i j n := by
    simpa only [high_U] using high_D b 0 n
  rw [step_C b.toBig, step_C b.toBig.down, hi, hu, DD b.toBig, lowPay_D]
  omega

theorem good_from_D {w i j u} (b : Ready w i j u) (ih : Smaller (i+j))
    (gd : Good (i+1) j i (C (D w) i j)) : Good (i+1) j i (C w i j) := by
  by_cases hi : i = 0
  · have he : C w i j = C (D w) i j := by
      funext n
      cases n with
      | zero => simp
      | succ n => rw [step_ready b, show lowPay w i j n = 0 by subst i; rfl, Int.add_zero]
    rw [he]
    exact gd
  · have h : Good (i+1) j (i-1) (fun n => C w i j (n+1)) := by
      rw [funext (step_ready b)]
      exact (gd.shift 1).add ((low_good b.toBig ih).weaken (by omega) (by omega))
    exact (Good.ofShift (f := C w i j) (t := 1) h).later (by omega)

/-- With j=0 the two free moves contribute a factor of 2.
After one shift, the difference for D is precisely the negative
of the positive-cost contribution from U. -/
theorem good_zero {w i} (b : Big w i 0) (ih : Smaller (i+0)) :
    Good (i+1) 0 i (C w i 0) := by
  by_cases h0 : i = 0
  · subst i; exact good_empty b
  have hd (n) : C (D w) i 0 (n+1) = C (U w) i 0 n + C (D w) i 0 n := by
    rw [step_zero b.down, constU b.down b, DD b, lowPay_D, Int.add_zero]
  have hu (n) : C (U w) i 0 (n+1) = C (U w) i 0 n + C (D w) i 0 n + lowPay (U w) i 0 n := by
    rw [step_zero b.up, constU b.up b, constD b.up b]
  apply good_from_D (ready0 b) ih
  · apply Good.of_difTwo
    apply Good.later (N := i-1+1) _ (by omega)
    apply Good.ofShift (t := 1)
    have he : (fun n => dif 2 (C (D w) i 0) (n+1)) =
        fun n => -lowPay (U w) i 0 n := by
      funext n
      unfold dif
      rw [hd (n+1),hu n,hd n]
      omega
    rw [he]
    exact (low_good b.up ih).neg

/-- With j>0 an extreme upper move makes completion impossible.
The remaining free move yields just one factor X-1. -/
theorem good_pos_D {w i j} (b : Big w i (j+1)) (ih : Smaller (i+(j+1))) :
    Good (i+1) (j+1) i (C (D w) i (j+1)) := by
  apply Good.of_difOne
  have he : dif 1 (C (D w) i (j+1)) = fun n => -highPay (D w) i (j+1) n := by
    funext n
    unfold dif
    rw [step_pos b.down (by omega), DD b, lowPay_D]
    omega
  rw [he]
  exact (high_good b.down ih).neg

theorem good_ready {w i j u} (b : Ready w i j u) : Good (i+1) j i (C w i j) := by
  suffices ∀ s, ∀ i j w u, i+j = s → Ready w i j u → Good (i+1) j i (C w i j) from
    this _ _ _ _ _ rfl b
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro i j w u he b
    subst s
    have h : Smaller (i+j) := fun _ _ _ _ hlt hw => ih _ hlt _ _ _ _ rfl hw
    cases j with
    | zero => exact good_zero b.toBig h
    | succ j => exact good_from_D b h (good_pos_D b.toBig h)

/-- Before a cutoff is available, at most one extra shift is needed. -/
theorem good_C {w i j} (b : Big w i j) : Good (i+1) j (i+1) (C w i j) := by
  have h : Smaller (i+j) := fun _ _ _ _ _ hw => good_ready hw
  cases j with
  | zero => exact (good_zero b h).later (by omega)
  | succ j =>
    apply Good.ofShift (t := 1)
    rw [funext (step_pos b (by omega))]
    exact (((high_good b h).weaken (by omega) (by omega)).add (good_pos_D b h)).add
      (((low_good b h).later (by omega)).weaken (by omega) (by omega))

/-- Cut every permutation after i+j+1 letters. The finitely many
coefficients below that length cannot affect eventual vanishing. -/
theorem good_V (i j : Nat) : Good (i+1) j (i+1+(i+j+1)) (V i j) := by
  apply Good.ofShift (t := i+j+1)
  rw [funext (fun n => V_at i j (i+j+1) n (by omega))]
  apply Good.sumWords (p := fun w => ext w i j)
  intro w hw
  obtain ⟨hv,hl⟩ := mem_perms.mp hw
  by_cases ho : (i:Int) < I w ∨ (j:Int) < J w
  · rw [funext (no_ext hv ho)]
    exact Good.zero
  · obtain ⟨hi,hj⟩ := nonneg hv
    let a := ((i:Int) - I w).toNat
    let b := ((j:Int) - J w).toNat
    have he : ext w i j = C w a b := by
      unfold C
      rw [show I w + (a:Int) = i by omega, show J w + (b:Int) = j by omega]
    have h : Big w a b := ⟨hv, by omega⟩
    rw [he]
    exact ((good_C h).later (by omega)).weaken (by omega) (by omega)

end Raj

/-! ## 9. The integer numerator -/

namespace Raj

/-- Coefficients of (kX-1)F(X), in ascending order of degree. -/
def mulLinear (k : Int) (f : Seq) : Seq
  | 0 => -f 0
  | n+1 => k * f n - f (n+1)

def powLinear (k : Int) : Nat → Seq → Seq
  | 0, f => f
  | a+1, f => mulLinear k (powLinear k a f)

theorem powLinear_rep (k : Int) (a : Nat) (f : Seq) (n) :
    powLinear k a f (n+a) = rep k a f n := by
  induction a generalizing n with
  | zero => rfl
  | succ a ih =>
    rw [show n+(a+1) = n+a+1 by omega, powLinear, mulLinear, ih n, show n+a+1 = n+1+a by omega, ih (n+1)]
    rfl

theorem denom_rep (a b : Nat) (f : Seq) (n) :
    powLinear 2 a (powLinear 1 b f) (n+b+a) = rep 2 a (rep 1 b f) n := by
  rw [powLinear_rep]
  have h : (fun r => powLinear 1 b f (r+b)) = rep 1 b f := funext (powLinear_rep 1 b f)
  rw [← h, rep_shift]

/-- The numerator has degree at most 3i + 2j + 2. -/
theorem degree_bound (i j n : Nat) (hn : 3*i+2*j+2 < n) :
    powLinear 2 (i+1) (powLinear 1 j (V i j)) n = 0 := by
  let m := n - (j+(i+1))
  have he : n = m+j+(i+1) := by omega
  rw [he, denom_rep, good_V i j m (by omega)]

theorem finite_product (i j : Nat) :
    ∃ B, ∀ n ≥ B, powLinear 2 (i+1) (powLinear 1 j (V i j)) n = 0 :=
  ⟨3*i+2*j+3, fun n hn => degree_bound i j n hn⟩

/-- Conjecture 5.11, coefficient form. For all i,j there is a
finite list of integer coefficients representing the polynomial
(2X-1)^(i+1) (X-1)^j V_{i,j}(X). Missing coefficients are zero. -/
theorem conjecture511 (i j : Nat) :
    ∃ p : List Int, ∀ n : Nat,
      powLinear 2 (i+1) (powLinear 1 j (V i j)) n = (p[n]?).getD 0 := by
  obtain ⟨B,h⟩ := finite_product i j
  let q := powLinear 2 (i+1) (powLinear 1 j (V i j))
  refine ⟨(List.range B).map q, fun n => ?_⟩
  by_cases hn : n < B
  · rw [List.getElem?_map, List.getElem?_range hn]
    rfl
  · rw [List.getElem?_eq_none (by simp; omega), h n (by omega)]
    rfl

end Raj
#print axioms Raj.conjecture511
