/-
Copyright (c) 2026 Christian Rolando. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Rolando
-/
/- Modified for Lean Pool. The upstream source is MIT-licensed.
The original MIT copyright and permission notice is reproduced in LeanPool/SturmianEnergy.lean.
-/
module

public import LeanPool.SturmianEnergy.Defs
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Count
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.FieldSimp

/-!
# Sturmian energy — Binary words, generating polynomial, and reflection identity

Implements the binary word model in this module:
- `Letter.a` (occupied) and `Letter.b` (empty).
- `Fz z w`: generating polynomial `∑_{i < |w|} [w_i = a] z^i`.
- `Ez z w`: pair energy `∑_{i < j < |w|} [w_i = a] [w_j = a] z^(j - i)`.
- `reflection_identity`:
  `Ez z (u.reverse ++ v ++ w) - Ez z (u.reverse ++ v.reverse ++ w) =
    z * (Fz z u - Fz z w) * (Fz z v - Fz z v.reverse)`.
- Bridge between `Finset ℕ` (`wordOfSet`, `setOfWord`) and `H p A = Ez (1 / p) (wordOfSet s A)`.
-/

@[expose] public section

namespace SturmianEnergy

/-- Binary alphabet: `a` denotes an occupied site, `b` an empty site. -/
inductive Letter : Type
  | a
  | b
  deriving DecidableEq, Repr

/-- A finite word over the ordered binary alphabet. -/
abbrev Word := List Letter

/-- Real indicator of `Letter.a`. -/
def indA : Letter → ℝ
  | .a => 1
  | .b => 0

/-- Number of occurrences of `Letter.a` in a word. -/
def countA (w : Word) : ℕ :=
  w.count Letter.a

/-- Generating polynomial `F_z(w) = ∑_{i < |w|} [w_i = a] * z^i`, defined recursively. -/
def Fz (z : ℝ) : Word → ℝ
  | [] => 0
  | c :: w => indA c + z * Fz z w

/-- Word pair energy `E_z(w) = ∑_{i < j < |w|} [w_i = a] * [w_j = a] * z^(j - i)`, defined
recursively. -/
def Ez (z : ℝ) : Word → ℝ
  | [] => 0
  | c :: w => indA c * z * Fz z w + Ez z w

lemma countA_nil : countA [] = 0 := rfl

lemma countA_cons_a (w : Word) : countA (.a :: w) = countA w + 1 := by
  simp [countA]

lemma countA_cons_b (w : Word) : countA (.b :: w) = countA w := by
  simp [countA]

lemma countA_append (u v : Word) : countA (u ++ v) = countA u + countA v := by
  simp [countA, List.count_append]

lemma countA_reverse (w : Word) : countA w.reverse = countA w := by
  simp [countA, List.count_reverse]

lemma countA_le_length (w : Word) : countA w ≤ w.length :=
  List.count_le_length

/-- Preservation of length under subword reversal. -/
lemma length_reverse_middle (u v w : Word) :
    (u.reverse ++ v.reverse ++ w).length = (u.reverse ++ v ++ w).length := by
  simp

/-- Preservation of `countA` under subword reversal. -/
lemma countA_reverse_middle (u v w : Word) :
    countA (u.reverse ++ v.reverse ++ w) = countA (u.reverse ++ v ++ w) := by
  simp [countA_append, countA_reverse]

/-- Explicit sum formula for `Fz`. -/
lemma Fz_eq_sum (z : ℝ) (w : Word) :
    Fz z w = ∑ i : Fin w.length, indA w[i.val] * z ^ (i : ℕ) := by
  induction w with
  | nil => simp [Fz]
  | cons c w ih =>
    simp only [Fz, ih, List.length_cons, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ']
    ring

/-- Explicit sum formula for `Fz` over `Finset.range`. -/
lemma Fz_eq_sum_range (z : ℝ) (w : Word) :
    Fz z w = ∑ i ∈ Finset.range w.length,
      (if h : i < w.length then indA w[i] else 0) * z ^ i := by
  rw [Fz_eq_sum, ← Fin.sum_univ_eq_sum_range
    (fun i => (if h : i < w.length then indA w[i] else 0) * z ^ i)]
  apply Finset.sum_congr rfl
  intro i _
  simp [i.isLt]

lemma Fz_append (z : ℝ) (u v : Word) :
    Fz z (u ++ v) = Fz z u + z ^ u.length * Fz z v := by
  induction u with
  | nil => simp [Fz]
  | cons c u ih =>
    simp only [List.cons_append, Fz, ih, List.length_cons, pow_succ']
    ring

lemma Fz_singleton (z : ℝ) (c : Letter) : Fz z [c] = indA c := by
  simp [Fz]

lemma Fz_reverse_cons (z : ℝ) (c : Letter) (w : Word) :
    Fz z (w.reverse ++ [c]) = Fz z w.reverse + z ^ w.length * indA c := by
  rw [Fz_append, Fz_singleton, List.length_reverse]

/-- Append formula for `Ez`: cross-interactions factor as `z * Fz z u.reverse * Fz z v`. -/
lemma Ez_append (z : ℝ) (u v : Word) :
    Ez z (u ++ v) = Ez z u + Ez z v + z * Fz z u.reverse * Fz z v := by
  induction u with
  | nil => simp [Ez, Fz]
  | cons c u ih =>
    simp only [List.cons_append, Ez, ih, Fz_append, List.reverse_cons, Fz_singleton,
      List.length_reverse]
    ring

/-- Reversal invariance of word energy: `Ez z w.reverse = Ez z w`. -/
lemma Ez_reverse (z : ℝ) (w : Word) : Ez z w.reverse = Ez z w := by
  induction w with
  | nil => simp [Ez]
  | cons c w ih =>
    simp only [List.reverse_cons, Ez_append, Ez, Fz, ih, List.reverse_reverse]
    ring

/-- Algebraic reflection identity (valid for all `z : ℝ` and all words `u, v, w`). -/
theorem reflection_identity (z : ℝ) (u v w : Word) :
    Ez z (u.reverse ++ v ++ w) - Ez z (u.reverse ++ v.reverse ++ w) =
      z * (Fz z u - Fz z w) * (Fz z v - Fz z v.reverse) := by
  have h1 : Ez z (u.reverse ++ v ++ w) =
      Ez z u + Ez z v + Ez z w
      + z * Fz z u * Fz z v
      + z * Fz z v.reverse * Fz z w
      + z ^ (v.length + 1) * Fz z u * Fz z w := by
    rw [List.append_assoc, Ez_append, Ez_append, Ez_reverse, List.reverse_reverse,
      Fz_append, pow_succ']
    ring
  have h2 : Ez z (u.reverse ++ v.reverse ++ w) =
      Ez z u + Ez z v + Ez z w
      + z * Fz z u * Fz z v.reverse
      + z * Fz z v * Fz z w
      + z ^ (v.length + 1) * Fz z u * Fz z w := by
    rw [List.append_assoc, Ez_append, Ez_append, Ez_reverse, Ez_reverse,
      List.reverse_reverse, List.reverse_reverse, Fz_append, List.length_reverse, pow_succ']
    ring
  rw [h1, h2]
  ring

/-- Explicit double sum formula for `Ez`. -/
lemma Ez_eq_sum (z : ℝ) (w : Word) :
    Ez z w = ∑ i ∈ Finset.range w.length, ∑ j ∈ Finset.range w.length with i < j,
      (if hi : i < w.length then indA w[i] else 0) *
      (if hj : j < w.length then indA w[j] else 0) * z ^ (j - i) := by
  induction w with
  | nil => simp [Ez]
  | cons c w ih =>
    simp only [Ez, ih, List.length_cons, Finset.sum_range_succ']
    have hzero :
        (∑ j ∈ Finset.range (w.length + 1) with 0 < j,
          (if h0 : 0 < w.length + 1 then indA (c :: w)[0] else 0) *
          (if hj : j < w.length + 1 then indA (c :: w)[j] else 0) * z ^ (j - 0)) =
        indA c * z * Fz z w := by
      have hfilt : (Finset.range (w.length + 1)).filter (0 < ·) =
          (Finset.range w.length).image (· + 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hj, hpos⟩
          exact ⟨j - 1, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨by omega, by omega⟩
      rw [hfilt, Finset.sum_image (by intro x _ y _ h; dsimp only at h; omega)]
      rw [Fz_eq_sum_range, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k < w.length := Finset.mem_range.mp hk
      have hk1 : k + 1 < w.length + 1 := by omega
      simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero, hk1,
        List.getElem_cons_succ, Nat.sub_zero, hk', pow_succ']
      ring
    have hsucc :
        (∑ k ∈ Finset.range w.length,
          ∑ j ∈ Finset.range (w.length + 1) with k + 1 < j,
            (if hk : k + 1 < w.length + 1 then indA (c :: w)[k + 1] else 0) *
            (if hj : j < w.length + 1 then indA (c :: w)[j] else 0) * z ^ (j - (k + 1))) =
        ∑ k ∈ Finset.range w.length,
          ∑ j ∈ Finset.range w.length with k < j,
            (if hk : k < w.length then indA w[k] else 0) *
            (if hj : j < w.length then indA w[j] else 0) * z ^ (j - k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k < w.length := Finset.mem_range.mp hk
      have hfilt : (Finset.range (w.length + 1)).filter (k + 1 < ·) =
          ((Finset.range w.length).filter (k < ·)).image (· + 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hj, hlt⟩
          exact ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨m, ⟨hm, hkm⟩, rfl⟩
          exact ⟨by omega, by omega⟩
      rw [hfilt, Finset.sum_image (by intro x _ y _ h; dsimp only at h; omega)]
      apply Finset.sum_congr rfl
      intro m hm
      have hm' : m < w.length := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      have hk1 : k + 1 < w.length + 1 := by omega
      have hm1 : m + 1 < w.length + 1 := by omega
      simp only [hk1, ↓reduceDIte, List.getElem_cons_succ, hm1, hk', hm', Nat.add_sub_add_right]
    rw [hzero, hsucc]
    ring

/-! ### Conversion between `Finset ℕ` and `Word` -/

/-- The binary word of length `s` encoding `A ⊆ {0, ..., s - 1}`. -/
def wordOfSet (s : ℕ) (A : Finset ℕ) : Word :=
  List.ofFn (fun i : Fin s => if (i : ℕ) ∈ A then Letter.a else Letter.b)

/-- The subset of `{0, ..., |w| - 1}` of positions where `w[i] = Letter.a`. -/
def setOfWord (w : Word) : Finset ℕ :=
  (Finset.range w.length).filter (fun i => if h : i < w.length then w[i] = Letter.a else False)

@[simp]
lemma wordOfSet_length (s : ℕ) (A : Finset ℕ) : (wordOfSet s A).length = s := by
  simp [wordOfSet]

lemma wordOfSet_getElem (s : ℕ) (A : Finset ℕ) (i : ℕ) (hi : i < s) :
    (wordOfSet s A)[i]'(by simp [hi]) = if i ∈ A then Letter.a else Letter.b := by
  simp [wordOfSet]

lemma mem_setOfWord_iff (w : Word) (i : ℕ) :
    i ∈ setOfWord w ↔ ∃ h : i < w.length, w[i] = Letter.a := by
  simp only [setOfWord, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h, hw⟩
    simp only [h, ↓reduceDIte] at hw
    exact ⟨h, hw⟩
  · rintro ⟨h, hw⟩
    exact ⟨h, by simp [h, hw]⟩

lemma setOfWord_subset_range (w : Word) : setOfWord w ⊆ Finset.range w.length :=
  Finset.filter_subset _ _

lemma setOfWord_card (w : Word) : (setOfWord w).card = countA w := by
  induction w with
  | nil => simp [setOfWord, countA]
  | cons c w ih =>
    have hstep :
        setOfWord (c :: w) =
        (if c = .a then {0} else ∅) ∪ (setOfWord w).image (· + 1) := by
      ext i
      simp only [mem_setOfWord_iff, Finset.mem_union, Finset.mem_image]
      cases i with
      | zero =>
        cases c <;> simp
      | succ k =>
        cases c <;> simp
    rw [hstep]
    have hdisj :
        Disjoint (if c = .a then ({0} : Finset ℕ) else ∅) ((setOfWord w).image (· + 1)) := by
      cases c <;> simp
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h), ih]
    cases c
    · simp [countA_cons_a]; omega
    · simp [countA_cons_b]

lemma setOfWord_admissible (w : Word) :
    Admissible w.length (countA w) (setOfWord w) :=
  ⟨setOfWord_subset_range w, setOfWord_card w⟩

lemma setOfWord_wordOfSet {s : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range s) :
    setOfWord (wordOfSet s A) = A := by
  ext i
  rw [mem_setOfWord_iff]
  constructor
  · rintro ⟨hi, hw⟩
    simp only [wordOfSet_length] at hi
    rw [wordOfSet_getElem s A i hi] at hw
    by_contra hnot
    simp [hnot] at hw
  · intro hi
    have his : i < s := Finset.mem_range.mp (hA hi)
    refine ⟨by simp [his], ?_⟩
    rw [wordOfSet_getElem s A i his]
    simp [hi]

lemma wordOfSet_setOfWord (w : Word) :
    wordOfSet w.length (setOfWord w) = w := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [wordOfSet_getElem w.length (setOfWord w) i h2]
    by_cases hmem : i ∈ setOfWord w
    · simp only [hmem, ↓reduceIte]
      rcases (mem_setOfWord_iff w i).mp hmem with ⟨_, hwi⟩
      exact hwi.symm
    · simp only [hmem, ↓reduceIte]
      cases hwi : w[i]
      · exfalso; exact hmem ((mem_setOfWord_iff w i).mpr ⟨h2, hwi⟩)
      · rfl

lemma countA_wordOfSet {s : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range s) :
    countA (wordOfSet s A) = A.card := by
  rw [← setOfWord_card, setOfWord_wordOfSet hA]

lemma wordOfSet_R {s : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range s) :
    wordOfSet s (R s A) = (wordOfSet s A).reverse := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have his : i < s := by simpa using h1
    rw [wordOfSet_getElem s (R s A) i his, List.getElem_reverse]
    have hidx : (wordOfSet s A).length - 1 - i = s - 1 - i := by simp
    simp only [hidx]
    rw [wordOfSet_getElem s A (s - 1 - i) (by omega)]
    by_cases hmem : s - 1 - i ∈ A
    · have hR : i ∈ R s A := (mem_R_iff hA).mpr ⟨his, hmem⟩
      simp [hmem, hR]
    · have hR : i ∉ R s A := fun h => hmem ((mem_R_iff hA).mp h).2
      simp [hmem, hR]

lemma setOfWord_reverse (w : Word) :
    setOfWord w.reverse = R w.length (setOfWord w) := by
  have h := wordOfSet_R (setOfWord_subset_range w)
  rw [wordOfSet_setOfWord] at h
  rw [← h, setOfWord_wordOfSet (R_subset_range (setOfWord_subset_range w))]

/-- Exact link between `Ez (1 / p)` and `H p A` for any `A ⊆ range s` and any `p : ℝ`. -/
theorem Ez_wordOfSet (p : ℝ) {s : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range s) :
    Ez (1 / p) (wordOfSet s A) = H p A := by
  rw [Ez_eq_sum, H]
  set w := wordOfSet s A
  have hwlen : w.length = s := wordOfSet_length s A
  have h1 :
      ∑ i ∈ Finset.range w.length, ∑ j ∈ Finset.range w.length with i < j,
        (if hi : i < w.length then indA w[i] else 0) *
        (if hj : j < w.length then indA w[j] else 0) * (1 / p) ^ (j - i) =
      ∑ i ∈ Finset.range s, if i ∈ A then
        ∑ j ∈ Finset.range s with i < j, if j ∈ A then (1 : ℝ) / p ^ (j - i) else 0
      else 0 := by
    apply Finset.sum_congr (by rw [hwlen])
    intro i hi
    have his : i < s := Finset.mem_range.mp hi
    have hiw : i < w.length := by omega
    have hwi : w[i]'hiw = if i ∈ A then Letter.a else Letter.b := wordOfSet_getElem s A i his
    by_cases hiA : i ∈ A
    · simp only [hiA, ↓reduceIte]
      apply Finset.sum_congr (by rw [hwlen])
      intro j hj
      have hjs : j < s := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hjw : j < w.length := by omega
      have hwj : w[j]'hjw = if j ∈ A then Letter.a else Letter.b := wordOfSet_getElem s A j hjs
      simp only [hiw, hjw, ↓reduceDIte, hwi, hwj]
      by_cases hjA : j ∈ A
      · simp [hiA, hjA, indA, one_div, inv_pow]
      · simp [hiA, hjA, indA]
    · simp only [hiA, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro j hj
      have hjw : j < w.length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      simp only [hiw, hjw, ↓reduceDIte, hwi]
      simp [hiA, indA]
  rw [h1, ← Finset.sum_filter]
  have hfiltA : (Finset.range s).filter (· ∈ A) = A := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hA h, h⟩⟩
  rw [hfiltA]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨_, hij⟩, hjA⟩
    exact ⟨hjA, hij⟩
  · rintro ⟨hjA, hij⟩
    exact ⟨⟨hA hjA, hij⟩, hjA⟩

/-- Equivalent form via `setOfWord`. -/
theorem Ez_eq_H_setOfWord (p : ℝ) (w : Word) :
    Ez (1 / p) w = H p (setOfWord w) := by
  conv_lhs => rw [← wordOfSet_setOfWord w]
  exact Ez_wordOfSet p (setOfWord_subset_range w)

end SturmianEnergy
