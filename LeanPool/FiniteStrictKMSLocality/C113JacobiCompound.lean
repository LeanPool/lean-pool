/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113JacobiSpectrum
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-! The positive additive compound of a nearest-neighbor Jacobi matrix. -/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.Operator
open NormedSpace

namespace C113Jacobi

/-- The natural index type for the minors of fixed order. -/
abbrev Ordered (p N : ℕ) := {f : Fin p → Fin N // StrictMono f}

noncomputable instance (p N : ℕ) : Fintype (Ordered p N) := Fintype.ofFinite _

/-- The additive compound of a zero-diagonal path matrix. A nonzero entry changes exactly one
site of the ordered tuple. For adjacent sites this has no exterior reordering sign. -/
noncomputable def additiveCompound {N p : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Ordered p N) (Ordered p N) ℝ :=
  Matrix.of fun I J => ∑ r, if ∀ s ≠ r, J.val s = I.val s then A (I.val r) (J.val r) else 0

private theorem additiveCompound_nonneg {N p : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (I J : Ordered p N) : 0 ≤ additiveCompound A I J := by
  change 0 ≤ ∑ r, if ∀ s ≠ r, J.val s = I.val s then A (I.val r) (J.val r) else 0
  exact Finset.sum_nonneg fun _ _ => by split_ifs; exacts [hA _ _, le_rfl]

/-- If one coordinate moves one step into a vacancy, the tuple remains strictly ordered. -/
theorem strictMono_update_of_neighbor {N p : ℕ} (I : Ordered p N) (r : Fin p) (j : Fin N)
    (hadj : Neighbor (I.val r) j) (hfree : ∀ s ≠ r, I.val s ≠ j) :
    StrictMono (Function.update I.val r j) := by
  intro a b hab
  by_cases har : a = r
  · subst a
    have hbr : b ≠ r := ne_of_gt hab
    simp only [Function.update_self, Function.update_of_ne hbr]
    have hlt := I.property hab
    have hne := hfree b hbr
    simp only [Neighbor, ← Fin.val_fin_lt] at hadj hlt hne ⊢
    omega
  · by_cases hbr : b = r
    · subst b
      simp only [Function.update_self, Function.update_of_ne har]
      have hlt := I.property hab
      have hne := hfree a har
      simp only [Neighbor, ← Fin.val_fin_lt] at hadj hlt hne ⊢
      omega
    · simpa [Function.update_of_ne har, Function.update_of_ne hbr] using I.property hab

private theorem additiveCompound_entry_pos {N p : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {I J : Ordered p N} (r : Fin p)
    (hs : ∀ s ≠ r, J.val s = I.val s) (hr : 0 < A (I.val r) (J.val r)) :
    0 < additiveCompound A I J := by
  change 0 < ∑ s, if ∀ k ≠ s, J.val k = I.val k then A (I.val s) (J.val s) else 0
  refine Finset.sum_pos' (fun _ _ => ?_) ⟨r, Finset.mem_univ _, by rw [ite_eq_left hs]; exact hr⟩
  split_ifs
  · exact hA _ _
  · exact le_rfl

private theorem index_le_ordered_val {N p : ℕ} (I : Ordered p N) (r : Fin p) :
    r.val ≤ (I.val r).val := by
  suffices ∀ k, ∀ s : Fin p, s.val = k → k ≤ (I.val s).val by exact this _ _ rfl
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro s hs
    let s' : Fin p := ⟨k, by omega⟩
    have hlt : s' < s := by change k < s.val; omega
    exact Nat.succ_le_of_lt ((ih s' rfl).trans_lt (I.property hlt))

private theorem predecessor_step {N p : ℕ} (hp : p ≤ N) (I : Ordered p N)
    (hI : I.val ≠ fun r => Fin.castLE hp r) :
    ∃ J : Ordered p N, ∃ r : Fin p, (J.val r).val + 1 = (I.val r).val ∧
      (∀ s ≠ r, J.val s = I.val s) ∧ (∑ s, (J.val s).val) < ∑ s, (I.val s).val := by
  let S := Finset.univ.filter (fun r : Fin p => r.val < (I.val r).val)
  have hS : S.Nonempty := by
    by_contra h
    apply hI
    funext s
    apply Fin.ext
    have hl := index_le_ordered_val I s
    by_contra hne
    exact h ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_ne hl (Ne.symm hne)⟩⟩
  let r : Fin p := S.min' hS
  have hr : r.val < (I.val r).val := (Finset.mem_filter.mp (S.min'_mem hS)).2
  let j : Fin N := ⟨(I.val r).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le ..) (I.val r).isLt⟩
  have hj : j.val + 1 = (I.val r).val := by change (I.val r).val - 1 + 1 = _; omega
  have hvacancy : ∀ s ≠ r, I.val s ≠ j := by
    intro s hsr heq
    have hval := congrArg Fin.val heq
    rcases lt_or_gt_of_ne hsr with hsr | hsr
    · have hs : ¬ s.val < (I.val s).val := by
        intro hlt
        have hs_mem : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        exact not_le_of_gt hsr (S.min'_le s hs_mem)
      change s.val < r.val at hsr
      omega
    · have hh : (I.val r).val < (I.val s).val := I.property hsr
      omega
  let J : Ordered p N := ⟨Function.update I.val r j,
    strictMono_update_of_neighbor I r j (Or.inr hj) hvacancy⟩
  have hJr : J.val r = j := Function.update_self r j I.val
  have hJ : ∀ s ≠ r, J.val s = I.val s := fun _ hs => Function.update_of_ne hs j I.val
  refine ⟨J, r, by simpa only [hJr] using hj, hJ, ?_⟩
  refine Finset.sum_lt_sum (fun s _ => ?_) ⟨r, Finset.mem_univ _, by rw [hJr]; omega⟩
  by_cases hs : s = r
  · subst s
    rw [hJr]
    omega
  · rw [hJ s hs]

/-- A tuple can be moved into the left-justified tuple by one-place vacancy moves, and every
such move can be reversed. This gives positive powers in both directions. -/
private theorem additiveCompound_pow_pos_base {N p : ℕ} (hp : p ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hedge : ∀ i j, Neighbor i j → 0 < A i j) (I : Ordered p N) :
    let B : Matrix (Ordered p N) (Ordered p N) ℝ := additiveCompound A
    let L : Ordered p N := ⟨fun r => Fin.castLE hp r, fun _ _ h => h⟩
    ∃ k : ℕ, 0 < (B ^ k) I L ∧ 0 < (B ^ k) L I := by
  intro B L
  generalize hm : (∑ s, (I.val s).val) = m
  induction m using Nat.strong_induction_on generalizing I with
  | ind m ih =>
    by_cases h : I = L
    · subst I
      exact ⟨0, by simp⟩
    have hI : I.val ≠ fun r => Fin.castLE hp r := fun hval => h (Subtype.ext hval)
    obtain ⟨J, r, hr, hc, hd⟩ := predecessor_step hp I hI
    rw [hm] at hd
    obtain ⟨k, hk₁, hk₂⟩ := ih _ hd J rfl
    have hIJ : 0 < B I J := additiveCompound_entry_pos hA r hc (hedge _ _ (Or.inr hr))
    have hJI : 0 < B J I := additiveCompound_entry_pos hA r
      (fun s hs => (hc s hs).symm) (hedge _ _ (Or.inl hr))
    have hn : ∀ X Y, 0 ≤ B X Y := additiveCompound_nonneg hA
    refine ⟨k + 1, ?_, ?_⟩
    · rw [pow_succ', Matrix.mul_apply]
      refine lt_of_lt_of_le (mul_pos hIJ hk₁)
        (Finset.single_le_sum (f := fun X ↦ B I X * (B ^ k) X L) ?_ (Finset.mem_univ J))
      exact fun X _ => mul_nonneg (hn I X) (Matrix.pow_apply_nonneg hn k X L)
    · rw [pow_succ, Matrix.mul_apply]
      refine lt_of_lt_of_le (mul_pos hk₂ hJI)
        (Finset.single_le_sum (f := fun X ↦ (B ^ k) L X * B X I) ?_ (Finset.mem_univ J))
      exact fun X _ => mul_nonneg (Matrix.pow_apply_nonneg hn k L X) (hn X I)

/-- Every pair of ordered tuples is joined by positive terms in a power of the additive compound.
The power is allowed to be zero for a singleton space, including the top and zeroth degrees. -/
theorem additiveCompound_exists_pow_pos {N p : ℕ} (hp : p ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hedge : ∀ i j, Neighbor i j → 0 < A i j) (I J : Ordered p N) :
    ∃ k : ℕ, 0 < ((additiveCompound A) ^ k) I J := by
  let B : Matrix (Ordered p N) (Ordered p N) ℝ := additiveCompound A
  let L : Ordered p N := ⟨fun r => Fin.castLE hp r, fun _ _ h => h⟩
  obtain ⟨m, hm, _⟩ := additiveCompound_pow_pos_base hp hA hedge I
  obtain ⟨n, _, hn⟩ := additiveCompound_pow_pos_base hp hA hedge J
  have hB : ∀ X Y, 0 ≤ B X Y := additiveCompound_nonneg hA
  refine ⟨m + n, ?_⟩
  change 0 < (B ^ (m + n)) I J
  rw [pow_add, Matrix.mul_apply]
  refine lt_of_lt_of_le (mul_pos hm hn)
    (Finset.single_le_sum (f := fun X => (B ^ m) I X * (B ^ n) X J) ?_ (Finset.mem_univ L))
  exact fun X _ => mul_nonneg (Matrix.pow_apply_nonneg hB m I X) (Matrix.pow_apply_nonneg hB n X J)

/-- A nonnegative matrix has strictly positive exponential entries wherever some power has a
strictly positive entry. -/
theorem exp_apply_pos_of_pow_apply_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j) (i j : ι)
    {k : ℕ} (hk : 0 < (B ^ k) i j) : 0 < exp B i j := by
  let f : ℕ → Matrix ι ι ℝ := fun n => (n.factorial : ℝ)⁻¹ • B ^ n
  have hBsum : HasSum f (exp B) := exp_series_hasSum_exp' (𝕂 := ℝ) B
  have hentry := Pi.hasSum.mp (Pi.hasSum.mp hBsum i) j
  rw [← hentry.tsum_eq]
  refine lt_of_lt_of_le ?_ (hentry.summable.le_tsum k fun n _ => ?_)
  · exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))) hk
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Matrix.pow_apply_nonneg hB n i j)

/-- Strict entrywise positivity of the exponential of the path additive compound. -/
theorem exp_additiveCompound_apply_pos {N p : ℕ} (hp : p ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hedge : ∀ i j, Neighbor i j → 0 < A i j) (I J : Ordered p N) :
    0 < exp (additiveCompound A) I J := by
  obtain ⟨k, hk⟩ := additiveCompound_exists_pow_pos hp hA hedge I J
  exact exp_apply_pos_of_pow_apply_pos _ (additiveCompound_nonneg hA) I J hk

end C113Jacobi
