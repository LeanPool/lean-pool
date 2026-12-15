/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootTuples

/-! A cutoff with relative support control. The core of the cutoff
carries at least half the cardinality of its support. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral

variable {ι : Type} [Fintype ι] {B k i : ℕ} {v : ι → ℝ}

theorem threshold (c : ℕ → ℕ) (bp : 0 < B) (size : c 0 ≤ 2 ^ B * c B) :
    ∃ i < B, c i ≤ 2 * c (i + 1) := by
  by_contra! h
  have fall (j : ℕ) (hj : j ≤ B) : 2 ^ j * c j ≤ c 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left _ (h j hj).le).trans (ih (by omega))
  have p := h (B - 1) (by omega)
  rw [Nat.sub_add_cancel bp] at p
  have q := (Nat.mul_lt_mul_of_pos_left p (show 0 < 2 ^ (B - 1) by positivity)).trans_le
    (fall _ (by omega))
  rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel bp] at q
  exact q.not_ge size

/-- The linear ramp at level `i`, clipped to the interval from zero to one. -/
def ramp (v : ι → ℝ) (B i : ℕ) (z : ι) := min (max (B * v z - i) 0) 1

/-- The coordinates at or above level `i` in the rescaled vector. -/
def layer (v : ι → ℝ) (B i : ℕ) : Finset ι := univ.filter fun z => (i : ℝ) ≤ B * v z

omit [Fintype ι] in
theorem ramp_bd (v : ι → ℝ) (B i : ℕ) (z : ι) :
    0 ≤ ramp v B i z ∧ ramp v B i z ≤ 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

omit [Fintype ι] in
theorem ramp_diff (v : ι → ℝ) (B i : ℕ) (x y : ι) :
    |ramp v B i x - ramp v B i y| ≤ B * |v x - v y| := by
  have m := abs_min_sub_min_le_max (max (B * v x - i) 0) 1 (max (B * v y - i) 0) 1
  unfold ramp
  refine m.trans (max_le ((abs_max_sub_max_le_abs _ _ _).trans ?_) ?_)
  · rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [sub_self, abs_zero]
  positivity

theorem ramp_one {z : ι} (h : z ∈ layer v B (i + 1)) : ramp v B i z = 1 := by
  have p := (mem_filter.mp h).2
  rw [Nat.cast_add, Nat.cast_one] at p
  exact min_eq_right ((show 1 ≤ B * v z - i by linarith).trans (le_max_left _ _))

omit [Fintype ι] in
theorem ramp_positive {z : ι} (h : ramp v B i z ≠ 0) : (i : ℝ) < B * v z := by
  by_contra! q
  exact h (by rw [ramp, max_eq_right (sub_nonpos.mpr q), min_eq_left zero_le_one])

theorem ramp_mass (v : ι → ℝ) (B i : ℕ) :
    ((layer v B (i + 1)).card : ℝ) ≤ len (ramp v B i) ^ 2 := by
  rw [len_sq, normSq]
  have z : ∑ _ ∈ layer v B (i + 1), (1 : ℝ) = (layer v B (i + 1)).card := by simp
  rw [← z]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (layer v B (i + 1)))
    (fun z _ _ => sq_nonneg (ramp v B i z)))
  exact sum_le_sum (fun z hz => by rw [ramp_one hz, one_pow])

/-- A clipped vector with the mass and support guarantees of the ramp construction. -/
structure Ramp (v : ι → ℝ) (B k : ℕ) where
  /-- The ramp vector before normalization. -/
  raw : ι → ℝ
  bd : ∀ z, 0 ≤ raw z ∧ raw z ≤ 1
  pos : ∀ z, raw z ≠ 0 → 0 < v z
  diff : ∀ x y, |raw x - raw y| ≤ B * |v x - v y|
  lower : (k : ℝ) ≤ len raw ^ 2
  /-- The finite coordinates supporting the ramp construction. -/
  carrier : Finset ι
  supp : ∀ z, raw z ≠ 0 → z ∈ carrier
  small : (carrier.card : ℝ) ≤ 2 * len raw ^ 2

theorem choose_ramp (bp : 0 < B) (size : Fintype.card ι ≤ 2 ^ B * k)
    {D : Finset ι} (large : k ≤ D.card) (core : ∀ z ∈ D, v z = 1) :
    Nonempty (Ramp v B k) := by
  have lower (j : ℕ) (hj : j ≤ B) : k ≤ (layer v B j).card := by
    apply large.trans
    apply card_le_card
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _, by rw [core z hz, mul_one]; exact_mod_cast hj⟩
  have sz := (card_le_univ (layer v B 0)).trans
    (size.trans (Nat.mul_le_mul_left _ (lower B le_rfl)))
  obtain ⟨i, hi, c⟩ := threshold (fun j => (layer v B j).card) bp sz
  refine ⟨ramp v B i, ramp_bd v B i,?_, ramp_diff v B i,?_, layer v B i,?_,?_⟩
  · intro z nz
    exact pos_of_mul_pos_right ((Nat.cast_nonneg _).trans_lt (ramp_positive nz))
      (Nat.cast_nonneg _)
  · exact (Nat.cast_le.mpr (lower _ hi)).trans (ramp_mass v B i)
  · exact fun _ nz => mem_filter.mpr ⟨mem_univ _, (ramp_positive nz).le⟩
  exact (by exact_mod_cast c : ((layer v B i).card : ℝ) ≤ 2 * (layer v B (i + 1)).card).trans
    (mul_le_mul_of_nonneg_left (ramp_mass v B i) (by norm_num))

end BGT.Root
