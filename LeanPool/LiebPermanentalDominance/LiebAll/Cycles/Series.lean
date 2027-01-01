/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Character
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.SignedHypothesis
import Mathlib.Algebra.BigOperators.Field

/-! # Extracting the exponential series from the normalized immanant

The embedding identity is applied to complex monomials before taking
absolute values. For a fixed derangement this keeps the entire sum over
injections inside the norm. Grouping next by cycle count gives the
coefficient formula for the cycle series.
-/

public section

namespace LiebAll.Cycles

open Equiv Finset Lieb
open Real (exp)

variable {n l : ℕ}

theorem derangSum_embedding (p : Nat.Partition n) (A : Matrix (Fin n) (Fin n) ℂ)
    (hl : l ≤ n) :
    (l.factorial : ℂ) * derangSum p (A-1) l =
      ∑ π ∈ fpfPerms l, (spechtChar p (embedPerm hl π) / spechtChar p 1) *
        ∑ f : Fin l ↪ Fin n, ∏ i, A (f i) (f (π i)) := by
  let g (σ : Perm (Fin n)) := (spechtChar p σ / spechtChar p 1) *
    ∏ i ∈ σ.supportFinset, (A-1) i (σ i)
  have h : derangSum p (A-1) l = ∑ σ ∈ suppPerms n l, g σ := by
    rw [derangSum, mul_sum]
    apply sum_congr rfl
    intro σ _
    dsimp only [g]
    ring
  rw [h, ← nsmul_eq_mul, ← sum_embedding_fpf_eq, sum_comm]
  apply sum_congr rfl
  intro π hπ
  have hfix := (mem_filter.mp hπ).2
  rw [mul_sum]
  apply sum_congr rfl
  intro f _
  dsimp only [g]
  rw [spechtChar_viaFintypeEmbedding p hl]
  congr 1
  refine (prod_support_viaFintypeEmbedding hfix f (fun i j => (A-1) i j)).trans ?_
  apply prod_congr rfl
  intro i _
  rw [Matrix.sub_apply, Matrix.one_apply_ne (f.injective.ne (hfix i).symm), sub_zero]

private theorem by_cycle_count (hl : 2 ≤ l) (hln : l ≤ n)
    (r : Perm (Fin l) → ℝ) (w : ℕ → ℝ) :
    (∑ π ∈ fpfPerms l, |r π| * w π.cycleType.card) / l.factorial =
      ∑ j ∈ range (n/2), mass l (j+1) r * w (j+1) := by
  let idx (π : Perm (Fin l)) := π.cycleType.card - 1
  have hpos (π : Perm (Fin l)) (hπ : π ∈ fpfPerms l) : 0 < π.cycleType.card := by
    apply Perm.card_cycleType_pos.mpr
    intro he
    exact (mem_filter.mp hπ).2 ⟨0,by omega⟩ (by rw [he]; rfl)
  have hmem (π : Perm (Fin l)) (hπ : π ∈ fpfPerms l) : idx π ∈ range (n/2) := by
    have := hpos π hπ
    have ht := twice_card_cycleType_le π
    rw [Fintype.card_fin] at ht
    rw [mem_range]
    dsimp [idx]
    omega
  rw [← sum_fiberwise_of_maps_to hmem, sum_div]
  apply sum_congr rfl
  intro j _
  have hiff (π : Perm (Fin l)) :
      π ∈ (fpfPerms l).filter (fun π => idx π = j) ↔
        (∀ i, π i ≠ i) ∧ π.cycleType.card = j+1 := by
    rw [mem_filter]
    constructor
    · rintro ⟨hf,hj⟩
      have := hpos π hf
      exact ⟨(mem_filter.mp hf).2, by dsimp [idx] at hj; omega⟩
    · rintro ⟨hf,hj⟩
      exact ⟨mem_filter.mpr ⟨mem_univ _,hf⟩,by dsimp [idx]; omega⟩
  rw [sum_subtype _ hiff, mass, div_mul_eq_mul_div, sum_mul]
  · congr 1
    apply sum_congr rfl
    intro π _
    rw [π.property.2]

theorem norm_derangSum_le_coeffs (p : Nat.Partition n) {A : Matrix (Fin n) (Fin n) ℂ}
    {H x M : ℝ} {R : ℕ → ℝ} (h : SignedHypothesis A H x M R)
    (hl : 2 ≤ l) (hln : l ≤ n) :
    ‖derangSum p (A-1) l‖ ≤ exp H *
      ∑ j ∈ range (n/2), charCoeff p hln (j+1) M (R (j+1)) *
        x^(j+1) / (j+1).factorial := by
  let w (k : ℕ) := exp H * R k * x^k * M^(l-2*k)
  let r := charNorm p hln
  have hfac : (0:ℝ) < l.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hs : ‖derangSum p (A-1) l‖ ≤
      (∑ π ∈ fpfPerms l, |r π| * w π.cycleType.card) / l.factorial := by
    rw [le_div_iff₀ hfac, mul_comm, ← Complex.norm_natCast, ← norm_mul,
      derangSum_embedding p A hln]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro π hπ
    rw [norm_mul, abs_of_nonneg (show 0 ≤ r π from norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (h l hl hln π (mem_filter.mp hπ).2) (norm_nonneg _)
  rw [by_cycle_count hl hln] at hs
  apply hs.trans_eq
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have hf : (0:ℝ) < (i+1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  unfold w r charCoeff
  field_simp

/-- The coefficient at one cycle count, including every support and the
matching factor. The constant coefficient is treated separately. -/
@[expose] noncomputable def seriesCoeff (p : Nat.Partition n) (M : ℝ) (R : ℕ → ℝ)
    (k : ℕ) : ℝ :=
  ∑ l ∈ Icc 2 n, if h : l ≤ n then charCoeff p h k M (R k) else 0

/-- The cycle series bound, with the slope left free and `x = F²`. -/
theorem immanant_le_series (p : Nat.Partition n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hdiag : ∀ i, A i i = 1)
    {H x M : ℝ} {R : ℕ → ℝ} (hH : 0 ≤ H) (h : SignedHypothesis A H x M R) :
    exp (-H) * (normImmanant p A).re ≤
      1 + ∑ j ∈ range (n/2), seriesCoeff p M R (j+1) * x^(j+1) / (j+1).factorial := by
  have hz (i : Fin n) : (A-1) i i = 0 := by
    rw [Matrix.sub_apply, Matrix.one_apply_eq, hdiag i, sub_self]
  have he := normImmanant_one_add_eq_sum_derangSum p (A-1) hz
  rw [add_comm (1 : Matrix (Fin n) (Fin n) ℂ), sub_add_cancel] at he
  rw [he, Complex.add_re, Complex.one_re, Complex.re_sum, mul_add, mul_one]
  apply add_le_add (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hH))
  simp only [seriesCoeff, sum_mul, sum_div]
  rw [sum_comm (s := range (n/2)), mul_sum]
  apply sum_le_sum
  intro l hl
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hl
  simp only [dite_eq_left hhi]
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos H)]
  exact (Complex.re_le_norm _).trans (norm_derangSum_le_coeffs p h hlo hhi)

end LiebAll.Cycles
