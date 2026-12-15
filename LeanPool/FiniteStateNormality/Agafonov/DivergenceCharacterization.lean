/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FiniteKLSeparation
public import LeanPool.FiniteStateNormality.Agafonov.NormalDivergence

/-!
# Divergence Characterization
-/

@[expose] public section

namespace Agafonov
open Filter Topology
open scoped BigOperators ENNReal
noncomputable section

open Classical in
theorem LetterDistribution.klBits_tendsto_zero_iff_prob_tendsto {b : ℕ}
    (α : LetterDistribution b) (hα : α.FullSupport) (μ : ℕ → LetterDistribution b) :
    Tendsto (fun n => (μ n).klBits α) atTop (𝓝 0) ↔
      ∀ a, Tendsto (fun n => (μ n).prob a) atTop (𝓝 (α.prob a)) :=
  ⟨fun h a => α.prob_tendsto_of_klBits_tendsto_zero hα μ h a,
    fun h => α.klBits_tendsto_self hα μ h⟩

open Classical in
theorem LetterDistribution.klBits_eq_zero_iff_of_fullSupport {b : ℕ}
    (μ α : LetterDistribution b) (hα : α.FullSupport) :
    μ.klBits α = 0 ↔ ∀ a, μ.prob a = α.prob a := by
  constructor
  · intro h a
    have hs := μ.sqrt_coordinate_sq_le_KL α hα a
    simp only [h, ENNReal.toReal_zero, zero_mul] at hs
    have he : Real.sqrt (μ.prob a) = Real.sqrt (α.prob a) := by nlinarith
    nlinarith [Real.sq_sqrt (μ.nonneg a), Real.sq_sqrt (α.nonneg a)]
  · intro h
    rw [μ.klBits_of_fullSupport_right α hα]
    have ht (a : Fin b) : μ.prob a * Real.log (μ.prob a / α.prob a) = 0 := by
      simp [h a, ne_of_gt (hα a)]
    simp only [ht, Finset.sum_const_zero, zero_div, ENNReal.ofReal_zero]

open Classical in
/-- A zero supremum of normalized nonnegative block limsups makes each
positive-length block limsup zero. -/
theorem upperBlockDivergence_eq_zero_of_upperDivergence_eq_zero {b : ℕ}
    (x : ℕ → Fin b) (α : LetterDistribution b) (h : upperDivergence x α = 0)
    (k : ℕ) (hk : 0 < k) : upperBlockDivergence x α k = 0 := by
  have hs : ∀ j : ℕ, upperBlockDivergence x α (j+1) / (j+1 : ℕ) = 0 :=
    ENNReal.iSup_eq_zero.mp h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  simpa using hs j

open Classical in
theorem blockKL_tendsto_zero_of_upperDivergence_eq_zero {b : ℕ}
    (x : ℕ → Fin b) (α : LetterDistribution b) (h : upperDivergence x α = 0)
    (k : ℕ) (hk : 0 < k) : Tendsto (blockKL x α k) atTop (𝓝 0) := by
  apply tendsto_of_le_liminf_of_limsup_le (show (0 : ℝ≥0∞) ≤
    liminf (blockKL x α k) atTop from bot_le)
  exact le_of_eq (upperBlockDivergence_eq_zero_of_upperDivergence_eq_zero x α h k hk)

open Classical in
/-- The reverse full-support direction of the corrected ADSD characterization.
The empirical laws are permitted to have zeros throughout the proof. -/
theorem isWeightedNormal_of_upperDivergence_eq_zero {b : ℕ}
    (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b)
    (h : upperDivergence x α = 0) : IsWeightedNormal α x := by
  apply (isWeightedNormal_iff_blocking α x).mpr
  intro w hw
  have hkl := blockKL_tendsto_zero_of_upperDivergence_eq_zero x α h w.length hw
  have hc := (α.blockLaw w.length).prob_tendsto_of_klBits_tendsto_zero
    (α.blockLaw_fullSupport hα w.length) (empiricalBlockLaw x w.length) hkl
    ((blockWordEquiv b w.length).symm w.get)
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [empiricalBlockLaw, LetterDistribution.blockLaw, Equiv.apply_symm_apply,
    List.ofFn_get, Nat.cast_add, Nat.cast_one] using hc

open Classical in
/-- Corrected Section II characterization, with full support explicit. -/
theorem isWeightedNormal_iff_upperDivergence_eq_zero {b : ℕ}
    (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b) :
    IsWeightedNormal α x ↔ upperDivergence x α = 0 :=
  ⟨fun h => h.upperDivergence_eq_zero hα,
    isWeightedNormal_of_upperDivergence_eq_zero α hα x⟩

open Classical in
theorem upperDivergence_pos_of_not_normal {b : ℕ} (α : LetterDistribution b)
    (hα : α.FullSupport) (x : ℕ → Fin b) (hx : ¬ IsWeightedNormal α x) :
    0 < upperDivergence x α := by
  apply pos_iff_ne_zero.mpr
  intro h
  exact hx (isWeightedNormal_of_upperDivergence_eq_zero α hα x h)

end
end Agafonov
