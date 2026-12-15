/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Ratio.HSTail
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-! # Spectral -/

@[expose] public section
noncomputable section

open Filter Function Set ContinuousLinearMap
open scoped Topology InnerProductSpace InnerProduct CStarAlgebra

namespace C182Infinite

open C182TriadOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "EndH" => H →L[ℂ] H

/-- The original strict gap simultaneously bounds both unwhitened
deficiencies in operator order. -/
theorem joint_and_block_order (p : MarkedBlocks (H := H) (ι := ι)) (K : EndH)
    (hK : 0 ≤ K) {q : ℝ} (hn : ‖K‖ ≤ q) :
    algebraMap ℝ EndH (1-q) ≤ jointDeficiency K ∧ jointDeficiency K ≤ 1 ∧
    algebraMap ℝ EndH (1-q) ≤ p.blockDeficiency K ∧ p.blockDeficiency K ≤ 1 := by
  have hq := (norm_nonneg K).trans hn
  have hKq : K ≤ algebraMap ℝ EndH q :=
    (CStarAlgebra.norm_le_iff_le_algebraMap K hq hK).mp hn
  have hDq := p.tagDiagonal_mono hKq
  rw [p.tagDiagonal_algebraMap] at hDq
  have hD0 : 0 ≤ p.tagDiagonal K := by
    have h := p.tagDiagonal_mono hK
    simpa only [MarkedBlocks.tagDiagonal, mul_zero, zero_mul,Finset.sum_const_zero] using h
  unfold jointDeficiency
  rw [p.blockDeficiency_eq,map_sub,map_one]
  exact ⟨sub_le_sub_left hKq 1,sub_le_self _ hK, sub_le_sub_left hDq 1,sub_le_self _ hD0⟩

theorem block_spectrum_mem_interval (p : MarkedBlocks (H := H) (ι := ι)) (K : EndH)
    (hK : 0 ≤ K) {q : ℝ} (hn : ‖K‖ ≤ q) (hq : q < 1) :
    spectrum ℝ (p.blockDeficiency K) ⊆ Set.Icc (1-q) 1 := by
  have ⟨_,_,lo,hi⟩ := joint_and_block_order p K hK hn
  have hd := p.blockDeficiency_strict K hK (hn.trans_lt hq)
  intro x hx
  exact ⟨(algebraMap_le_iff_le_spectrum hd.isSelfAdjoint).mp lo x hx,
    (CFC.le_one_iff (p.blockDeficiency K) hd.isSelfAdjoint).mp hi x hx⟩

theorem blockRoot_tendsto (p : MarkedBlocks (H := H) (ι := ι)) {K : ℕ → EndH} {A : EndH}
    {q : ℝ} (hq : q < 1) (hk : ∀ n, 0 ≤ K n) (ha : 0 ≤ A)
    (hKq : ∀ n, ‖K n‖ ≤ q) (hAq : ‖A‖ ≤ q)
    (hD : Tendsto (fun n => p.blockDeficiency (K n)) atTop (𝓝 (p.blockDeficiency A))) :
    Tendsto (fun n => p.blockInverseRoot (K n)) atTop (𝓝 (p.blockInverseRoot A)) := by
  have hdp (n : ℕ) := p.blockDeficiency_strict (K n) (hk n) ((hKq n).trans_lt hq)
  have hap := p.blockDeficiency_strict A ha (hAq.trans_lt hq)
  have hs (n : ℕ) := block_spectrum_mem_interval p (K n) (hk n) (hKq n) hq
  have hsA := block_spectrum_mem_interval p A ha hAq hq
  let f (x : ℝ) := x ^ (-(1/2) : ℝ)
  have hfc : ContinuousOn f (Set.Icc (1-q) 1) := fun x hx =>
    (Real.continuousAt_rpow_const x _ (Or.inl (ne_of_gt ((sub_pos.mpr hq).trans_le
        hx.1)))).continuousWithinAt
  have h := hD.cfc isCompact_Icc f (Eventually.of_forall hs)
    (Eventually.of_forall (fun n => (hdp n).isSelfAdjoint)) hsA hap.isSelfAdjoint hfc
  have frac (n : ℕ) : p.blockInverseRoot (K n) = cfc f (p.blockDeficiency (K n)) :=
    CFC.rpow_eq_cfc_real (hdp n).nonneg
  have fracA : p.blockInverseRoot A = cfc f (p.blockDeficiency A) :=
    CFC.rpow_eq_cfc_real hap.nonneg
  simpa only [← frac, ← fracA] using h

/-- One fixed compact positive spectral interval contains all normalized
Grams whose covariance shares the original strict gap. -/
theorem normalized_order_interval (p : MarkedBlocks (H := H) (ι := ι)) (K : EndH)
    (hK : 0 ≤ K) {q : ℝ} (hn : ‖K‖ ≤ q) (hq : q < 1) :
    algebraMap ℝ EndH (1-q) ≤ p.normalizedGram K ∧
      p.normalizedGram K ≤ algebraMap ℝ EndH (1-q)⁻¹ := by
  let c := 1-q
  have hc : 0 < c := sub_pos.mpr hq
  let D := p.blockDeficiency K
  let L := p.blockInverseRoot K
  let U := jointDeficiency K
  have hD := p.blockDeficiency_strict K hK (hn.trans_lt hq)
  have hL : IsSelfAdjoint L := IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  have hDspec := block_spectrum_mem_interval p K hK hn hq
  have hcont : ContinuousOn (fun y : ℝ => y⁻¹) (spectrum ℝ D) :=
    continuousOn_inv₀.mono (fun x hx => (lt_of_lt_of_le hc (hDspec hx).1).ne')
  have hs : L*L = cfc (fun y : ℝ => y⁻¹) D := by
    change D ^ (-(1/2):ℝ) * D ^ (-(1/2):ℝ) = _
    rw [← CFC.rpow_add hD.isUnit, show -(1/2:ℝ) + -(1/2) = -1 by norm_num,
      CFC.rpow_eq_cfc_real hD.nonneg]
    simp only [Real.rpow_neg_one]
    rfl
  have hL1 : 1 ≤ L*L := by
    rw [hs]
    exact (one_le_cfc_iff _ _ hcont hD.isSelfAdjoint).mpr fun x hx =>
      (one_le_inv₀ (hc.trans_le (hDspec hx).1)).mpr (hDspec hx).2
  have hL2 : L*L ≤ algebraMap ℝ EndH c⁻¹ := by
    rw [hs]
    exact (cfc_le_algebraMap_iff _ _ _ hcont hD.isSelfAdjoint).mpr fun x hx =>
      inv_anti₀ hc (hDspec hx).1
  have ⟨ulo,uhi,_,_⟩ := joint_and_block_order p K hK hn
  have grow : algebraMap ℝ EndH c ≤ L * (algebraMap ℝ EndH c) * L := by
    have h := smul_le_smul_of_nonneg_left hL1 hc.le
    rw [Algebra.smul_def,Algebra.smul_def,mul_one] at h
    calc
      _ ≤ _ := h
      _ = _ := by rw [← mul_assoc, Algebra.commutes]
  change algebraMap ℝ EndH c ≤ L*U*L ∧ L*U*L ≤ algebraMap ℝ EndH c⁻¹
  exact ⟨grow.trans (hL.conjugate_le_conjugate ulo),
    (hL.conjugate_le_conjugate uhi).trans (by simpa only [mul_one] using hL2)⟩

theorem normalized_spectrum_interval (p : MarkedBlocks (H := H) (ι := ι)) (K : EndH)
    (hK : 0 ≤ K) {q : ℝ} (hn : ‖K‖ ≤ q) (hq : q < 1) :
    spectrum ℝ (p.normalizedGram K) ⊆ Set.Icc (1-q) (1-q)⁻¹ := by
  have hb := (p.normalizedGram_strict K hK (hn.trans_lt hq)).isSelfAdjoint
  have ⟨lo,hi⟩ := normalized_order_interval p K hK hn hq
  intro x hx
  exact ⟨(algebraMap_le_iff_le_spectrum hb).mp lo x hx,
    (le_algebraMap_iff_spectrum_le hb).mp hi x hx⟩

end C182Infinite
