/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.SsecSuperharmonic
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs
public import LeanPool.SolaUnique.Library.Common.EuclideanBalls

import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
import LeanPool.SolaUnique.Library.Potential.WolffLower.Triple
import LeanPool.SolaUnique.Library.Potential.WolffUpper.Estimate
import Mathlib.Data.EReal.Inv
import LeanPool.SolaUnique.Paper.Prelim.Potential.Conversions

/-! # Potential: Wolff -/

public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Paper

private theorem wolffPotential_eq_wolff {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (μ : Measure Q)
    (x : Q) (r : ℝ) (hr : 0 < r)
    (hB : (euclidBall (x : Fin n → ℝ) r : Set (Fin n → ℝ)) ⊆ Q) :
    wolffPotential Q p hp hpn μ x r hr hB =
      PLaplace.wolff p (by linarith) (μ.map Subtype.val) x r := by
  unfold wolffPotential PLaplace.wolff
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo 0 r))] with t ht
  change _ = (((μ.map Subtype.val) (euclidBall (x : Fin n → ℝ) t : Set (Fin n → ℝ)) /
    (ENNReal.ofReal t) ^ ((n : ℝ) - p)) ^ (1 / (p - 1))) / ENNReal.ofReal t
  rw [ENNReal.ofReal_rpow_of_pos ht.1,
    Measure.map_apply (μ := μ) measurable_subtypeVal (euclidBall (x : Fin n → ℝ)
        t).isOpen.measurableSet]

/-- `thm:potential#wolff`. One structural constant gives
both Wolff bounds for a nonnegative superharmonic function and its Riesz measure on the
triple ball. -/
theorem thm_potential.wolff (n : ℕ) (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) :
    ∃ cW : ℝ, 1 ≤ cW ∧
      ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ)) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
        (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b),
        let hbc : IsCenteredField Q p hp hpn b := ⟨ν, Λ, hb⟩
        ∀ (x₀ : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
        (hB : (euclidBall x₀ (3 * r) : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)))
        (u : (Fin n → ℝ) → EReal),
        IsSuperharmonic (euclidBall x₀ (3 * r)) p hp hpn b (IsCenteredField.mono hB hbc) u →
        (∀ x ∈ (euclidBall x₀ (3 * r) : Set (Fin n → ℝ)), 0 ≤ u x) →
        ∀ (μ : Measure (euclidBall x₀ (3 * r)))
          (hμ : Positive.IsRieszMeasure (euclidBall x₀ (3 * r)) b u μ),
          letI : IsLocallyFiniteMeasure μ := hμ.2.2.1
          let x₀' : euclidBall x₀ (3 * r) := ⟨x₀, mem_euclidBall_self x₀ (by linarith)⟩
          let W₁ := wolffPotential (euclidBall x₀ (3 * r)) p hp hpn μ x₀' r hr
            (euclidBall_mono x₀ (by linarith))
          let W₂ := wolffPotential (euclidBall x₀ (3 * r)) p hp hpn μ x₀' (2 * r) (by linarith)
            (euclidBall_mono x₀ (by linarith))
          ((cW⁻¹ : ℝ) : EReal) * (W₁ : EReal) ≤ u x₀ ∧
            u x₀ ≤ (cW : EReal) *
              ((⨅ y ∈ (euclidBall x₀ r : Set (Fin n → ℝ)), u y) + (W₂ : EReal)) := by
  by_cases h : 0 < ν ∧ 0 < Λ
  · obtain ⟨L, hL, hLower⟩ := PLaplace.exists_wolff_le_value p hp hpn ν Λ h.1 h.2
    obtain ⟨U, hU, hUpper⟩ := PLaplace.exists_value_le_inf_add_wolff p hp hpn ν Λ h.1 h.2
    let C := max L U
    have hC : 1 ≤ C := hL.trans (le_max_left _ _)
    have hCpos : 0 < C := zero_lt_one.trans_le hC
    refine ⟨C, hC, ?_⟩
    intro Q b hb hbc x r hr hBQ u hu hnonneg μ hμ
    obtain ⟨hνΛ, hstr, hmono⟩ := centered_structure hb
    have hsuper := positive_superharmonic hνΛ (structureOn_mono hstr hBQ)
      (ae_restrict_of_ae_restrict_of_subset hBQ hmono) hu
    have hlow := hLower Q b hstr hmono x r hr hBQ u μ hsuper hμ hnonneg
    have hupp := hUpper Q b hstr hmono x r hr hBQ u μ hsuper hμ hnonneg
    let : IsLocallyFiniteMeasure μ := hμ.2.2.1
    dsimp only
    have hinf : (⨅ y ∈ (euclidBall x r : Set (Fin n → ℝ)), u y) =
        (⨅ y : (euclidBall x r : Set (Fin n → ℝ)), u y) := by
      refine le_antisymm ?_ ?_
      · exact le_iInf fun y => (iInf_le _ (y : Fin n → ℝ)).trans (iInf_le _ y.property)
      · exact le_iInf fun y => le_iInf fun hy => iInf_le (fun z : (euclidBall x r : Set (Fin n →
          ℝ)) => u z) ⟨y, hy⟩
    rw [wolffPotential_eq_wolff, wolffPotential_eq_wolff, hinf]
    have hx : 0 ≤ u x := hnonneg x (mem_euclidBall_self x (by linarith))
    constructor
    · have hLC : (L : EReal) ≤ (C : EReal) := EReal.coe_le_coe_iff.mpr (le_max_left _ _)
      have hB := hlow.trans (mul_le_mul_of_nonneg_right hLC hx)
      have hinv : (0 : EReal) ≤ ((C⁻¹ : ℝ) : EReal) :=
        EReal.coe_nonneg.mpr (inv_nonneg.mpr hCpos.le)
      have hmul := mul_le_mul_of_nonneg_left hB hinv
      rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hCpos.ne', EReal.coe_one, one_mul] at hmul
      exact hmul
    · have hUC : (U : EReal) ≤ (C : EReal) := EReal.coe_le_coe_iff.mpr (le_max_right _ _)
      refine hupp.trans (mul_le_mul_of_nonneg_right hUC (add_nonneg ?_ (EReal.coe_ennreal_nonneg
          _)))
      exact le_iInf fun y => hnonneg y (euclidBall_mono x (by linarith) y.property)
  · refine ⟨1, le_rfl, ?_⟩
    intro Q b hb
    exact (h ⟨hb.2.1, zero_lt_one.trans_le hb.2.2.2.1⟩).elim

end PLaplace.Paper
