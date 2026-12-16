/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Cost
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Outside

/-! Widening the tolerance keeps all old approach witnesses after the decrease (pl:3969). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem approachEvent_of_decrease_of_value_bound (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i j : ℤ)
    (f g : Fin 2 → ℤ → EReal) (ρ : ℕ) (C Hmax : ℝ) (hC : 0 ≤ C) (hH : 0 ≤ Hmax)
    (hQ : 0 ≤ scaleR μ (ρ * L) t) (hW : 0 ≤ scaleW μ (ρ * L) t)
    (ω ω' : Config 1) (hle : ω' ≤ ω)
    (hfin : ∀ J, layeredValue μ t L i j (f J) (g J) ω ≠ ⊤ ∧
      layeredValue μ t L i j (f J) (g J) ω ≠ ⊥)
    (hfin' : ∀ J, layeredValue μ t L i j (f J) (g J) ω' ≠ ⊤ ∧
      layeredValue μ t L i j (f J) (g J) ω' ≠ ⊥)
    (hdrop : ∀ J, (layeredValue μ t L i j (f J) (g J) ω).toReal ≤
      (layeredValue μ t L i j (f J) (g J) ω').toReal + (Hmax + 4 * C) * scaleR μ (ρ * L) t)
    (κ y : ℤ) (hE : ω ∈ approachEvent μ t L i j f g ρ C κ y) :
    ω' ∈ approachEvent μ t L i j f g ρ (Hmax + 10 * C) κ y := by
  let Q := scaleR μ (ρ * L) t
  let W := scaleW μ (ρ * L) t
  have hC' : C ≤ Hmax + 10 * C := by linarith
  have hQC := mul_le_mul_of_nonneg_right hC' hQ
  have hWC := mul_le_mul_of_nonneg_right hC' hW
  obtain ⟨a, b, π, hπ, hd, hw, hs⟩ := hE
  refine ⟨a, b, π, ?_, hd, ?_, ?_⟩
  · intro J
    refine ⟨(hπ J).1, (approach_pricedCost_mono hle (π J)).trans ((hπ J).2.trans ?_)⟩
    rw [← EReal.coe_toReal (hfin J).1 (hfin J).2,
      ← EReal.coe_toReal (hfin' J).1 (hfin' J).2, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    have h := hdrop J
    change _ + C * Q ≤ _ + (Hmax + 10 * C) * Q
    change _ ≤ _ + (Hmax + 4 * C) * Q at h
    nlinarith [mul_nonneg hC hQ]
  · intro J v hv hlo hhi
    exact (hw J v hv hlo hhi).trans hWC
  · intro J
    obtain ⟨ya, yb, p₁, p₂, p₃, hp, hp₁, hp₂, hp₃, hc, hconn⟩ := hs J
    refine ⟨ya, yb, p₁, p₂, p₃, hp, hp₁, hp₂, hp₃, ?_, ?_⟩
    · have hπfin := pricedCost_finite_of_le_layeredValue_add μ t L i j (f J) (g J) ω
        (π J) (hπ J).1 (C * Q) (hfin J) (hπ J).2
      obtain ⟨ha, hb⟩ := approach_witness_prices (π J) (hπ J).1 (hfin J).2 hπfin.1
      have hold := (hπ J).2
      rw [approach_pricedCost_coe (π J) ha hb, ← EReal.coe_toReal (hfin J).1 (hfin J).2,
        ← EReal.coe_add, EReal.coe_le_coe_iff, hp, reducedCost_append, reducedCost_append] at hold
      have hnew := approach_value_toReal_le (μ := μ) (t := t) (ω := ω') (π J)
        (hπ J).1 (hfin' J).2 ha hb
      rw [hp, reducedCost_append, reducedCost_append] at hnew
      have h₁ := approach_reducedCost_mono μ t (deriv (slopeCost μ) t) hle p₁
      have h₃ := approach_reducedCost_mono μ t (deriv (slopeCost μ) t) hle p₃
      have h := hdrop J
      change -(C * Q) ≤ _ at hc
      change _ ≤ _ + (Hmax + 4 * C) * Q at h
      change -((Hmax + 10 * C) * Q) ≤ _
      nlinarith [mul_nonneg hC hQ]
    · intro v l hv hl hhi hx₁ hx₂
      obtain ⟨p, q, hp, hq, hpC, hqC, hpW, hqW⟩ := hconn v l hv hl hhi hx₁ hx₂
      exact ⟨p, q, hp, hq,
        (approach_reducedCost_mono μ t _ hle p).trans (hpC.trans hQC),
        (approach_reducedCost_mono μ t _ hle q).trans (hqC.trans hQC),
        fun z hz => (hpW z hz).trans hWC, fun z hz => (hqW z hz).trans hWC⟩

end FPPCurvature
