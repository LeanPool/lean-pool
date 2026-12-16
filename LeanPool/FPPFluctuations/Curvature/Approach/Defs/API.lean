/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Cost identities, finite prices, and monotonicity of the radius tests. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP

theorem reducedCost_append (μ : PtNorm 1) (t p : ℝ) (ω : Config 1) {u v w : Vertex 1}
    (π₁ : (latticeGraph 1).Walk u v) (π₂ : (latticeGraph 1).Walk v w) :
    reducedCost μ t p ω (π₁.append π₂) = reducedCost μ t p ω π₁ + reducedCost μ t p ω π₂ := by
  simp only [reducedCost, walkCost_append, NNReal.coe_add, tangentLine,
    Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  ring

/-- (AUD-P3 P17) On a problem with finite value the finiteness guard of a near-optimal layered walk
is automatic. -/
theorem pricedCost_finite_of_le_layeredValue_add (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ)
    (f g : ℤ → EReal) (ω : Config 1) {a b : ℤ}
    (π : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L i₁ b)) (hπ : IsLayeredWalk L i₀ i₁ π)
    (s : ℝ) (hfin : layeredValue μ t L i₀ i₁ f g ω ≠ ⊤ ∧ layeredValue μ t L i₀ i₁ f g ω ≠ ⊥)
    (hle : pricedCost μ t L i₀ i₁ f g ω π ≤ layeredValue μ t L i₀ i₁ f g ω + (s : EReal)) :
    pricedCost μ t L i₀ i₁ f g ω π ≠ ⊤ ∧ pricedCost μ t L i₀ i₁ f g ω π ≠ ⊥ := by
  have hv : layeredValue μ t L i₀ i₁ f g ω ≤ pricedCost μ t L i₀ i₁ f g ω π := by
    unfold layeredValue
    exact iInf_le_of_le a (iInf_le_of_le b (iInf_le_of_le π (iInf_le _ hπ)))
  exact ⟨ne_of_lt (hle.trans_lt (EReal.add_lt_top hfin.1 (EReal.coe_ne_top s))),
    fun hb => hfin.2 (le_bot_iff.mp (hb ▸ hv))⟩

private theorem approach_scaleR_nonneg (μ : PtNorm 1) (s t : ℝ) : 0 ≤ scaleR μ s t :=
  Real.sSup_nonneg fun _ hr => hr.1.le

/-- (AUD-P3 P32) The walks of (o:walks) shrink when the slack and the range shrink. -/
theorem isPassTestWalk_of_le (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ) (f g : ℤ → EReal)
    {σ σ' D₀ D₀' : ℝ} (hσ : σ' ≤ σ) (hD : D₀' ≤ D₀) (T₀ ρ : ℕ) (o : Vertex 1) (ω : Config 1)
    {a b : ℤ} (π : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L i₁ b))
    (hπ : IsPassTestWalk μ t L i₀ i₁ f g σ' D₀' T₀ ρ o ω π) :
    IsPassTestWalk μ t L i₀ i₁ f g σ D₀ T₀ ρ o ω π := by
  obtain ⟨hl, ht, hb, hs, hw⟩ := hπ
  refine ⟨hl, ht, hb, hs.trans ?_, fun v hv hd => (hw v hv hd).trans ?_⟩
  · exact add_le_add_right (EReal.coe_le_coe_iff.mpr
      (mul_le_mul_of_nonneg_right hσ (approach_scaleR_nonneg _ _ _))) _
  · exact mul_le_mul_of_nonneg_right hD (sq_nonneg _)

/-- (AUD-P3 P32) The diameter test at slack `σ`, range `D₀`, tolerance `τ` implies it at any smaller
slack and range and larger tolerance (`scaleR, scaleW ≥ 0`). -/
theorem radiusDiameter_of_le (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ) (f g : Fin 2 → ℤ → EReal)
    {σ σ' D₀ D₀' τ τ' : ℝ} (hσ : σ' ≤ σ) (hD : D₀' ≤ D₀) (hτ : τ ≤ τ') (T₀ ρ : ℕ) (o : Vertex 1)
    (ω : Config 1) (h : RadiusDiameter μ t L i₀ i₁ f g σ D₀ τ T₀ ρ o ω) :
    RadiusDiameter μ t L i₀ i₁ f g σ' D₀' τ' T₀ ρ o ω := by
  intro J a b a' b' π π' hp hp' k hk₀ hk₁ hk
  exact (h J a b a' b' π π'
    (isPassTestWalk_of_le μ t L i₀ i₁ (f J) (g J) hσ hD T₀ ρ o ω π hp)
    (isPassTestWalk_of_le μ t L i₀ i₁ (f J) (g J) hσ hD T₀ ρ o ω π' hp') k hk₀ hk₁ hk).trans
      (mul_le_mul_of_nonneg_right hτ (sq_nonneg _))

/-- (AUD-P3 P32) The shared-edge test is monotone in the same way. -/
theorem radiusSharesEdges_of_le (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ) (f g : Fin 2 → ℤ → EReal)
    {σ σ' D₀ D₀' τ τ' : ℝ} (hσ : σ' ≤ σ) (hD : D₀' ≤ D₀) (hτ : τ ≤ τ') (T₀ ρ : ℕ) (o : Vertex 1)
    (ω : Config 1) (h : RadiusSharesEdges μ t L i₀ i₁ f g σ D₀ τ T₀ ρ o ω) :
    RadiusSharesEdges μ t L i₀ i₁ f g σ' D₀' τ' T₀ ρ o ω := by
  intro J a b a' b' π π' hp hp' κ₀ κ₁ h₀ h₁ hlen
  exact h J a b a' b' π π'
    (isPassTestWalk_of_le μ t L i₀ i₁ (f J) (g J) hσ hD T₀ ρ o ω π hp)
    (isPassTestWalk_of_le μ t L i₀ i₁ (f J) (g J) hσ hD T₀ ρ o ω π' hp') κ₀ κ₁ h₀ h₁
      ((mul_le_mul_of_nonneg_right hτ (by positivity)).trans hlen)

/-- (AUD-P3 P32) The radius of exponent `j` (l:radii, `radiiExps`) in layers is `ρ = 2^j`, and
`r = ρ L = 2^j L` in the units of `radiiExps`. -/
theorem natCast_two_pow_mul (j L : ℕ) : (((2 ^ j : ℕ) : ℝ) * (L : ℝ)) = (2 : ℝ) ^ j * L := by
  push_cast
  rfl

/-- (AUD-P3 P32) The initial prices of a G1a problem are never `⊥`. -/
theorem problemInitPrice_ne_bot (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (J : Fin 2) (y : ℤ) :
    problemInitPrice μ t pr J y ≠ ⊥ := by
  unfold problemInitPrice
  split_ifs
  · exact EReal.coe_ne_bot _
  · exact top_ne_bot

end FPPCurvature
