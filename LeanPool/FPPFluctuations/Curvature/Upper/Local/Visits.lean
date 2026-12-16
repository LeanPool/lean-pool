/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Upper.Local.Defs
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.WalkCost
import LeanPool.FPPFluctuations.Curvature.Upper.Local.Geometry
import LeanPool.FPPFluctuations.Curvature.Upper.Local.Tail
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith

/-! Cutting a walk at a visit between its endpoint faces (pl:1052–1053). -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice MeasureTheory Set
open scoped ENNReal

theorem upper_local_shortfall_bound (μ : PtNorm 1) (σ : ℤ)
    (n t Q w p c ε H : ℝ) (o : Vertex 1) (ω : Config 1) (u v : Vertex 1)
    (h : -H ≤ upperAdaptedR σ n t (u - o) ∧ upperAdaptedR σ n t (u - o) ≤
      upperAdaptedR σ n t (v - o) ∧ upperAdaptedR σ n t (v - o) ≤ H)
    (hfin : upperLocalShortfall μ σ n t Q w p c ε H o ω < ⊤) :
    c * |upperAdaptedY σ n t w (v - o) - upperAdaptedY σ n t w (u - o)| -
      ε * (|upperAdaptedY σ n t w (u - o)| + |upperAdaptedY σ n t w (v - o)|) -
      (upperLocalShortfall μ σ n t Q w p c ε H o ω).toReal ≤
      ((passageTime ω u v : ℝ) - upperForm μ t p (point (v - u))) / Q := by
  let A (q₁ q₂ : Vertex 1) := c * |upperAdaptedY σ n t w (q₂ - o) - upperAdaptedY σ n t w (q₁ - o)|
    -
    ε * (|upperAdaptedY σ n t w (q₁ - o)| + |upperAdaptedY σ n t w (q₂ - o)|) -
    ((passageTime ω q₁ q₂ : ℝ) - upperForm μ t p (point (q₂ - q₁))) / Q
  have hle : ENNReal.ofReal (A u v) ≤ upperLocalShortfall μ σ n t Q w p c ε H o ω := by
    unfold upperLocalShortfall
    exact le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le h le_rfl))
  have hle' := ENNReal.toReal_mono hfin.ne hle
  rw [ENNReal.toReal_ofReal'] at hle'
  have hA := (le_max_left (A u v) 0).trans hle'
  dsimp only [A] at hA
  linarith only [hA]

/-- Every intervening visit of the walk is bounded in terms of its reduced cost,
its two endpoint heights, and twice the global shortfall. -/
theorem upper_local_visit_bound (μ : PtNorm 1) (σ : ℤ)
    (n t Q w p c ε H : ℝ) (o : Vertex 1) (ω : Config 1) {u q v : Vertex 1}
    (γ : (latticeGraph 1).Walk u v) (hq : q ∈ γ.support)
    (hQ : 0 < Q) (hc : 0 ≤ c)
    (hu : -H ≤ upperAdaptedR σ n t (u - o))
    (huq : upperAdaptedR σ n t (u - o) ≤ upperAdaptedR σ n t (q - o))
    (hqv : upperAdaptedR σ n t (q - o) ≤ upperAdaptedR σ n t (v - o))
    (hv : upperAdaptedR σ n t (v - o) ≤ H)
    (hfin : upperLocalShortfall μ σ n t Q w p c ε H o ω < ⊤) :
    2 * (c - ε) * |upperAdaptedY σ n t w (q - o)| ≤
      ((walkCost ω γ : ℝ) - upperForm μ t p (point (v - u))) / Q +
      (c + ε) * (|upperAdaptedY σ n t w (u - o)| + |upperAdaptedY σ n t w (v - o)|) +
      2 * (upperLocalShortfall μ σ n t Q w p c ε H o ω).toReal := by
  classical
  have he : walkCost ω (γ.takeUntil q hq) + walkCost ω (γ.dropUntil q hq) = walkCost ω γ := by
    rw [← walkCost_append, γ.take_spec hq]
  have hsum : (passageTime ω u q : ℝ) + (passageTime ω q v : ℝ) ≤ walkCost ω γ := by
    exact_mod_cast he ▸ add_le_add (passageTime_le_walkCost ω (γ.takeUntil q hq))
      (passageTime_le_walkCost ω (γ.dropUntil q hq))
  have hcost :
      ((passageTime ω u q : ℝ) - upperForm μ t p (point (q - u))) / Q +
        ((passageTime ω q v : ℝ) - upperForm μ t p (point (v - q))) / Q ≤
      ((walkCost ω γ : ℝ) - upperForm μ t p (point (v - u))) / Q := by
    simp only [← add_div, upper_local_form_sub]
    apply div_le_div_of_nonneg_right _ hQ.le
    linarith only [hsum]
  have h₁ := upper_local_shortfall_bound μ σ n t Q w p c ε H o ω u q ⟨hu, huq, hqv.trans hv⟩ hfin
  have h₂ := upper_local_shortfall_bound μ σ n t Q w p c ε H o ω q v ⟨hu.trans huq, hqv, hv⟩ hfin
  let A := upperAdaptedY σ n t w (u - o)
  let Y := upperAdaptedY σ n t w (q - o)
  let B := upperAdaptedY σ n t w (v - o)
  have hA := abs_sub (Y - A) (-A)
  have hB := abs_sub (B - Y) B
  rw [sub_neg_eq_add, sub_add_cancel, abs_neg] at hA
  rw [sub_sub_cancel_left, abs_neg] at hB
  have hA' := mul_le_mul_of_nonneg_left hA hc
  have hB' := mul_le_mul_of_nonneg_left hB hc
  linarith only [hA', hB', h₁, h₂, hcost, show
    c * (|Y - A| + |A|) = c * |Y - A| + c * |A| by ring, show
    c * (|B - Y| + |B|) = c * |B - Y| + c * |B| by ring, show
    ε * (|A| + |Y|) = ε * |A| + ε * |Y| by ring, show
    ε * (|Y| + |B|) = ε * |Y| + ε * |B| by ring, show
    (c + ε) * (|A| + |B|) = c * |A| + c * |B| + ε * |A| + ε * |B| by ring, show
    2 * (c - ε) * |Y| = 2 * (c * |Y|) - 2 * (ε * |Y|) by ring]

/-- A first-moment bound gives transverse confinement in probability for all
intervening visits with the specified endpoint and cost bounds. -/
theorem measure_upper_local_visit_gt_le (μ : PtNorm 1) (σ : ℤ)
    (n t Q w p c ε H : ℝ) (o : Vertex 1) (P : Measure (Config 1))
    {C A D J : ℝ} (hQ : 0 < Q) (hc : 0 ≤ c) (hε : 0 ≤ ε) (hgap : ε < c) (hJ : 0 < J)
    (hmoment : ∫⁻ ω, upperLocalShortfall μ σ n t Q w p c ε H o ω ∂P ≤ ENNReal.ofReal C) :
    let L := (D + 2 * (c + ε) * A + 2 * J) / (2 * (c - ε))
    P {ω | ∃ u v : Vertex 1,
      |upperAdaptedY σ n t w (u - o)| ≤ A ∧ |upperAdaptedY σ n t w (v - o)| ≤ A ∧
        ∃ (γ : (latticeGraph 1).Walk u v) (q : Vertex 1),
          q ∈ γ.support ∧ -H ≤ upperAdaptedR σ n t (u - o) ∧
          upperAdaptedR σ n t (u - o) ≤ upperAdaptedR σ n t (q - o) ∧
          upperAdaptedR σ n t (q - o) ≤ upperAdaptedR σ n t (v - o) ∧
          upperAdaptedR σ n t (v - o) ≤ H ∧
          ((walkCost ω γ : ℝ) - upperForm μ t p (point (v - u))) / Q ≤ D ∧
          L < |upperAdaptedY σ n t w (q - o)|} ≤ ENNReal.ofReal C / ENNReal.ofReal J := by
  intro L
  let U := upperLocalShortfall μ σ n t Q w p c ε H o
  have hm := measurable_upperLocalShortfall μ σ n t Q w p c ε H o
  have hmkv := meas_ge_le_lintegral_div (μ := P) hm.aemeasurable
    (ENNReal.ofReal_pos.mpr hJ).ne' ENNReal.ofReal_ne_top
  refine (measure_mono ?_).trans (hmkv.trans (ENNReal.div_le_div_right hmoment _))
  rintro ω ⟨u, v, huY, hvY, γ, q, hq, hu, huq, hqv, hv, hcost, hlarge⟩
  change ENNReal.ofReal J ≤ U ω
  by_contra! hsmall
  have hfin : U ω < ⊤ := hsmall.trans ENNReal.ofReal_lt_top
  have hUJ : (U ω).toReal ≤ J := by
    simpa only [ENNReal.toReal_ofReal hJ.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hsmall.le
  have hvisit := upper_local_visit_bound μ σ n t Q w p c ε H o ω γ hq hQ hc hu huq hqv hv hfin
  have hpositive : 0 < 2 * (c - ε) := by linarith only [hgap]
  have hlarge' := (div_lt_iff₀ hpositive).1 hlarge
  have hends := mul_le_mul_of_nonneg_left (add_le_add huY hvY) (add_nonneg hc hε)
  change 2 * (c - ε) * |upperAdaptedY σ n t w (q - o)| ≤
    ((walkCost ω γ : ℝ) - upperForm μ t p (point (v - u))) / Q +
      (c + ε) * (|upperAdaptedY σ n t w (u - o)| + |upperAdaptedY σ n t w (v - o)|) +
      2 * (U ω).toReal at hvisit
  linarith only [hvisit, hUJ, hlarge', hends, hcost, show
    (c + ε) * (A + A) = 2 * (c + ε) * A by ring]

end FPPCurvature
