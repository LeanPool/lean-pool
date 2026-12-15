/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Walks
import LeanPool.FPPFluctuations.Curvature.Profile.Many.Cells
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The regional span bound, by cutting a confined walk at its transverse extremes. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

private theorem profileMany_reducedCost_append (μ : PtNorm 1) (t p : ℝ) (ω : Config 1)
    {x y z : Vertex 1} (q : (latticeGraph 1).Walk x y) (r : (latticeGraph 1).Walk y z) :
    reducedCost μ t p ω (q.append r) = reducedCost μ t p ω q + reducedCost μ t p ω r := by
  simp only [reducedCost, CurvatureVariance.Infra.FPP.walkCost_append, NNReal.coe_add, tangentLine,
    Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  ring

private theorem profileMany_span_attained (t : ℝ) {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) :
    ∃ u ∈ π.support, ∃ w ∈ π.support,
      |lineOffset t 0 u - lineOffset t 0 w| = transverseSpan t π := by
  let S := π.support.toFinset
  let : Nonempty S := ⟨⟨x, List.mem_toFinset.mpr π.start_mem_support⟩⟩
  obtain ⟨u, hu⟩ := exists_eq_ciSup_of_finite
    (f := fun u : S => ⨆ w : S, |lineOffset t 0 u - lineOffset t 0 w|)
  obtain ⟨w, hw⟩ := exists_eq_ciSup_of_finite
    (f := fun w : S => |lineOffset t 0 u - lineOffset t 0 w|)
  exact ⟨u, List.mem_toFinset.mp u.property, w, List.mem_toFinset.mp w.property, hw.trans hu⟩

private theorem profileMany_split_span (t : ℝ) {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) :
    ∃ (u w : Vertex 1) (q : (latticeGraph 1).Walk x u) (r : (latticeGraph 1).Walk u w)
      (p : (latticeGraph 1).Walk w y),
      q.append (r.append p) = π ∧ |lineOffset t 0 (w - u)| = transverseSpan t π := by
  obtain ⟨u, hu, w, hw, hspan⟩ := profileMany_span_attained t π
  let q := π.takeUntil u hu
  let p := π.dropUntil u hu
  have hsplit : q.append p = π := π.take_spec hu
  by_cases hwq : w ∈ q.support
  · refine ⟨w, u, q.takeUntil w hwq, q.dropUntil w hwq, p, ?_, ?_⟩
    · rw [Walk.append_assoc, q.take_spec hwq, hsplit]
    · rwa [← lineOffset_sub t 0 w u]
  · have hwp : w ∈ p.support := by
      rwa [← hsplit, Walk.mem_support_append_iff, or_iff_right hwq] at hw
    refine ⟨u, w, q, p.takeUntil w hwp, p.dropUntil w hwp, ?_, ?_⟩
    · rw [p.take_spec hwp, hsplit]
    · rwa [← lineOffset_sub t 0 u w, abs_sub_comm]

private theorem profileMany_span_cost (μ : PtNorm 1) (t p : ℝ) (ω : Config 1) {c Q A : ℝ}
    (hc : 0 ≤ c) (hQ : 0 < Q) {x y : Vertex 1} (π : (latticeGraph 1).Walk x y)
    (hcost : ∀ {u w : Vertex 1} (r : (latticeGraph 1).Walk u w), r.support ⊆ π.support →
      c * |lineOffset t 0 (w - u)| / Q - A ≤ reducedCost μ t p ω r) :
    c * transverseSpan t π / Q - 3 * A ≤ reducedCost μ t p ω π := by
  obtain ⟨u, w, q, r, p', hsplit, hspan⟩ := profileMany_split_span t π
  have houter {z : Vertex 1} : 0 ≤ c * |lineOffset t 0 z| / Q :=
    div_nonneg (mul_nonneg hc (abs_nonneg _)) hQ.le
  have hq := hcost q (hsplit ▸ q.support_subset_support_append_left (r.append p'))
  have htail : (r.append p').support ⊆ π.support :=
    hsplit ▸ q.support_subset_support_append_right (r.append p')
  have hr := hcost r (fun _ hz => htail (r.support_subset_support_append_left p' hz))
  have hp := hcost p' (fun _ hz => htail (r.support_subset_support_append_right p' hz))
  rw [hspan] at hr
  conv_rhs => rw [← hsplit, profileMany_reducedCost_append, profileMany_reducedCost_append]
  linarith only [hq, hr, hp, houter (z := u - x), houter (z := y - w)]

/-- d:region / d:span (pl:2373–2378), conditional on the all-walk estimate. -/
theorem region_reducedCost_span_of_useful_of_inputs
    (h_allwalk_reducedCost_lower_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ m : ℝ, 1 ≤ m → ∀ a b : ℝ,
      ∀ v : ℝ, 1 ≤ v →
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          a ≤ x.1 ∧ (x.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 x ∧ lineOffset t 0 x ≤ b + scaleW μ m t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * |lineOffset t 0 (y - x)| / scaleR μ m t +
            c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
            C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v))) ∧
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          a ≤ y.1 ∧ (y.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 y ∧ lineOffset t 0 y ≤ b + scaleW μ m t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * |lineOffset t 0 (y - x)| / scaleR μ m t +
            c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
            C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v))))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
      ∀ k D v : ℝ, 1 ≤ k → 1 ≤ D → 1 ≤ v → ∀ a b : ℝ,
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          (∀ z ∈ π.support, a ≤ z.1 ∧ (z.1 : ℝ) ≤ a + k * s ∧
            b ≤ lineOffset t 0 z ∧ lineOffset t 0 z ≤ b + D * k * scaleW μ s t) ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * transverseSpan t π / scaleR μ s t - C * v * k * scaleR μ s t} ≤
        ENNReal.ofReal (C * (1 + D) * k ^ 2 * Real.exp (-(c * v * k))) := by
  obtain ⟨c, C, hc, hC, hall⟩ := h_allwalk_reducedCost_lower_of_useful F hU P hP μ hμ
  refine ⟨c, 6 * C, hc, by positivity, ?_⟩
  intro t ht s hs k D v hk hD hv a b
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hk₀ : 0 ≤ k := zero_le_one.trans hk
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hvk : 1 ≤ v * k := one_le_mul_of_one_le_of_one_le hv hk
  have hq := (FPPLattice.Provider.scaleR_spec μ hs₀ t).1
  obtain ⟨E, hE, hgood⟩ := profileMany_start_grid P μ
    (a := a) (b := b) (L := k) (B := D * k) hs₀ hk₀ (mul_nonneg hD₀ hk₀) hc hC
    (fun a' b' => (hall t ht s hs a' b' (v * k) hvk).1)
  refine (measure_mono ?_).trans (hE.trans ?_)
  · rintro ω ⟨x, y, π, hconfined, hbad⟩
    by_contra hω
    let A := C * (v * k + k) * scaleR μ s t
    have hcost {u w : Vertex 1} (r : (latticeGraph 1).Walk u w) (hr : r.support ⊆ π.support) :
        c * |lineOffset t 0 (w - u)| / scaleR μ s t - A ≤
          reducedCost μ t (deriv (slopeCost μ) t) ω r := by
      obtain ⟨hu₁, hu₂, hu₃, hu₄⟩ := hconfined u (hr r.start_mem_support)
      have hw := (hconfined w (hr r.end_mem_support)).2.1
      exact hgood ω hω r hu₁ hu₂ hu₃ hu₄ k hk₀ (by linarith only [hu₁, hw])
    have hspan := profileMany_span_cost μ t _ ω hc.le hq π hcost
    have hkv : k ≤ v * k := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hv hk₀
    have hpen : 3 * A ≤ 6 * C * v * k * scaleR μ s t := by
      have hh := mul_le_mul_of_nonneg_right (show v * k + k ≤ 2 * (v * k) by linarith)
        (show 0 ≤ C * scaleR μ s t by positivity)
      dsimp [A]
      linarith only [hh]
    exact (not_lt_of_ge (le_trans (sub_le_sub_left hpen _) hspan)) hbad
  · apply ENNReal.ofReal_le_ofReal
    have hcount : (k + 1) * (D * k + 1) ≤ 2 * k * ((1 + D) * k) := by
      apply mul_le_mul (by linarith) (by linarith only [hk]) (by positivity) (by positivity)
    rw [show -(c * v * k) = -(c * (v * k)) by ring]
    have hprob := mul_le_mul_of_nonneg_right hcount
      (show 0 ≤ C * Real.exp (-(c * (v * k))) by positivity)
    have hC' : 2 * C ≤ 6 * C := by linarith
    have hprob' := mul_le_mul_of_nonneg_right hC'
      (show 0 ≤ (1 + D) * k ^ 2 * Real.exp (-(c * (v * k))) by positivity)
    linarith only [hprob, hprob']

end FPPCurvature
