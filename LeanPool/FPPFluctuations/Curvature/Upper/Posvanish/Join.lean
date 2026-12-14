/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Defs
public import LeanPool.FPPFluctuations.Lattice.ScCell.Defs
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Kernel
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Minimum
import LeanPool.FPPFluctuations.Lattice.ScCell.Estimate
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Gluing free connectors to a minimizing adapted strip crossing. -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice MeasureTheory Set
open scoped ENNReal

theorem upper_posvanish_form_eq_linear (μ : PtNorm 1) (t p : ℝ) (u : Vertex 1) :
    upperForm μ t p (point u) = scLinear μ t p u := by
  change (slopeCost μ t - t * p) * (u.1 : ℝ) + p * (u.2 0 : ℝ) = _
  unfold scLinear
  ring

theorem upper_posvanish_join (μ : PtNorm 1) (σ : ℤ) (hσ : |σ| ≤ 1) (t p Q : ℝ)
    (hQ : 0 < Q) (N : ℕ) (hN : 2 ≤ N) (ω : Config 1) (o r : Vertex 1) (i k : ℤ)
    (a b pen U : ℝ)
    (hL : (passageTime ω 0 (o + corVtx σ 0 i) : ℝ) -
        scLinear μ t p (o + corVtx σ 0 i) ≤ a * Q)
    (hR : (passageTime ω (o + corVtx σ N k) r : ℝ) -
        scLinear μ t p (r - (o + corVtx σ N k)) ≤ b * Q)
    (hU : upperStripKernel μ σ t p Q 0 N (translate o ω) i k + (pen : EReal) ≤ (U : EReal)) :
    ((passageTime ω 0 r : ℝ) - scLinear μ t p r) / Q ≤ a + b + U - pen := by
  rw [upper_tight_kernel_eq μ σ hσ t p Q N hN, ← EReal.coe_add, EReal.coe_le_coe_iff,
    upper_posvanish_form_eq_linear] at hU
  have hm := upper_tight_free_le_corTime σ N (translate o ω) (corVtx σ 0 i) (corVtx σ N k)
  have hfin := corTime_lt_top hσ (by exact_mod_cast hN : (0 : ℤ) + 2 ≤ (N : ℤ)) (translate o ω)
    (u := corVtx σ 0 i) (v := corVtx σ N k)
    (by simp [corInStrip]) (by simp [corInStrip])
  have hm' := ENNReal.toReal_mono hfin.ne hm
  rw [passageTime_translate, ENNReal.coe_toReal, add_comm _ o, add_comm _ o] at hm'
  have hc : ((passageTime ω (o + corVtx σ 0 i) (o + corVtx σ N k) : ℝ) -
       scLinear μ t p (corVtx σ N k - corVtx σ 0 i)) ≤ (U - pen) * Q := by
    refine (sub_le_sub_right hm' _).trans ((div_le_iff₀ hQ).mp ?_)
    linarith only [hU]
  have ht (u v w : Vertex 1) : (passageTime ω u w : ℝ) ≤
      (passageTime ω u v : ℝ) + (passageTime ω v w : ℝ) := by
    exact_mod_cast passageTime_triangle ω u v w
  rw [scCell_linear_sub] at hc hR
  have hlin (v z : Vertex 1) :
      scLinear μ t p (o + v) - scLinear μ t p (o + z) =
      scLinear μ t p v - scLinear μ t p z := by
    rw [← scCell_linear_sub, ← scCell_linear_sub, add_sub_add_left_eq_sub]
  rw [← hlin] at hc
  apply (div_le_iff₀ hQ).mpr
  linarith only [hL, hR, hc, ht 0 (o + corVtx σ 0 i) r,
    ht (o + corVtx σ 0 i) (o + corVtx σ N k) r,
    show (a + b + U - pen) * Q = a * Q + b * Q + (U - pen) * Q by ring]

private theorem upper_posvanish_finite_band (w : ℝ) (hw : 0 < w) (a R : ℝ) :
    {i : ℤ | |((i : ℝ) - a) / w| ≤ R}.Finite := by
  obtain ⟨l, hl⟩ := exists_int_gt (|a| + R * w)
  refine (finite_Icc (-l) l).subset ?_
  intro i hi
  change |((i : ℝ) - a) / w| ≤ R at hi
  rw [abs_div, abs_of_pos hw, div_le_iff₀ hw] at hi
  have hb := abs_add_le ((i : ℝ) - a) a
  rw [sub_add_cancel] at hb
  have he : |(i : ℝ)| ≤ l := hb.trans (by
    simpa only [add_comm] using (add_le_add_right hi |a|).trans hl.le)
  have h := abs_le.mp he
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private theorem upper_posvanish_exists_grid_minimum (w : ℝ) (hw : 0 < w) (v J : ℝ)
    (f : ℤ → ℤ → ℝ)
    (h : ∀ i k : ℤ, (|(i : ℝ) / w| + |((k : ℝ) - v) / w|) / 4 - J ≤ f i k) :
    ∃ i k, ∀ i' k', f i k ≤ f i' k' := by
  let S := {q : ℤ × ℤ | f q.1 q.2 ≤ f 0 0}
  let R := 4 * (f 0 0 + J)
  have hS : S.Finite := by
    refine ((upper_posvanish_finite_band w hw 0 R).prod (upper_posvanish_finite_band w hw v
      R)).subset ?_
    rintro ⟨i, k⟩ (hik : f i k ≤ f 0 0)
    have hsum : |(i : ℝ) / w| + |((k : ℝ) - v) / w| ≤ R := by
      dsimp only [R]
      linarith only [h i k, hik]
    exact ⟨by simpa only [mem_ofPred_eq, sub_zero] using
      (le_add_of_nonneg_right (abs_nonneg (((k : ℝ) - v) / w))).trans hsum,
      (le_add_of_nonneg_left (abs_nonneg ((i : ℝ) / w))).trans hsum⟩
  obtain ⟨⟨i, k⟩, hik, hmin⟩ := S.exists_min_image (fun q => f q.1 q.2) hS ⟨(0, 0), show f 0 0 ≤
    f 0 0 from le_rfl⟩
  refine ⟨i, k, fun i' k' => ?_⟩
  by_cases hp : (i', k') ∈ S
  · exact hmin (i', k') hp
  · exact (show f i k ≤ f 0 0 from hik).trans (le_of_not_ge hp)

theorem upper_posvanish_attains (μ : PtNorm 1) (σ : ℤ) (hσ : |σ| ≤ 1) (t p Q w : ℝ)
    (hW : 0 < w / (1 + (σ : ℝ) * t)) (N : ℕ) (hN : 2 ≤ N) (ω : Config 1)
    (φ ψ : ℝ → ℝ) (hφ : ∀ s, |s| / 2 ≤ φ s) (hψ : ∀ s, |s| / 2 ≤ ψ s) (J : ℝ)
    (hJ : ∀ i k : ℤ, ((-J - (|(i : ℝ) / (w / (1 + σ * t))| +
        |((k : ℝ) - t * N / (1 + σ * t)) / (w / (1 + σ * t))|) / 4 : ℝ) : EReal) ≤
      upperStripKernel μ σ t p Q 0 N ω i k) :
    ∃ i k : ℤ, upperStripKernel μ σ t p Q 0 N ω i k +
      ((φ ((i : ℝ) / (w / (1 + σ * t))) +
        ψ (((k : ℝ) - t * N / (1 + σ * t)) / (w / (1 + σ * t))) : ℝ) : EReal) =
      upperPenalized μ σ t p Q w 0 N φ ψ ω 0 0 := by
  let W := w / (1 + (σ : ℝ) * t)
  let v := t * N / (1 + (σ : ℝ) * t)
  let R (i k : ℤ) := ((corTime σ 0 N ω (corVtx σ 0 i) (corVtx σ N k)).toReal -
      upperForm μ t p (point (corVtx σ N k - corVtx σ 0 i))) / Q
  let f (i k : ℤ) := R i k + (φ ((i : ℝ) / W) + ψ (((k : ℝ) - v) / W))
  have he (i k : ℤ) : upperStripKernel μ σ t p Q 0 N ω i k = (R i k : EReal) :=
    upper_tight_kernel_eq μ σ hσ t p Q N hN ω i k
  obtain ⟨i, k, hk⟩ := upper_posvanish_exists_grid_minimum W hW v J f (fun i k => by
    have hh := hJ i k
    rw [he, EReal.coe_le_coe_iff] at hh
    change -J - (|(i : ℝ) / W| + |((k : ℝ) - v) / W|) / 4 ≤ R i k at hh
    dsimp only [f]
    linarith only [hh, hφ ((i : ℝ) / W), hψ (((k : ℝ) - v) / W)])
  refine ⟨i, k, ?_⟩
  simp only [upperPenalized, sub_zero, he, ← EReal.coe_add]
  exact le_antisymm (le_iInf₂ fun i' k' => EReal.coe_le_coe_iff.mpr (hk i' k'))
    (iInf₂_le (f := fun i k => (f i k : EReal)) i k)

end FPPCurvature
