/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Iterate.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import Mathlib.Topology.MetricSpace.Holder
import LeanPool.FPPFluctuations.Curvature.Brownian.Shape.Holder
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import LeanPool.FPPFluctuations.Curvature.Brownian.Shape.Charts
import LeanPool.FPPFluctuations.Curvature.Brownian.Shape.Schwarz
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Symm
import LeanPool.FPPFluctuations.Curvature.Profile.Compact.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Double.Finw08
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Reconstruction of the slope cost from the limiting dual curvature (pl:3316–3324). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private theorem shape_dualSecondDiff_lipschitz (μ : PtNorm 1) {s : Set ℝ} {M p q l : ℝ}
    (h : ∀ x ∈ s, ∀ y ∈ s, |dualSlopeCost μ x - dualSlopeCost μ y| ≤ M * |x - y|)
    (hp : p ∈ s) (hq : q ∈ s) (hpMinus : p - l ∈ s) (hqMinus : q - l ∈ s)
    (hpPlus : p + l ∈ s) (hqPlus : q + l ∈ s) :
    |dualSecondDiff μ p l - dualSecondDiff μ q l| ≤ 4 * M * |p - q| / l ^ 2 := by
  let f := dualSlopeCost μ
  have h₀ := h p hp q hq
  have h₁ := h (p - l) hpMinus (q - l) hqMinus
  have h₂ := h (p + l) hpPlus (q + l) hqPlus
  rw [show p - l - (q - l) = p - q by ring] at h₁
  rw [show p + l - (q + l) = p - q by ring] at h₂
  unfold dualSecondDiff
  rw [← sub_div, abs_div, abs_of_nonneg (sq_nonneg l)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg l)
  change |2 * f p - f (p - l) - f (p + l) - (2 * f q - f (q - l) - f (q + l))| ≤ _
  rw [show 2 * f p - f (p - l) - f (p + l) - (2 * f q - f (q - l) - f (q + l)) =
    2 * (f p - f q) - (f (p - l) - f (q - l)) - (f (p + l) - f (q + l)) by ring]
  have hmid : |2 * (f p - f q) - (f (p - l) - f (q - l))| ≤
      2 * (M * |p - q|) + M * |p - q| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    exact add_le_add (mul_le_mul_of_nonneg_left h₀ (by norm_num)) h₁
  exact (abs_sub _ _).trans ((add_le_add hmid h₂).trans (by ring_nf; rfl))

private theorem shape_uniformSecondDiff {μ : PtNorm 1} {s : Set ℝ} {C b δ : ℝ}
    (hb : 0 < b) (hδ : 0 < δ)
    (herr : ∀ l : ℝ, 0 < l → l ≤ δ → ∀ p ∈ s,
      |dualSecondDiff μ p l - dualCurv μ p| ≤ C * l ^ b) :
    TendstoUniformlyOn (fun l p =>
      (-dualSlopeCost μ (p + l) + -dualSlopeCost μ (p - l) - 2 * (-dualSlopeCost μ p)) /
        l ^ 2) (dualCurv μ) (𝓝[>] 0) s := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hlim : Tendsto (fun l : ℝ => C * l ^ b) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 b (Or.inr hb.le)).const_mul C
    have h' : Tendsto (fun l : ℝ => C * l ^ b) (𝓝[>] 0) (𝓝 (C * (0 : ℝ) ^ b)) :=
      h.continuousWithinAt
    simpa only [Real.zero_rpow hb.ne', mul_zero] using h'
  have hrate := (tendsto_order.mp hlim).2 ε hε
  filter_upwards [hrate, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with l hl hlpos hlsmall p hp
  have heq : (-dualSlopeCost μ (p + l) + -dualSlopeCost μ (p - l) -
      2 * (-dualSlopeCost μ p)) / l ^ 2 = dualSecondDiff μ p l := by
    unfold dualSecondDiff
    congr 1
    ring
  rw [heq, Real.dist_eq, abs_sub_comm]
  exact (herr l hlpos (le_of_lt hlsmall) p hp).trans_lt hl

private theorem shape_inverse_lipschitz {c C : ℝ} (hc : 0 < c) :
    LipschitzOnWith ⟨(c ^ 2)⁻¹, by positivity⟩ (fun x : ℝ => x⁻¹) (Icc c C) := by
  apply Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc _ _)
    (f' := fun x : ℝ => -(x ^ 2)⁻¹)
  · intro x hx
    exact (hasDerivAt_inv (hc.trans_le hx.1).ne').hasDerivWithinAt
  · intro x hx
    change ‖-(x ^ 2)⁻¹‖ ≤ (c ^ 2)⁻¹
    rw [Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity)]
    exact inv_anti₀ (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le hx.1 2)

/-- The shape theorem of j:iterate (pl:3316–3324), conditional on the published convergence
estimate for the dual second differences. -/
theorem slopeCost_contDiff_two_of_useful_of_inputs
    (h_dualSecondDiff_tendsto_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ b₀ c C l₀ : ℝ, 0 < b₀ ∧ 0 < c ∧ 0 < C ∧ 0 < l₀ ∧ ∀ t : ℝ, |t| ≤ 1 →
          c ≤ dualCurv μ (deriv (slopeCost μ) t) ∧ dualCurv μ (deriv (slopeCost μ) t) ≤ C ∧
          ∀ l : ℝ, 0 < l → l ≤ l₀ →
            |dualSecondDiff μ (deriv (slopeCost μ) t) l - dualCurv μ (deriv (slopeCost μ) t)| ≤
              C * l ^ b₀)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ContDiff ℝ 2 (slopeCost μ) ∧
    (∀ t : ℝ, |t| ≤ 1 →
      iteratedDeriv 2 (slopeCost μ) t = 1 / dualCurv μ (deriv (slopeCost μ) t)) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ t : ℝ, |t| ≤ 1 → c ≤ iteratedDeriv 2 (slopeCost μ) t ∧
        iteratedDeriv 2 (slopeCost μ) t ≤ C) ∧
      ∃ γ K : ℝ≥0, 0 < γ ∧ HolderOnWith K γ (iteratedDeriv 2 (slopeCost μ)) (Set.Icc (-1) 1) := by
  let g := slopeCost μ
  let j := deriv g
  let f := fun p => -dualSlopeCost μ p
  let A := dualCurv μ
  let J := Icc (j (-1)) (j 1)
  let J' := Icc (j (-(5 / 4))) (j (5 / 4))
  obtain ⟨hg, hj, _, _, hdouble⟩ := slopeCost_deriv_adjacent_doubling_of_useful F hU P hP μ hμ
  have hmono : StrictMonoOn j (Icc (-(5 / 4) : ℝ) (5 / 4)) := by
    intro x hx y hy hxy
    let t := (x + y) / 2
    let u := (y - x) / 2
    have htu₁ : t - u = x := by dsimp [t, u]; ring
    have htu₂ : t + u = y := by dsimp [t, u]; ring
    obtain ⟨h₁, h₂, _, _⟩ := hdouble t u (by dsimp [u]; linarith)
      (by rw [htu₁]; linarith [hx.1]) (by rw [htu₂]; linarith [hy.2])
    rw [htu₁] at h₁
    rw [htu₂] at h₂
    exact (sub_pos.mp h₁).trans (sub_pos.mp h₂)
  have hsmall : Icc (-1 : ℝ) 1 ⊆ Icc (-(5 / 4) : ℝ) (5 / 4) := fun _ hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hm₁ : -(5 / 4 : ℝ) ∈ Icc (-(5 / 4) : ℝ) (5 / 4) := by norm_num
  have hm₂ : (5 / 4 : ℝ) ∈ Icc (-(5 / 4) : ℝ) (5 / 4) := by norm_num
  have hm₃ : (-1 : ℝ) ∈ Icc (-(5 / 4) : ℝ) (5 / 4) := hsmall (by norm_num)
  have hm₄ : (1 : ℝ) ∈ Icc (-(5 / 4) : ℝ) (5 / 4) := hsmall (by norm_num)
  have hleft := hmono hm₁ hm₃ (by norm_num)
  have hright := hmono hm₄ hm₂ (by norm_num)
  have hjc : Continuous j := hj
  have hjmap : MapsTo j (Icc (-1 : ℝ) 1) J := fun _ ht =>
    ⟨hmono.monotoneOn hm₃ (hsmall ht) ht.1, hmono.monotoneOn (hsmall ht) hm₄ ht.2⟩
  have hjo : MapsTo j (Ioo (-1 : ℝ) 1) (Ioo (j (-1)) (j 1)) := fun _ ht =>
    ⟨hmono hm₃ (hsmall (Ioo_subset_Icc_self ht)) ht.1,
      hmono (hsmall (Ioo_subset_Icc_self ht)) hm₄ ht.2⟩
  have hsurj : J ⊆ j '' Icc (-1 : ℝ) 1 :=
    intermediate_value_Icc (by norm_num) hjc.continuousOn
  have hsurj' : J' ⊆ j '' Icc (-(5 / 4) : ℝ) (5 / 4) :=
    intermediate_value_Icc (by norm_num) hjc.continuousOn
  obtain ⟨κ, hκpos, hmargin⟩ := abs_deriv_slopeCost_add_lt_of_useful F hU P hP μ hμ
  have hdom (p : ℝ) (hp : p ∈ J') : |p| < μ.val (pt2 0 1) := by
    obtain ⟨t, ht, rfl⟩ := hsurj' hp
    have hκ : 0 ≤ κ := hκpos.le
    simpa only [abs_zero, add_zero] using hmargin t (abs_le.mpr ht) 0 (by simpa using hκ)
  have hdual (t : ℝ) (ht : t ∈ Icc (-(5 / 4) : ℝ) (5 / 4)) :
      HasDerivAt f t (j t) := by
    have hmem : j t ∈ J' :=
      ⟨hmono.monotoneOn hm₁ ht ht.1, hmono.monotoneOn ht hm₂ ht.2⟩
    obtain ⟨tp, hinv, _, _, hder⟩ :=
      dualSlopeCost_hasDerivAt_of_useful F hU P hP μ hμ (j t) (hdom _ hmem)
    have htp : t = tp := (hinv t).mp rfl
    simpa only [f, neg_neg, ← htp] using (HasDerivAt.fun_neg hder)
  have hJsub : J ⊆ J' := fun p hp => ⟨hleft.le.trans hp.1, hp.2.trans hright.le⟩
  have hfdiff (p : ℝ) (hp : p ∈ J') : DifferentiableAt ℝ f p := by
    obtain ⟨t, ht, rfl⟩ := hsurj' hp
    exact (hdual t ht).differentiableAt
  have hlipDual : ∀ p ∈ J', ∀ q ∈ J',
      |dualSlopeCost μ p - dualSlopeCost μ q| ≤ (5 / 4 : ℝ) * |p - q| := by
    intro p hp q hq
    have hderBound (x : ℝ) (hx : x ∈ J') : ‖deriv f x‖ ≤ 5 / 4 := by
      obtain ⟨t, ht, rfl⟩ := hsurj' hx
      rw [(hdual t ht).deriv, Real.norm_eq_abs]
      exact abs_le.mpr ht
    have hd := Convex.norm_image_sub_le_of_norm_deriv_le hfdiff hderBound (convex_Icc _ _) hq hp
    simpa only [Real.norm_eq_abs, f, neg_sub_neg, abs_sub_comm (dualSlopeCost μ q)] using hd
  obtain ⟨b, c, C, l₀, hb, hc, hC, hl₀, hrates⟩ :=
    h_dualSecondDiff_tendsto_of_useful F hU P hP μ hμ
  have hbounds (p : ℝ) (hp : p ∈ J) : c ≤ A p ∧ A p ≤ C := by
    obtain ⟨t, ht, rfl⟩ := hsurj hp
    exact ⟨(hrates t (abs_le.mpr ht)).1, (hrates t (abs_le.mpr ht)).2.1⟩
  let δ := min l₀ (min (j (-1) - j (-(5 / 4))) (j (5 / 4) - j 1))
  have hδ : 0 < δ := lt_min hl₀ (lt_min (sub_pos.mpr hleft) (sub_pos.mpr hright))
  have herr (l : ℝ) (hl : 0 < l) (hlδ : l ≤ δ) (p : ℝ) (hp : p ∈ J) :
      |dualSecondDiff μ p l - A p| ≤ C * l ^ b := by
    obtain ⟨t, ht, rfl⟩ := hsurj hp
    exact (hrates t (abs_le.mpr ht)).2.2 l hl (hlδ.trans (min_le_left _ _))
  have hshift (p : ℝ) (hp : p ∈ J) (l : ℝ) (hl : 0 < l) (hlδ : l ≤ δ) :
      p - l ∈ J' ∧ p + l ∈ J' := by
    have hl₁ := hlδ.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hl₂ := hlδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, ⟨by linarith [hp.1], by linarith [hp.2]⟩⟩
  obtain ⟨γ, K, hγ, hAholder⟩ := shape_holder_of_power_approx (A := fun l p => dualSecondDiff μ p l)
    hb hC (show (0 : ℝ) ≤ 4 * (5 / 4) by norm_num) hδ
    (fun p hp => by rw [abs_of_pos (hc.trans_le (hbounds p hp).1)]; exact (hbounds p hp).2)
    herr (fun l hl hlδ p hp q hq =>
      shape_dualSecondDiff_lipschitz μ hlipDual (hJsub hp) (hJsub hq)
        (hshift p hp l hl hlδ).1 (hshift q hq l hl hlδ).1
        (hshift p hp l hl hlδ).2 (hshift q hq l hl hlδ).2)
  have hAc : ContinuousOn A J := hAholder.continuousOn hγ
  have hu := shape_uniformSecondDiff hb hδ herr
  have hsub : Ioo (j (-1)) (j 1) ⊆ J := Ioo_subset_Icc_self
  obtain ⟨hf, hf''⟩ := contDiffOn_two_of_tendstoUniformlyOn_secondDiff
    (fun p hp => (hfdiff p (hJsub (hsub hp))).continuousAt.continuousWithinAt) (hAc.mono hsub)
    (fun p q hp hq => hu.mono fun _ hx => ⟨hp.le.trans hx.1, hx.2.trans hq.le⟩)
  let B := fun t => (A (j t))⁻¹
  have hB (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt j (B t) t := by
    have hjt := hjo ht
    have hfc := hf.contDiffAt (Ioo_mem_nhds hjt.1 hjt.2)
    have hfd := hf'' (j t) hjt
    rw [iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn hfc hjt,
      iteratedDeriv_succ (n := 1), iteratedDeriv_one] at hfd
    have hleftInv : ∀ᶠ x in 𝓝 t, deriv f (j x) = x := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx using
        (hdual x (hsmall (Ioo_subset_Icc_self hx))).deriv
    have hder : HasDerivAt (deriv f) (A (j t)) (j t) := by
      rw [← hfd]
      exact (hfc.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
    exact HasDerivAt.of_local_left_inverse hjc.continuousAt hder
      (hc.trans_le (hbounds _ (hsub hjt)).1).ne' hleftInv
  have hAMap : MapsTo A J (Icc c C) := hbounds
  have hInvLip := shape_inverse_lipschitz (C := C) hc
  have hBc : ContinuousOn B (Icc (-1 : ℝ) 1) :=
    hInvLip.continuousOn.comp (hAc.comp hjc.continuousOn hjmap) (hAMap.comp hjmap)
  obtain ⟨hgs, hformula⟩ := shape_contDiff_two_of_chart hg hjc hBc hB
    (slopeCost_neg F P hP μ hμ)
    (fun t ht => by
      simpa only [abs_of_pos ht, one_div] using
        slopeCost_eq_abs_mul_slopeCost_inv F P hP μ hμ ht.ne')
  refine ⟨hgs, fun t ht => ?_, C⁻¹, c⁻¹, by positivity, by positivity, ?_, ?_⟩
  · simpa only [B, A, j, g, one_div] using hformula (abs_le.mp ht)
  · intro t ht
    have hmem := abs_le.mp ht
    have hA := hbounds _ (hjmap hmem)
    rw [hformula hmem]
    exact ⟨inv_anti₀ (hc.trans_le hA.1) hA.2, inv_anti₀ hc hA.1⟩
  · have hJlip : LipschitzOnWith ⟨c⁻¹, by positivity⟩ j (Icc (-1 : ℝ) 1) := by
      refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc _ _)
        (f' := B) (fun t ht => ?_) (fun t ht => ?_)
      · have hd := (hgs.differentiable_deriv_two t).hasDerivAt
        have h := hformula ht
        rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one] at h
        rw [← h]
        exact hd.hasDerivWithinAt
      · have hA := (hbounds _ (hjmap ht)).1
        change |(A (j t))⁻¹| ≤ c⁻¹
        rw [abs_of_nonneg (inv_nonneg.mpr (hc.trans_le hA).le)]
        exact inv_anti₀ hc hA
    let L : ℝ≥0 := ⟨c⁻¹, by positivity⟩
    let M : ℝ≥0 := ⟨(c ^ 2)⁻¹, by positivity⟩
    have hh : HolderOnWith (M * (K * L ^ (γ : ℝ))) γ B (Icc (-1 : ℝ) 1) := by
      simpa only [M, L, B, Function.comp_def, NNReal.coe_one, NNReal.rpow_one, one_mul,
        mul_one] using
        hInvLip.holderOnWith.comp (hAholder.comp hJlip.holderOnWith hjmap)
          (hAMap.comp hjmap)
    refine ⟨γ, M * (K * L ^ (γ : ℝ)), hγ, fun x hx y hy => ?_⟩
    rw [hformula hx, hformula hy]
    exact hh x hx y hy

end FPPCurvature
