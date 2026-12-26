/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPFluctuations.Lattice.Dual.Support
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Direction control by supporting functionals

The supporting gap controls changes in the derivative of the norm. Strict convexity
gives uniform direction control from changes in the derivative on the circle.
-/

public section

open Set Filter
open scoped Topology

namespace FPPLattice

open CurvatureVariance

private theorem ne_zero_of_unit {e : Pt 1} (he : ‖e‖ = 1) : e ≠ 0 := by
  intro h
  simp [h] at he

private theorem norm_normalized_sub_le {x e : Pt 1} (hx : x ≠ 0) (he : ‖e‖ = 1) :
    ‖‖x‖⁻¹ • x - e‖ ≤ 2 * ‖x - e‖ := by
  have hn := norm_pos_iff.mpr hx
  have hrad : ‖‖x‖⁻¹ • x - x‖ = |‖x‖ - 1| := by
    have hr : ‖x‖⁻¹ • x - x = (‖x‖⁻¹ - 1) • x := by rw [sub_smul, one_smul]
    rw [hr]
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |‖x‖⁻¹ - 1| * ‖x‖ = |(‖x‖⁻¹ - 1) * ‖x‖| := by rw [abs_mul, abs_of_pos hn]
      _ = |‖x‖ - 1| := by rw [sub_mul, inv_mul_cancel₀ hn.ne', one_mul, abs_sub_comm]
  calc
    ‖‖x‖⁻¹ • x - e‖ ≤ ‖‖x‖⁻¹ • x - x‖ + ‖x - e‖ := by
      conv_lhs => rw [← sub_add_sub_cancel (‖x‖⁻¹ • x) x e]
      exact norm_add_le _ _
    _ ≤ 2 * ‖x - e‖ := by
      rw [hrad, ← he]
      linarith only [abs_norm_sub_norm_le x e]

private theorem ne_zero_of_mem_unit_closedBall {e x : Pt 1} (he : ‖e‖ = 1) {s : ℝ}
    (hs : s ≤ 1 / 2) (hx : x ∈ Metric.closedBall e s) : x ≠ 0 := by
  intro h
  have hdist := mem_closedBall_iff_norm.mp hx
  rw [h, zero_sub, norm_neg, he] at hdist
  linarith only [hdist, hs]

private theorem norm_fderiv_sub_le_on_closedBall (μ : PtNorm 1) {α K : ℝ} (hα : 0 ≤ α)
    (hK : 0 ≤ K)
    (hH : ∀ x y : Pt 1, ‖x‖ = 1 → ‖y‖ = 1 →
      ‖fderiv ℝ (fun z => μ.val z) x - fderiv ℝ (fun z => μ.val z) y‖ ≤ K * ‖x - y‖ ^ α)
    {e : Pt 1} (he : ‖e‖ = 1) {s : ℝ} (hs : s ≤ 1 / 2)
    {x : Pt 1} (hx : x ∈ Metric.closedBall e s) :
    ‖fderiv ℝ (fun z => μ.val z) x - fderiv ℝ (fun z => μ.val z) e‖ ≤ K * (2 * s) ^ α := by
  have hdist : ‖x - e‖ ≤ s := mem_closedBall_iff_norm.mp hx
  have hx₀ := ne_zero_of_mem_unit_closedBall he hs hx
  rw [← fderiv_smul_eq μ (inv_pos.mpr (norm_pos_iff.mpr hx₀))]
  exact (hH _ e (norm_smul_inv_norm (𝕜 := ℝ) hx₀) he).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) ((norm_normalized_sub_le hx₀ he).trans (by linarith)) hα)
      hK)

private theorem norm_le_of_apply_unit_le (A : Pt 1 →L[ℝ] ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u : Pt 1, ‖u‖ = 1 → A u ≤ B) : ‖A‖ ≤ B := by
  refine A.opNorm_le_bound' hB fun x hx => ?_
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_ne_zero_iff.mp hx)
  have hu' : ‖-u‖ = 1 := (norm_neg u).trans hu
  have hAu : ‖A u‖ ≤ B := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨neg_le.mp (by simpa only [map_neg] using h (-u) hu'), h u hu⟩
  have hx' : ‖x‖ • u = x := by simp [u, smul_smul, hx]
  calc
    ‖A x‖ = ‖x‖ * ‖A u‖ := by
      conv_lhs => rw [← hx', map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    _ ≤ B * ‖x‖ := by rw [mul_comm B]; exact mul_le_mul_of_nonneg_left hAu (norm_nonneg _)

-- Bound the error after subtracting the first-order term throughout a small ball.
private theorem norm_taylor_sub_le (μ : PtNorm 1) {α K : ℝ} (hα : 0 ≤ α)
    (hK : 0 ≤ K)
    (hd : ∀ x : Pt 1, x ≠ 0 → DifferentiableAt ℝ (fun y => μ.val y) x)
    (hH : ∀ x y : Pt 1, ‖x‖ = 1 → ‖y‖ = 1 →
      ‖fderiv ℝ (fun z => μ.val z) x - fderiv ℝ (fun z => μ.val z) y‖ ≤ K * ‖x - y‖ ^ α)
    {e : Pt 1} (he : ‖e‖ = 1) {s : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ 1 / 2)
    {z : Pt 1} (hz : z ∈ Metric.closedBall e s) :
    ‖μ.val z - μ.val e - fderiv ℝ (fun y => μ.val y) e (z - e)‖ ≤ K * (2 * s) ^ α * ‖z - e‖ := by
  let D := fderiv ℝ (fun y => μ.val y) e
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun x => μ.val x - D x) (f' := fun x => fderiv ℝ (fun y => μ.val y) x - D)
    (s := Metric.closedBall e s)
    (fun x hx =>
      ((hd x (ne_zero_of_mem_unit_closedBall he hs hx)).hasFDerivAt.sub
        D.hasFDerivAt).hasFDerivWithinAt)
    (fun _ hx => norm_fderiv_sub_le_on_closedBall μ hα hK hH he hs hx)
    (convex_closedBall e s) (Metric.mem_closedBall_self hs₀) hz
  rw [map_sub]
  rw [show μ.val z - μ.val e - (D z - D e) = (μ.val z - D z) - (μ.val e - D e) by ring]
  exact h

private theorem norm_fderiv_sub_le_of_step (μ : PtNorm 1) {α K : ℝ} (hα : 0 ≤ α)
    (hK : 0 ≤ K)
    (hd : ∀ x : Pt 1, x ≠ 0 → DifferentiableAt ℝ (fun y => μ.val y) x)
    (hH : ∀ x y : Pt 1, ‖x‖ = 1 → ‖y‖ = 1 →
      ‖fderiv ℝ (fun z => μ.val z) x - fderiv ℝ (fun z => μ.val z) y‖ ≤ K * ‖x - y‖ ^ α)
    {e e' : Pt 1} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) {s : ℝ} (hs₀ : 0 < s) (hs : s ≤ 1 / 2) :
    ‖fderiv ℝ (fun z => μ.val z) e - fderiv ℝ (fun z => μ.val z) e'‖ ≤
      (μ.val e - fderiv ℝ (fun z => μ.val z) e' e) / s + K * (2 * s) ^ α := by
  let D := fderiv ℝ (fun z => μ.val z) e
  let D' := fderiv ℝ (fun z => μ.val z) e'
  have hsupp := fderiv_apply_le_norm μ (ne_zero_of_unit he') (hd e' (ne_zero_of_unit he'))
  have hgap : 0 ≤ μ.val e - D' e := sub_nonneg.mpr (hsupp e)
  apply norm_le_of_apply_unit_le (D - D')
    (add_nonneg (div_nonneg hgap hs₀.le) (mul_nonneg hK (Real.rpow_nonneg (by positivity) _)))
  intro u hu
  let z := e - s • u
  have hze : z - e = -(s • u) := by dsimp [z]; abel
  have hzn : ‖z - e‖ = s := by rw [hze, norm_neg, norm_smul, hu, mul_one, Real.norm_of_nonneg
    hs₀.le]
  have hT := norm_taylor_sub_le μ hα hK hd hH he hs₀.le hs
    (mem_closedBall_iff_norm.mpr hzn.le)
  rw [hzn, hze, map_neg, map_smul, smul_eq_mul, Real.norm_eq_abs] at hT
  have hupper := (le_abs_self _).trans hT
  have hlower := hsupp z
  change D' (e - s • u) ≤ μ.val z at hlower
  rw [map_sub, map_smul, smul_eq_mul] at hlower
  change D u - D' u ≤ _
  refine le_of_mul_le_mul_right ?_ hs₀
  rw [add_mul, div_mul_cancel₀ _ hs₀.ne']
  change μ.val z - μ.val e - -(s * D u) ≤ _ at hupper
  linarith only [hupper, hlower]

private theorem norm_fderiv_sub_eq_zero_of_gap_eq_zero (μ : PtNorm 1) {e e' : Pt 1}
    (he : e ≠ 0) (he' : e' ≠ 0)
    (hd : ∀ x : Pt 1, x ≠ 0 → DifferentiableAt ℝ (fun y => μ.val y) x)
    (hgap : μ.val e - fderiv ℝ (fun z => μ.val z) e' e = 0) :
    ‖fderiv ℝ (fun z => μ.val z) e - fderiv ℝ (fun z => μ.val z) e'‖ = 0 := by
  let D' := fderiv ℝ (fun z => μ.val z) e'
  have hmin : IsMinOn (fun x => μ.val x - D' x) univ e := by
    intro x _
    exact hgap.trans_le (sub_nonneg.mpr (fderiv_apply_le_norm μ he' (hd e' he') x))
  have hlocal : IsLocalMin (fun x => μ.val x - D' x) e :=
    Filter.Eventually.of_forall (isMinOn_univ_iff.mp hmin)
  exact norm_eq_zero.mpr (hlocal.hasFDerivAt_eq_zero
    ((hd e he).hasFDerivAt.sub D'.hasFDerivAt))

/-- power.tex l.252 (`dual`), with exponent `α/(1+α)` (`α = 1/4` gives the source's `1/5`). -/
theorem exists_norm_fderiv_sub_le_rpow (μ : PtNorm 1) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hC1 : IsC1HolderOnCircle μ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ e e' : Pt 1, ‖e‖ = 1 → ‖e'‖ = 1 →
      ‖fderiv ℝ (fun z => μ.val z) e - fderiv ℝ (fun z => μ.val z) e'‖ ≤
        C * (μ.val e - fderiv ℝ (fun z => μ.val z) e' e) ^ (α / (1 + α)) := by
  obtain ⟨hd, K₀, hH₀⟩ := hC1
  let K := max K₀ 0
  have hK : 0 ≤ K := le_max_right _ _
  have hH (x y : Pt 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :=
    (hH₀ x y hx hy).trans (mul_le_mul_of_nonneg_right (le_max_left K₀ 0)
      (Real.rpow_nonneg (norm_nonneg (x - y)) α))
  have hden : 0 < 1 + α := by positivity
  have hγ : 0 < α / (1 + α) := div_pos hα hden
  refine ⟨2 + K + 2 * K, by positivity, ?_⟩
  intro e e' he he'
  let d := μ.val e - fderiv ℝ (fun z => μ.val z) e' e
  have hd₀ : 0 ≤ d := sub_nonneg.mpr (fderiv_apply_le_norm μ (ne_zero_of_unit he')
    (hd e' (ne_zero_of_unit he')) e)
  change _ ≤ (2 + K + 2 * K) * d ^ (α / (1 + α))
  rcases hd₀.eq_or_lt with hzero | hdpos
  · rw [norm_fderiv_sub_eq_zero_of_gap_eq_zero μ (ne_zero_of_unit he) (ne_zero_of_unit he') hd
      hzero.symm]
    positivity
  by_cases hd₁ : d ≤ 1
  · let p := d ^ (1 / (1 + α))
    let q := d ^ (α / (1 + α))
    have hp : 0 < p := Real.rpow_pos_of_pos hdpos _
    have hp₁ : p ≤ 1 := Real.rpow_le_one hd₀ hd₁ (by positivity)
    have hq : 0 ≤ q := Real.rpow_nonneg hd₀ _
    have hpα : p ^ α = q := by
      dsimp [p, q]
      rw [← Real.rpow_mul hd₀, div_mul_eq_mul_div, one_mul]
    have hpq : p * q = d := by
      dsimp [p, q]
      rw [← Real.rpow_add hdpos, ← add_div, div_self hden.ne', Real.rpow_one]
    have hEq : d / (p / 2) = 2 * q := by
      apply (div_eq_iff (by positivity : 0 < p / 2).ne').mpr
      linarith only [hpq]
    have hstep := norm_fderiv_sub_le_of_step μ hα.le hK hd hH he he'
      (s := p / 2) (by positivity) (by linarith only [hp₁])
    rw [show 2 * (p / 2) = p by ring, hpα, hEq] at hstep
    exact hstep.trans (by
      change 2 * q + K * q ≤ (2 + K + 2 * K) * q
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hq)
  · have hdiam : ‖e - e'‖ ≤ 2 := by
      calc
        ‖e - e'‖ ≤ ‖e‖ + ‖e'‖ := norm_sub_le _ _
        _ = 2 := by rw [he, he']; norm_num
    calc
      _ ≤ K * (2 : ℝ) ^ α := (hH e e' he he').trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdiam hα.le) hK)
      _ ≤ 2 * K := by
        rw [mul_comm (2 : ℝ) K]
        refine mul_le_mul_of_nonneg_left ?_ hK
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤
          2) hα₁
      _ ≤ (2 + K + 2 * K) * d ^ (α / (1 + α)) := by
        have hq := Real.one_le_rpow (le_of_not_ge hd₁) hγ.le
        exact (le_add_of_nonneg_left (by positivity : 0 ≤ 2 + K)).trans
          (le_mul_of_one_le_right (by positivity) hq)

private theorem ptNorm_pos_of_ne_zero (μ : PtNorm 1) {x : Pt 1} (hx : x ≠ 0) : 0 < μ.val x :=
  lt_of_le_of_ne (apply_nonneg μ.val x) (fun h => hx (μ.property x h.symm))

private theorem ptNorm_normalize (μ : PtNorm 1) {x : Pt 1} (hx : x ≠ 0) :
    μ.val ((μ.val x)⁻¹ • x) = 1 := by
  have hp := ptNorm_pos_of_ne_zero μ hx
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

-- A supporting functional cannot attain its unit-ball bound at an interior point.
private theorem support_lt_one_of_mem_interior (μ : PtNorm 1) (D : Pt 1 →L[ℝ] ℝ)
    (hD : ∀ x, D x ≤ μ.val x) {z : Pt 1} (hz : z ∈ interior {x : Pt 1 | μ.val x ≤ 1}) :
    D z < 1 := by
  have hzle : z ∈ {x : Pt 1 | μ.val x ≤ 1} := interior_subset hz
  refine lt_of_le_of_ne ((hD z).trans hzle) fun heq => ?_
  have hmax : IsMaxOn D {x : Pt 1 | μ.val x ≤ 1} z := by
    intro x hx
    rw [heq]
    exact (hD x).trans hx
  have hzero := (hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hz)).hasFDerivAt_eq_zero
    D.hasFDerivAt
  simp [hzero] at heq

private theorem ptNorm_add_lt_of_unit_ne (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (hd : ∀ x : Pt 1, x ≠ 0 → DifferentiableAt ℝ (fun y => μ.val y) x)
    {e e' : Pt 1} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) (hne : e ≠ e') :
    μ.val (e + e') < μ.val e + μ.val e' := by
  have he₀ := ne_zero_of_unit he
  have he'₀ := ne_zero_of_unit he'
  have hp := ptNorm_pos_of_ne_zero μ he₀
  have hp' := ptNorm_pos_of_ne_zero μ he'₀
  by_cases hsum : e + e' = 0
  · rw [hsum, map_zero]
    exact add_pos hp hp'
  refine lt_of_le_of_ne (map_add_le_add μ.val e e') fun heq => ?_
  let D := fderiv ℝ (fun z => μ.val z) (e + e')
  have hD := fderiv_apply_le_norm μ hsum (hd _ hsum)
  have hDt : D (e + e') = μ.val (e + e') := fderiv_apply_self μ hsum (hd _ hsum)
  rw [map_add, heq] at hDt
  have hDe : D e = μ.val e := (hD e).antisymm (by linarith only [hDt, hD e'])
  have hDe' : D e' = μ.val e' := (hD e').antisymm (by linarith only [hDt, hD e])
  let x := (μ.val e)⁻¹ • e
  let y := (μ.val e')⁻¹ • e'
  have hx : x ∈ {z : Pt 1 | μ.val z ≤ 1} := (ptNorm_normalize μ he₀).le
  have hy : y ∈ {z : Pt 1 | μ.val z ≤ 1} := (ptNorm_normalize μ he'₀).le
  have hxy : x ≠ y := by
    intro h
    have hn := congrArg norm h
    dsimp [x, y] at hn h
    rw [norm_smul, norm_smul, he, he', mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp), abs_of_pos (inv_pos.mpr hp')] at hn
    rw [← hn] at h
    exact hne (smul_right_injective _ (inv_pos.mpr hp).ne' h)
  have hmid := hS.openSegment_subset hx hy hxy (midpoint_mem_openSegment (𝕜 := ℝ) x y)
  have hDx : D x = 1 := by dsimp [x]; rw [map_smul, smul_eq_mul, hDe, inv_mul_cancel₀ hp.ne']
  have hDy : D y = 1 := by dsimp [y]; rw [map_smul, smul_eq_mul, hDe', inv_mul_cancel₀ hp'.ne']
  have hlt := support_lt_one_of_mem_interior μ D hD hmid
  rw [midpoint_eq_smul_add, map_smul, map_add, hDx, hDy, smul_eq_mul, invOf_eq_inv] at hlt
  norm_num at hlt

/-- power.tex l.256: by strict convexity the gradient map on the circle has a uniformly
continuous inverse on its image. -/
theorem exists_norm_sub_le_of_norm_fderiv_sub_le (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (hd : ∀ x : Pt 1, x ≠ 0 → DifferentiableAt ℝ (fun y => μ.val y) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ e e' : Pt 1, ‖e‖ = 1 → ‖e'‖ = 1 →
      ‖fderiv ℝ (fun z => μ.val z) e - fderiv ℝ (fun z => μ.val z) e'‖ ≤ η → ‖e - e'‖ ≤ ε := by
  -- Minimize the strict triangle gap over pairs separated by at least ε.
  let Q : Set (Pt 1 × Pt 1) :=
    (Metric.sphere 0 1 ×ˢ Metric.sphere 0 1) ∩ {p | ε ≤ ‖p.1 - p.2‖}
  let gap (p : Pt 1 × Pt 1) := μ.val p.1 + μ.val p.2 - μ.val (p.1 + p.2)
  have hc : IsCompact Q := ((isCompact_sphere _ _).prod (isCompact_sphere _ _)).inter_right
    (isClosed_le continuous_const ((continuous_fst.sub continuous_snd).norm))
  have hmem {p : Pt 1 × Pt 1} : p ∈ Q ↔ ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ε ≤ ‖p.1 - p.2‖ := by
    simp only [Q, mem_inter_iff, mem_prod, Metric.mem_sphere, dist_zero_right, mem_ofPred_eq,
    and_assoc]
  rcases Q.eq_empty_or_nonempty with hQ | hQ
  · refine ⟨1, one_pos, fun e e' he he' _ => le_of_not_gt fun h => ?_⟩
    have hm : (e, e') ∈ Q := hmem.mpr ⟨he, he', h.le⟩
    simp only [hQ, mem_empty_iff_false] at hm
  have hμ : Continuous (fun x => μ.val x) :=
    continuousOn_univ.mp (μ.val.convexOn.continuousOn isOpen_univ)
  have hg : Continuous gap :=
    ((hμ.comp continuous_fst).add (hμ.comp continuous_snd)).sub
      (hμ.comp (continuous_fst.add continuous_snd))
  obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn hQ hg.continuousOn
  obtain ⟨hp₁, hp₂, hp_sep⟩ := hmem.mp hp
  have hp_ne : p.1 ≠ p.2 := by
    intro h
    rw [h, sub_self, norm_zero] at hp_sep
    exact hε.not_ge hp_sep
  have hgap : 0 < gap p := sub_pos.mpr (ptNorm_add_lt_of_unit_ne μ hS hd hp₁ hp₂ hp_ne)
  refine ⟨gap p / 2, by positivity, fun e e' he he' hD => le_of_not_gt fun h => ?_⟩
  have hm : (e, e') ∈ Q := hmem.mpr ⟨he, he', h.le⟩
  have hmin' := (isMinOn_iff.mp hmin) (e, e') hm
  let D := fderiv ℝ (fun z => μ.val z) e
  let D' := fderiv ℝ (fun z => μ.val z) e'
  have he₀ := ne_zero_of_unit he
  have he'₀ := ne_zero_of_unit he'
  have hsum : D e + D e' ≤ μ.val (e + e') := by
    rw [← map_add]
    exact fderiv_apply_le_norm μ he₀ (hd _ he₀) _
  have hupper : gap (e, e') ≤ ‖D - D'‖ := by
    calc
      gap (e, e') ≤ (D' - D) e' := by
        change μ.val e + μ.val e' - μ.val (e + e') ≤ _
        rw [sub_apply, fderiv_apply_self μ he'₀ (hd _ he'₀)]
        have hDe : D e = μ.val e := fderiv_apply_self μ he₀ (hd _ he₀)
        linarith only [hsum, hDe]
      _ ≤ ‖(D' - D) e'‖ := le_abs_self _
      _ ≤ ‖D - D'‖ := by simpa only [he', mul_one, norm_sub_rev] using (D' - D).le_opNorm e'
  linarith only [hmin', hupper, hD, hgap]

/-- power.tex l.258–260: a small triangle defect forces close supporting vectors. -/
theorem exists_norm_fderiv_sub_le_triangle (μ : PtNorm 1) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hC1 : IsC1HolderOnCircle μ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ v₁ v₂ : Pt 1, v₁ ≠ 0 → v₂ ≠ 0 →
      ‖fderiv ℝ (fun z => μ.val z) v₁ - fderiv ℝ (fun z => μ.val z) v₂‖ ≤
        C * ((μ.val v₁ + μ.val (v₂ - v₁) - μ.val v₂) / ‖v₁‖) ^ (α / (1 + α)) := by
  obtain ⟨C, hC, hdual⟩ := exists_norm_fderiv_sub_le_rpow μ hα hα₁ hC1
  refine ⟨C, hC, fun v₁ v₂ hv₁ hv₂ => ?_⟩
  have h₁ := norm_pos_iff.mpr hv₁
  have h₂ := norm_pos_iff.mpr hv₂
  let D₂ := fderiv ℝ (fun z => μ.val z) v₂
  have hsupp := fderiv_apply_le_norm μ hv₂ (hC1.1 _ hv₂)
  have hself : D₂ v₂ = μ.val v₂ := fderiv_apply_self μ hv₂ (hC1.1 _ hv₂)
  have hgap : μ.val v₁ - D₂ v₁ ≤ μ.val v₁ + μ.val (v₂ - v₁) - μ.val v₂ := by
    have h := hsupp (v₂ - v₁)
    change D₂ (v₂ - v₁) ≤ _ at h
    rw [map_sub, hself] at h
    linarith only [h]
  have hdual' := hdual (‖v₁‖⁻¹ • v₁) (‖v₂‖⁻¹ • v₂)
    (norm_smul_inv_norm (𝕜 := ℝ) hv₁) (norm_smul_inv_norm (𝕜 := ℝ) hv₂)
  rw [fderiv_smul_eq μ (inv_pos.mpr h₁), fderiv_smul_eq μ (inv_pos.mpr h₂)] at hdual'
  have hbase : μ.val (‖v₁‖⁻¹ • v₁) - D₂ (‖v₁‖⁻¹ • v₁) = (μ.val v₁ - D₂ v₁) / ‖v₁‖ := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h₁), map_smul, smul_eq_mul,
      ← mul_sub, div_eq_inv_mul]
  rw [show fderiv ℝ (fun z => μ.val z) v₂ = D₂ from rfl, hbase] at hdual'
  exact hdual'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg (sub_nonneg.mpr (hsupp v₁)) h₁.le)
      (div_le_div_of_nonneg_right hgap h₁.le) (by positivity)) hC.le)

end FPPLattice

end
