/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.PastBurke
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.BrownianTools.RescaleBrownianPath
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.DriftedLawsAux

/-! # Scaling of the queueing maps and of DZ's tuple (scaling part of memo nodes SH8, B10)

For `λ, c > 0` let `S f (x) = c f(λ x)` (`PathLaws.rescaleBrownianPath λ c`). The future supremum,
the queueing maps `D`, `R`, the iterated and multiclass maps and the reflections all commute with
`S` (SS23b Lemma 3.6(iii), deterministic part). With Brownian scaling this gives: if `c² λ = 1`,
the image of the law of DZ's tuple with slopes `a` under `S` is the law of DZ's tuple with slopes
`c λ a` (same diffusion coefficient). -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace KPZIdentification.StationaryHorizon

open PathLaws (rescaleBrownianPath)

variable {lam c : ℝ}

theorem rescale_apply (f : C(ℝ, ℝ)) (x : ℝ) : rescaleBrownianPath lam c f x = c * f (lam * x) :=
  rfl

theorem rescale_sub (f g : C(ℝ, ℝ)) :
    rescaleBrownianPath lam c f - rescaleBrownianPath lam c g = rescaleBrownianPath lam c (f - g)
      := by
  ext x; simp only [ContinuousMap.sub_apply, rescale_apply]; ring

theorem rescale_zero : rescaleBrownianPath lam c 0 = 0 := by
  ext x; simp [rescale_apply]

theorem futureDecay_rescale (hl : 0 < lam) (hc : 0 < c) {g : C(ℝ, ℝ)} (hg : FutureDecay g) :
    FutureDecay (rescaleBrownianPath lam c g) := by
  unfold FutureDecay at *
  change Tendsto (fun x => c * g (lam * x)) atTop atBot
  exact (tendsto_const_mul_atBot_of_pos hc).2
    (hg.comp (tendsto_id.const_mul_atTop hl))

theorem fsup_rescale (hl : 0 < lam) (hc : 0 < c) {g : C(ℝ, ℝ)} (hg : FutureDecay g) :
    fsup (rescaleBrownianPath lam c g) = rescaleBrownianPath lam c (fsup g) := by
  have hg' := futureDecay_rescale hl hc hg
  ext t
  obtain ⟨s, hts, hs⟩ := exists_fsup_eq hg (lam * t)
  rw [rescale_apply]
  refine fsup_eq_of hg' (fun x hx => ?_) (s / lam) ?_ ?_
  · rw [rescale_apply]
    exact mul_le_mul_of_nonneg_left (le_fsup hg (mul_le_mul_of_nonneg_left hx hl.le)) hc.le
  · rw [le_div_iff₀ hl, mul_comm]; exact hts
  · rw [rescale_apply, mul_div_cancel₀ _ hl.ne', hs]

theorem queueD_rescale (hl : 0 < lam) (hc : 0 < c) {Z B : C(ℝ, ℝ)} (h : FutureDecay (B - Z)) :
    queueD (rescaleBrownianPath lam c Z) (rescaleBrownianPath lam c B) =
      rescaleBrownianPath lam c (queueD Z B) := by
  ext x
  simp only [queueD_apply, rescale_sub, fsup_rescale hl hc h, rescale_apply, mul_zero]
  ring

theorem hasSlope_rescale (hl : 0 < lam) {f : C(ℝ, ℝ)} {a : ℝ} (hf : HasSlope f a) (c : ℝ) :
    HasSlope (rescaleBrownianPath lam c f) (c * lam * a) := by
  unfold HasSlope at *
  have h := (hf.comp (tendsto_id.const_mul_atTop hl)).const_mul (c * lam)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply, id, rescale_apply]
  field_simp

theorem iterD_rescale (hl : 0 < lam) (hc : 0 < c) {Z : ℕ → C(ℝ, ℝ)} {l : ℕ → ℝ} {n : ℕ}
    (h : SlopesUpTo Z l n) :
    iterD n (fun j => rescaleBrownianPath lam c (Z j)) = rescaleBrownianPath lam c (iterD n Z) := by
  induction n generalizing Z l with
  | zero => rfl
  | succ n ih =>
    rw [iterD_succ, iterD_succ]
    have h1 := ih h.shift
    change queueD (iterD n fun j => rescaleBrownianPath lam c (seqShift Z j)) _ = _
    rw [h1, queueD_rescale hl hc ((hasSlope_iterD h.shift).futureDecay_sub (h.1 0 (by omega))
      (h.lt (by omega) le_rfl))]

theorem multiclassMap_rescale (hl : 0 < lam) (hc : 0 < c) {k : ℕ} {Z : Fin k → C(ℝ, ℝ)}
    {a : Fin k → ℝ} (ha : StrictMono a) (hZ : ∀ i, HasSlope (Z i) (a i)) :
    multiclassMap k (fun j => rescaleBrownianPath lam c (Z j)) =
      fun i => rescaleBrownianPath lam c (multiclassMap k Z i) := by
  funext i
  have hext : extSeq (fun j => rescaleBrownianPath lam c (Z j)) =
      fun j => rescaleBrownianPath lam c (extSeq Z j) := by
    funext j
    by_cases hj : j < k
    · rw [extSeq_of_lt _ hj, extSeq_of_lt _ hj]
    · simp [extSeq, hj, rescale_zero]
  simp only [multiclassMap, hext]
  exact iterD_rescale hl hc (slopesUpTo_extSeq ha hZ i)

theorem reflectCenter_rescale (f : C(ℝ, ℝ)) :
    reflectCenter (rescaleBrownianPath lam c f) = rescaleBrownianPath lam c (reflectCenter f) := by
  ext x; simp only [reflectCenter_apply, rescale_apply, mul_zero, mul_neg]; ring

theorem reflectPath_rescale (f : C(ℝ, ℝ)) :
    reflectPath (rescaleBrownianPath lam c f) = rescaleBrownianPath lam c (reflectPath f) := by
  ext x; simp only [reflectPath_apply, rescale_apply, mul_neg]

theorem measurable_rescale (lam c : ℝ) : Measurable (rescaleBrownianPath lam c) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    (ContinuousMap.measurable_eval (lam * t)).const_mul c

/-- Brownian scaling: if `c² λ = 1`, `S` maps `bmLaw v m` to `bmLaw v (c λ m)`. -/
theorem map_rescale_bmLaw {v : ℝ≥0} (hv : 0 < v) (hl : 0 < lam) (hc : 0 < c)
    (h1 : c ^ 2 * lam = 1) (m : ℝ) :
    (bmLaw v m).map (rescaleBrownianPath lam c) = bmLaw v (c * lam * m) := by
  have h := PathLaws.is_two_sided_brownian_with_drift_rescale_provider (bmLaw v m) id v m
    (isBM_id_bmLaw hv) lam c hl.ne' hc.ne'
  rw [abs_of_pos hl, h1, one_mul] at h
  exact ((isBM_iff_map_eq hv).1 h).2

/-- **Scaling of DZ's tuple** (SS23b Lemma 3.6(iii) for DZ (16)): if `c² λ = 1`, the image of the
law of DZ's tuple with slopes `a` under `S` is the law with slopes `c λ a`. -/
theorem horizonLaw_rescale {v : ℝ≥0} (hv : 0 < v) (hl : 0 < lam) (hc : 0 < c)
    (h1 : c ^ 2 * lam = 1) {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) :
    (horizonLaw v a).map (fun R i => rescaleBrownianPath lam c (R i)) =
      horizonLaw v (fun i => c * lam * a i) := by
  have hcl : 0 < c * lam := mul_pos hc hl
  have ha' : StrictMono (fun i => c * lam * a i) := fun i j hij => mul_lt_mul_of_pos_left (ha hij)
    hcl
  have hS : Measurable (fun (R : Fin k → C(ℝ, ℝ)) i => rescaleBrownianPath lam c (R i)) :=
    measurable_pi_iff.2 fun i => (measurable_rescale lam c).comp (measurable_pi_apply i)
  rw [horizonLaw, horizonLaw, map_dzHorizon hv ha, map_dzHorizon hv ha', mcLaw, mcLaw,
    Measure.map_map hS measurable_reflectCenter_pi,
    Measure.map_map (hS.comp measurable_reflectCenter_pi) (measurable_multiclassMap k),
    Measure.map_map measurable_reflectCenter_pi (measurable_multiclassMap k)]
  have hpi : (Measure.pi fun i => bmLaw v (c * lam * a i)) =
      (Measure.pi fun i => bmLaw v (a i)).map (fun Z i => rescaleBrownianPath lam c (Z i)) := by
    rw [Measure.pi_map_pi (fun _ => (measurable_rescale lam c).aemeasurable)]
    simp only [map_rescale_bmLaw hv hl hc h1]
  rw [hpi, Measure.map_map (measurable_reflectCenter_pi.comp (measurable_multiclassMap k)) hS]
  refine Measure.map_congr ?_
  filter_upwards [ae_pi_hasSlope hv a] with Z hZ
  funext i
  simp only [Function.comp_apply, multiclassMap_rescale hl hc ha hZ, reflectCenter_rescale]

end KPZIdentification.StationaryHorizon
