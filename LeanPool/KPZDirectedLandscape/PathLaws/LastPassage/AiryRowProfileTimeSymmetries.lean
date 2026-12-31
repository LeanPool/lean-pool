/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryOrderedGridReflection
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBackwardReadoutLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.WholeLineProducts
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryFiniteEvalGrid

/-! # Airy row profile time symmetries -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace PathLaws.DL

/-- The shifted ordered-grid limits identify the translated finite profile law,
using `orderedRectangleLaw_tendsto_shifted_stationarity`. -/
theorem airy_rowProfiles_shifted_grid_law {k d : ℕ}
    (P : ProbabilityMeasure (RowProfiles k)) (y : Fin d → ℝ) (hy : StrictMono y)
    (hgrid : ∀ (d : ℕ) (y : Fin d → ℝ), StrictMono y →
      let e : Fin d × Fin (k + 1) ≃ Fin (d * (k + 1)) := finProdFinEquiv
      Tendsto (orderedRectangleLaw (N := k) y
        (fun (_ : Fin d) (j : Fin (k + 1)) => j.val) (fun _ j => j.isLt))
        atTop (𝓝 (P.map (fun f a => f (e.symm a).2 (y (e.symm a).1)))))
    (z : ℝ) :
    let e : Fin d × Fin (k + 1) ≃ Fin (d * (k + 1)) := finProdFinEquiv
    P.map (fun f a => (f (e.symm a).2) (y (e.symm a).1 - z) +
      (-2 * z * y (e.symm a).1 + z ^ 2)) =
    P.map (fun f a => f (e.symm a).2 (y (e.symm a).1)) := by
  classical
  intro e
  let E : (Fin (d * (k + 1)) → ℝ) → (Fin (d * (k + 1)) → ℝ) :=
    fun v a => v a + (-2 * z * y (e.symm a).1 + z ^ 2)
  let F : RowProfiles k → Fin (d * (k + 1)) → ℝ :=
    fun f a => f (e.symm a).2 (y (e.symm a).1 - z)
  have hE : Continuous E := continuous_pi fun a => (continuous_apply a).add continuous_const
  have hF : Measurable F := .of_eval fun a =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply _)
  have hy' : StrictMono (fun i => y i - z) := fun _ _ h => sub_lt_sub_right (hy h) z
  -- Map the shifted-grid limit through the affine finite-dimensional correction.
  have h₁ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (hgrid d (fun i => y i - z) hy') hE
  -- The ordered-grid stationarity theorem supplies the original-grid limit.
  have h₂ := orderedRectangleLaw_tendsto_shifted_stationarity y hy
    (fun (_ : Fin d) (j : Fin (k + 1)) => j.val) (fun _ j => j.isLt)
    _ (hgrid d y hy) z
  have h := tendsto_nhds_unique h₁ h₂
  apply ProbabilityMeasure.toMeasure_injective
  change (P.map F).map E = P.map (fun f a => f (e.symm a).2 (y (e.symm a).1)) at h
  have hm := congrArg ProbabilityMeasure.toMeasure h
  simpa only [ProbabilityMeasure.toMeasure_map, Measure.map_map hE.measurable hF,
    Function.comp_def, E, F] using hm

/-- The reflected ordered-grid limits identify the reflected finite profile law,
using `orderedRectangleLaw_tendsto_time_reflection`. -/
theorem airy_rowProfiles_reflected_grid_law {k d : ℕ}
    (P : ProbabilityMeasure (RowProfiles k)) (y : Fin d → ℝ) (hy : StrictMono y)
    (hgrid : ∀ (d : ℕ) (y : Fin d → ℝ), StrictMono y →
      let e : Fin d × Fin (k + 1) ≃ Fin (d * (k + 1)) := finProdFinEquiv
      Tendsto (orderedRectangleLaw (N := k) y
        (fun (_ : Fin d) (j : Fin (k + 1)) => j.val) (fun _ j => j.isLt))
        atTop (𝓝 (P.map (fun f a => f (e.symm a).2 (y (e.symm a).1))))) :
    let e : Fin d × Fin (k + 1) ≃ Fin (d * (k + 1)) := finProdFinEquiv
    P.map (fun f a => (f (e.symm a).2) (-y (e.symm a).1)) =
    P.map (fun f a => f (e.symm a).2 (y (e.symm a).1)) := by
  classical
  intro e
  let E : (Fin (d * (k + 1)) → ℝ) → (Fin (d * (k + 1)) → ℝ) :=
    fun v a => v (e ((e.symm a).1.rev, (e.symm a).2))
  let F : RowProfiles k → Fin (d * (k + 1)) → ℝ :=
    fun f a => f (e.symm a).2 (-y (e.symm a).1.rev)
  have hE : Continuous E := continuous_pi fun a => continuous_apply _
  have hF : Measurable F := .of_eval fun a =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply _)
  have hy' : StrictMono (fun i : Fin d => -y i.rev) := by
    intro i j hij
    exact neg_lt_neg (hy (Fin.rev_lt_rev.mpr hij))
  -- Reindex the reflected, increasing grid back to its original clock labels.
  have h₁ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (hgrid d (fun i => -y i.rev) hy') hE
  have h₂ := orderedRectangleLaw_tendsto_time_reflection y hy
    (fun (_ : Fin d) (j : Fin (k + 1)) => j.val) (fun _ j => j.isLt)
    _ (hgrid d y hy)
  have h := tendsto_nhds_unique h₁ h₂
  change (P.map F).map E = P.map (fun f a => f (e.symm a).2 (y (e.symm a).1)) at h
  apply ProbabilityMeasure.toMeasure_injective
  have hm := congrArg ProbabilityMeasure.toMeasure h
  simpa only [ProbabilityMeasure.toMeasure_map, Measure.map_map hE.measurable hF,
    Function.comp_def, E, F, Equiv.symm_apply_apply, Fin.rev_rev] using hm

-- Joint grid evaluations determine the full finite tuple of continuous paths.
private theorem rowProfiles_map_eq_of_grid {k : ℕ} (P : ProbabilityMeasure (RowProfiles k))
    (T : RowProfiles k → RowProfiles k) (hT : Measurable T)
    (h : ∀ d (y : Fin d → ℝ), StrictMono y →
      let e : Fin d × Fin (k + 1) ≃ Fin (d * (k + 1)) := finProdFinEquiv
      P.toMeasure.map (fun f a => T f (e.symm a).2 (y (e.symm a).1)) =
      P.toMeasure.map (fun f a => f (e.symm a).2 (y (e.symm a).1))) :
    P.toMeasure.map T = P.toMeasure := by
  classical
  let b := PathLaws.WholeLine.bundleProfiles (ι := Fin (k + 1))
  let u := PathLaws.WholeLine.unbundleProfiles (ι := Fin (k + 1))
  have hb : Measurable b := PathLaws.WholeLine.continuous_bundleProfiles_provider.measurable
  have hu : Measurable u := PathLaws.WholeLine.continuous_unbundleProfiles_provider.measurable
  have heq : (P.toMeasure.map T).map b = P.toMeasure.map b := by
    apply PathLaws.eq_of_finset_eval_map_eq_on_dense _ _ Set.univ dense_univ
    intro A
    -- Select all observed times from one increasing grid, retaining repeated observations.
    let B : Finset (ℕ × ℝ) := A.image (fun a : (Set.univ : Set ℝ) => (0, (a : ℝ)))
    obtain ⟨d, r, y, i, j, hy, hselect⟩ := exists_ordered_grid_for_lineFiniteEval B
    let e : Fin d × Fin (k + 1) ≃ Fin (d * (k + 1)) := finProdFinEquiv
    let s : A → Fin d := fun a => i ⟨(0, a.val.val), Finset.mem_image.mpr ⟨a.val, a.property, rfl⟩⟩
    let R : (Fin (d * (k + 1)) → ℝ) → (A → Fin (k + 1) → ℝ) :=
      fun v a j => v (e (s a, j))
    have hR : Measurable R := .of_eval fun _ => .of_eval fun _ => measurable_pi_apply _
    have hE : Measurable (fun f : RowProfiles k => fun a => f (e.symm a).2 (y (e.symm a).1)) :=
      .of_eval fun a => (ContinuousMap.measurable_eval _).comp (measurable_pi_apply _)
    -- Project the rectangular law to the chosen time and row coordinates.
    have hh := congrArg (fun μ => μ.map R) (h d y hy)
    change (P.toMeasure.map ((fun f a => f (e.symm a).2 (y (e.symm a).1)) ∘ T)).map R =
      (P.toMeasure.map (fun f a => f (e.symm a).2 (y (e.symm a).1))).map R at hh
    rw [Measure.map_map hR (hE.comp hT), Measure.map_map hR hE] at hh
    have hsel (a : A) : y (s a) = a.val.val := (hselect _).1
    have hv : Measurable (fun f : C(ℝ, Fin (k + 1) → ℝ) => fun a : A => f a.val.val) :=
      .of_eval fun a => ContinuousMap.measurable_eval _
    rw [Measure.map_map hv hb, Measure.map_map (hv.comp hb) hT,
      Measure.map_map hv hb]
    change P.toMeasure.map (fun f (a : A) j => T f j a.val.val) =
      P.toMeasure.map (fun f (a : A) j => f j a.val.val)
    simpa only [Function.comp_def, R, e, Equiv.symm_apply_apply, hsel,
      b, PathLaws.WholeLine.bundleProfiles] using hh
  -- The measurable inverse recovers the original tuple law.
  have hh := congrArg (fun μ => μ.map u) heq
  rw [Measure.map_map hu hb, Measure.map_map hu hb] at hh
  have hid : u ∘ b = (id : RowProfiles k → RowProfiles k) := by
    funext f
    exact (ContinuousMap.piEquiv ℝ (fun _ : Fin (k + 1) => ℝ)).symm_apply_apply f
  simpa only [hid, Measure.map_id] using hh

/-- The ordered-grid limits give the reflection and parabolic shift laws used
in DOV `L:reverseW`, via `orderedRectangleLaw_tendsto_time_reflection` and
`orderedRectangleLaw_tendsto_shifted_stationarity`. -/
theorem airy_rowProfiles_time_symmetries_of_ordered_grid_limits {k : ℕ}
    (P : ProbabilityMeasure (RowProfiles k))
    (hgrid : ∀ (d : ℕ) (y : Fin d → ℝ), StrictMono y →
      let e : Fin d × Fin (k + 1) ≃ Fin (d * (k + 1)) := finProdFinEquiv
      Tendsto
        (orderedRectangleLaw (N := k) y
          (fun (_ : Fin d) (j : Fin (k + 1)) => j.val)
          (fun _ j => j.isLt))
        atTop (𝓝 (P.map (fun f a => f (e.symm a).2 (y (e.symm a).1))))) :
    (Measure.map (fun f : RowProfiles k => fun i =>
      (f i).comp ⟨fun t => -t, continuous_neg⟩) P.toMeasure = P.toMeasure) ∧
    ∀ z : ℝ, Measure.map (fun f : RowProfiles k => fun i =>
      (f i).comp ⟨fun t => t - z, continuous_id.sub continuous_const⟩ +
        ⟨fun t => -2 * z * t + z ^ 2, by fun_prop⟩)
      P.toMeasure = P.toMeasure := by
  constructor
  · let T : RowProfiles k → RowProfiles k := fun f i =>
      (f i).comp ⟨fun t => -t, continuous_neg⟩
    have hT : Measurable T := (continuous_pi fun i =>
      (ContinuousMap.continuous_precomp (⟨fun t : ℝ => -t, continuous_neg⟩ : C(ℝ, ℝ))).comp
        (continuous_apply i)).measurable
    apply rowProfiles_map_eq_of_grid P T hT
    intro d y hy
    have h := congrArg ProbabilityMeasure.toMeasure (airy_rowProfiles_reflected_grid_law P y hy
      hgrid)
    simpa only [ProbabilityMeasure.toMeasure_map, T, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      using h
  · intro z
    let T : RowProfiles k → RowProfiles k := fun f i =>
      (f i).comp ⟨fun t => t - z, continuous_id.sub continuous_const⟩ +
        ⟨fun t => -2 * z * t + z ^ 2, by fun_prop⟩
    have hT : Measurable T := by
      apply Continuous.measurable
      apply continuous_pi
      intro i
      exact ((ContinuousMap.continuous_precomp
        (⟨fun t : ℝ => t - z, continuous_id.sub continuous_const⟩ : C(ℝ, ℝ))).comp
        (continuous_apply i)).add continuous_const
    apply rowProfiles_map_eq_of_grid P T hT
    intro d y hy
    have h := congrArg ProbabilityMeasure.toMeasure (airy_rowProfiles_shifted_grid_law P y hy hgrid
      z)
    simpa only [ProbabilityMeasure.toMeasure_map, T, add_apply,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk] using h

end PathLaws.DL
