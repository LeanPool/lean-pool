/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeProfileMomentSurvival
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith

/-! # Eq14 Right Antitone Profile Uniqueness -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace C181Broader

private theorem eq14_survival_forces_le (C : ℝ) (f g : ℝ → ℝ)
    (hf : Antitone f) (hg : Antitone g)
    (hs : ∀ u : ℝ, (volume.restrict (Ioc (0 : ℝ) C)) {x | u < f x} =
      (volume.restrict (Ioc (0 : ℝ) C)) {x | u < g x})
    {t : ℝ} (ht : 0 ≤ t) (htC : t < C) (hr : ContinuousWithinAt f (Ici t) t) :
    f t ≤ g t := by
  by_contra! hlt
  obtain ⟨u, hgu, huf⟩ := exists_between hlt
  obtain ⟨δ, hδ, hNear⟩ := Metric.continuousWithinAt_iff.mp hr (f t-u) (sub_pos.mpr huf)
  let s := t + min (δ / 2) ((C-t) / 2)
  have hStep : 0 < min (δ / 2) ((C-t) / 2) := lt_min (half_pos hδ) (half_pos (sub_pos.mpr htC))
  have hts : t < s := lt_add_of_pos_right t hStep
  have hsC : s ≤ C := by
    have h := min_le_right (δ / 2) ((C-t) / 2)
    dsimp only [s]
    linarith only [h, htC]
  have hsDist : dist s t < δ := by
    have h := min_le_left (δ / 2) ((C-t) / 2)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts.le)]
    dsimp only [s]
    linarith only [h, hδ]
  have hAbs : |f s-f t| < f t-u := by
    simpa only [Real.dist_eq] using hNear hts.le hsDist
  have huFs : u < f s := by
    have h := (abs_lt.mp hAbs).1
    linarith only [h]
  let Sf : Set ℝ := {x | u < f x}
  let Sg : Set ℝ := {x | u < g x}
  have hSf : MeasurableSet Sf := measurableSet_lt measurable_const hf.measurable
  have hSg : MeasurableSet Sg := measurableSet_lt measurable_const hg.measurable
  have hFSub : Ioc (0 : ℝ) s ⊆ Sf ∩ Ioc (0 : ℝ) C := fun x hx =>
    ⟨huFs.trans_le (hf hx.2), hx.1, hx.2.trans hsC⟩
  have hGSub : Sg ∩ Ioc (0 : ℝ) C ⊆ Ioc (0 : ℝ) t := by
    intro x hx
    refine ⟨hx.2.1, ?_⟩
    by_contra! htx
    have huGx : u < g x := hx.1
    exact (not_le_of_gt hgu) (huGx.le.trans (hg htx.le))
  have hE : volume (Sf ∩ Ioc (0 : ℝ) C) = volume (Sg ∩ Ioc (0 : ℝ) C) := by
    have h : (volume.restrict (Ioc (0 : ℝ) C)) Sf = (volume.restrict (Ioc (0 : ℝ) C)) Sg := hs u
    rwa [Measure.restrict_apply hSf, Measure.restrict_apply hSg] at h
  have hM : volume (Ioc (0 : ℝ) s) ≤ volume (Ioc (0 : ℝ) t) :=
    ((measure_mono hFSub).trans_eq hE).trans (measure_mono hGSub)
  rw [Real.volume_Ioc, Real.volume_Ioc, sub_zero, sub_zero] at hM
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hM
  rw [ENNReal.toReal_ofReal (ht.trans hts.le), ENNReal.toReal_ofReal ht] at hReal
  exact hts.not_ge hReal

/-- Equal survival distributions force equality of antitone right-continuous
profiles at every nonnegative depth, including the exact right value at zero.
The common cutoff fixes the large-depth tail. -/
theorem eq14_right_antitone_profile_eq_of_survival (C : ℝ) (f g : ℝ → ℝ)
    (hf : Antitone f) (hg : Antitone g)
    (hrF : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hrG : ∀ t, ContinuousWithinAt g (Ici t) t)
    (hcF : ∀ t, C ≤ t → f t = 0) (hcG : ∀ t, C ≤ t → g t = 0)
    (hs : ∀ u : ℝ, (volume.restrict (Ioc (0 : ℝ) C)) {x | u < f x} =
      (volume.restrict (Ioc (0 : ℝ) C)) {x | u < g x}) :
    ∀ t : ℝ, 0 ≤ t → f t = g t := by
  intro t ht
  by_cases hc : C ≤ t
  · rw [hcF t hc, hcG t hc]
  · have hC : t < C := lt_of_not_ge hc
    exact le_antisymm (eq14_survival_forces_le C f g hf hg hs ht hC (hrF t))
      (eq14_survival_forces_le C g f hg hf (fun u => (hs u).symm) ht hC (hrG t))

/-- Moment uniqueness in the exact Helly class. This is equality at
nonnegative depths of the chosen right-continuous profiles, stronger
than equality almost everywhere on the integration interval. -/
theorem eq14_right_antitone_profile_eq_of_moments (B C : ℝ) (f g : ℝ → ℝ)
    (hf : Antitone f) (hg : Antitone g)
    (hF : ∀ t, f t ∈ Icc (0 : ℝ) B) (hG : ∀ t, g t ∈ Icc (0 : ℝ) B)
    (hrF : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hrG : ∀ t, ContinuousWithinAt g (Ici t) t)
    (hcF : ∀ t, C ≤ t → f t = 0) (hcG : ∀ t, C ≤ t → g t = 0)
    (hMom : ∀ n : ℕ,
      (∫ t in Ioc (0 : ℝ) C, (f t)^(n + 1)) = ∫ t in Ioc (0 : ℝ) C, (g t)^(n + 1)) :
    ∀ t : ℝ, 0 ≤ t → f t = g t :=
  eq14_right_antitone_profile_eq_of_survival C f g hf hg hrF hrG hcF hcG
    (eq14_profile_equal_survival_from_moments B C f g hf hg hF hG hMom)

end C181Broader
