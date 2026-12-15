/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeProfileHelly
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

/-! # Eq14 Native Profile Helly Moments -/

public section
noncomputable section
open Set Filter MeasureTheory Function
open scoped ENNReal Topology

namespace C181Broader

/-- Lebesgue-a.e. Helly convergence on the exact fixed depth interval;
only the countable set of discontinuities can be lost. -/
theorem eq14_antitone_subsequence_ae_of_continuity (C : ℝ) (f : ℕ → ℝ → ℝ) (h : ℝ → ℝ)
    (ha : Antitone h)
    (hPoint : ∀ t, ContinuousAt h t → Tendsto (fun j : ℕ => f j t) atTop (𝓝 (h t))) :
    ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) C)), Tendsto (fun j : ℕ => f j t) atTop (𝓝 (h t)) := by
  filter_upwards [ha.countable_not_continuousAt.ae_notMem (volume.restrict (Ioc (0 : ℝ) C))] with t
    ht
  change ¬ ¬ ContinuousAt h t at ht
  exact hPoint t (not_not.mp ht)

/-- Helly subsequential convergence of the exact positive power moments,
and of the finite-p discrepancy integrals on the same Lebesgue interval. -/
theorem eq14_profile_helly_moments_and_Lp (B C : ℝ) (f : ℕ → ℝ → ℝ)
    (hB : ∀ j t, f j t ∈ Icc (0 : ℝ) B) (hf : ∀ j, Antitone (f j))
    (hCut : ∀ j t, C ≤ t → f j t = 0) :
    ∃ (h : ℝ → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Antitone h ∧ (∀ t, h t ∈ Icc (0 : ℝ) B) ∧
      (∀ t, C ≤ t → h t = 0) ∧ (∀ t, ContinuousWithinAt h (Ici t) t) ∧
      (∀ t : ℝ, ContinuousAt h t → Tendsto (fun j : ℕ => f (φ j) t) atTop (𝓝 (h t))) ∧
      (∀ k : ℕ, Tendsto (fun j : ℕ => ∫ t in Ioc (0 : ℝ) C, (f (φ j) t)^k)
          atTop (𝓝 (∫ t in Ioc (0 : ℝ) C, (h t)^k))) ∧
      ∀ p : ℝ, 0 < p →
        Tendsto (fun j : ℕ => ∫ t in Ioc (0 : ℝ) C, |f (φ j) t - h t|^p) atTop (𝓝 0) := by
  obtain ⟨h, φ, hφ, ha, hb, hcut, hr, hPoint⟩ := eq14_native_profile_helly_subsequence B C f hB
    hf hCut
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) C)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact
    ENNReal.ofReal_ne_top)
  have hAE := eq14_antitone_subsequence_ae_of_continuity C (fun j => f (φ j)) h ha hPoint
  refine ⟨h, φ, hφ, ha, hb, hcut, hr, hPoint, ?_, ?_⟩
  · intro k
    exact tendsto_integral_of_dominated_convergence (μ := μ) (fun _ : ℝ => B^k)
      (fun j => ((hf (φ j)).measurable.pow_const k).aestronglyMeasurable)
      (integrable_const _)
      (fun j => Eventually.of_forall fun t => by
        have ht := hB (φ j) t
        rw [Real.norm_of_nonneg (pow_nonneg ht.1 k)]
        exact pow_le_pow_left₀ ht.1 ht.2 k)
      (hAE.mono fun _ ht => ht.pow k)
  · intro p hp
    have hMeas : Measurable (fun x : ℝ => x^p) := (Real.continuous_rpow_const hp.le).measurable
    have hLip : Tendsto (fun j : ℕ => ∫ t, |f (φ j) t - h t|^p ∂μ)
        atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ : ℝ => B^p)
        (fun j => (hMeas.comp (continuous_abs.measurable.comp ((hf (φ j)).measurable.sub
          ha.measurable))).aestronglyMeasurable)
        (integrable_const _)
        (fun j => Eventually.of_forall fun t => by
          have hJ := hB (φ j) t
          have ht := hb t
          have hAbs : |f (φ j) t - h t| ≤ B := by
            rw [abs_le]
            exact ⟨by linarith only [hJ.1, ht.2], by linarith only [hJ.2, ht.1]⟩
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact Real.rpow_le_rpow (abs_nonneg _) hAbs hp.le)
        (hAE.mono fun t ht => by
          have hz : Tendsto (fun j : ℕ => f (φ j) t - h t) atTop (𝓝 0) := by
            simpa only [sub_self] using ht.sub_const (h t)
          have hzabs : Tendsto (fun j : ℕ => |f (φ j) t - h t|) atTop (𝓝 0) := by
            simpa only [abs_zero] using hz.abs
          have hc : Tendsto (fun x : ℝ => x^p) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ)^p)) :=
            (Real.continuous_rpow_const hp.le).tendsto (0 : ℝ)
          rw [Real.zero_rpow hp.ne'] at hc
          change Tendsto ((fun x : ℝ => x^p) ∘ (fun j : ℕ => |f (φ j) t - h t|)) atTop (𝓝 0)
          exact hc.comp hzabs)
    simpa only [integral_zero] using hLip

end C181Broader
