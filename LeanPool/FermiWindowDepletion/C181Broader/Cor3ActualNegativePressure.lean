/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeRoofDecompactify
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeCentering
public import LeanPool.FermiWindowDepletion.C181Broader.Eq16ActualOriginalTheorem2
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Canonical positive original negative pressure and attained depletion dual -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Pointwise Topology
namespace C181Broader

/-- The actual all-real-radius Eq. (16) pressure at negative strength u.
This uses the original angular series; there is no replacement law. -/
def cor3ActualPressure {d : ℕ} (A F : Set (PhysicalSpace d)) (u : ℝ) : ℝ :=
  limUnder atTop (fun R : ℝ ↦ -Real.log
    (eq10AngularSeries F (R • A) (Real.exp (-u * R))) / R^(d + 1))

/-- The original nonnegative decreasing profile gives strictly positive
negative pressure at every positive strength, by the genuine positive
initial height and right continuity at zero. -/
theorem cor3_native_negative_pressure_pos (h : ℝ → ℝ) (hh : Antitone h)
    (hn : ∀ t, 0 ≤ h t) (h₀ : 0 < h 0) (hR : ContinuousWithinAt h (Ici 0) 0)
    {u : ℝ} (hu : 0 < u) : 0 < eq16NativeNegativePressure h u := by
  let a := h 0 / 2
  have ha : 0 < a := half_pos h₀
  have ha' : a < h 0 := half_lt_self h₀
  have near : ∀ᶠ t : ℝ in 𝓝[Ioi (0 : ℝ)] 0, a < h t :=
    (hR.mono Ioi_subset_Ici_self).eventually (Ioi_mem_nhds ha')
  rw [eventually_nhdsWithin_iff] at near
  obtain ⟨r, hr, hnr⟩ := Metric.eventually_nhds_iff_ball.1 near
  let b := min r u / 2
  have hb : 0 < b := half_pos (lt_min hr hu)
  have br : b < r := (half_lt_self (lt_min hr hu)).trans_le (min_le_left _ _)
  have bu : b ≤ u := (half_lt_self (lt_min hr hu)).le.trans (min_le_right _ _)
  unfold eq16NativeNegativePressure
  calc
    0 < b * a := mul_pos hb ha
    _ = ∫ _ : ℝ in Ioc (0 : ℝ) b, a := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hb.le, sub_zero]
    _ ≤ ∫ t in Ioc (0 : ℝ) b, h t := by
      apply setIntegral_mono_on
        (integrableOn_const (C:=a) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
        (hh.intervalIntegrable (a:=0) (b:=b)).1 measurableSet_Ioc
      intro t ht
      have ht' : t ∈ Metric.ball (0 : ℝ) r := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact ht.2.trans_lt br
      exact (hnr t ht' ht.1).le
    _ ≤ ∫ t in Ioc (0 : ℝ) u, h t :=
      setIntegral_mono_set (hh.intervalIntegrable (a:=0) (b:=u)).1
        (Eventually.of_forall hn) (Eventually.of_forall fun _ ht ↦ ⟨ht.1, ht.2.trans bu⟩)

/-- Original angular pressure existence, positivity, finite cap, and
attained exact same-profile depletion dual. The physical compact convex
bodies with interior are the only model premises. No count realization
is needed for the deterministic angular pressure; Theorem 2 seats these
same profiles in any supplied actual ordered-determinantal count law. -/
theorem cor3_actual_pressure_and_depletion_dual {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    (cA : Convex ℝ A) (cF : Convex ℝ F)
    (iA : (interior A).Nonempty) (iF : (interior F).Nonempty) :
    let ν := volume.real A * volume.real F / (2 * Real.pi)^d
    ∃ (g : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (C : ℝ),
      0 < C ∧
      (∀ R, 1 ≤ R → IsEq14NativeFiniteProfileAt A F hA hF R (g R)) ∧
      Antitone h ∧ (∀ t, 0 ≤ h t ∧ h t ≤ 2 * ν) ∧ (∀ t, C ≤ t → h t = 0) ∧
      (∀ t, ContinuousWithinAt h (Ici t) t) ∧ h 0 = ν ∧
      Tendsto (fun R : ℝ ↦ ∫ t in Ioi (0 : ℝ), |g R t-h t|) atTop (𝓝 0) ∧
      (∀ u ≥ 0, Tendsto (fun R : ℝ ↦ -Real.log
        (eq10AngularSeries F (R • A) (Real.exp (-u * R))) / R^(d + 1))
          atTop (𝓝 (cor3ActualPressure A F u)) ∧
        cor3ActualPressure A F u = eq16NativeNegativePressure h u) ∧
      (∀ u > 0, 0 < cor3ActualPressure A F u) ∧
      (∀ x ≥ 0, IsLUB ((fun u ↦ cor3ActualPressure A F u-u * x) '' Ici 0)
        (eq15NativeDepletionRate h x)) ∧
      (∀ x ≥ 0, ∃ u ∈ Icc 0 C,
        eq15NativeDepletionRate h x = cor3ActualPressure A F u-u * x) := by
  intro ν
  obtain ⟨M, L, hM, hL, hB, hAb⟩ := eq16_compact_body_exp_bounds A F hA hF
  let C := eq10EscapeRate M L
  have hC : 0 < C := by
    unfold C eq10EscapeRate
    have hM' : 0 ≤ M := zero_le_one.trans hM
    have hLog : 0 < Real.log 16 := by exact Real.log_pos (by norm_num)
    positivity
  obtain ⟨g, h, hg, hh, hBound, hSupp, hRight, h₀, _, _, hLp⟩ :=
    eq14_actual_common_native_profile_limit_initial_height hd A F hA hF cA cF iA iF hM hL hB hAb
  have hLp₁ : Tendsto (fun R : ℝ ↦ ∫ t in Ioi (0 : ℝ), |g R t-h t|) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using hLp 1 zero_lt_one
  have hν : 0 < ν := by
    have hAv : 0 < volume.real A :=
      ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume iA).ne'
        hA.measure_lt_top.ne
    have hFv : 0 < volume.real F :=
      ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume iF).ne'
        hF.measure_lt_top.ne
    dsimp only [ν]
    positivity
  have L (u : ℝ) (hu : 0 ≤ u) := eq16_actual_native_negative_pressure_limit hd A F hA hF cA
    hM hL hB hAb g h hg hh hSupp hLp₁ u hu
  have E (u : ℝ) (hu : 0 ≤ u) : cor3ActualPressure A F u = eq16NativeNegativePressure h u :=
    (L u hu).limUnder_eq
  refine ⟨g, h, C, hC, hg, hh, hBound, hSupp, hRight, h₀, hLp₁, ?_, ?_, ?_, ?_⟩
  · intro u hu
    exact ⟨E u hu ▸ L u hu, E u hu⟩
  · intro u hu
    rw [E u hu.le]
    exact cor3_native_negative_pressure_pos h hh (fun t ↦ (hBound t).1) (h₀.symm ▸ hν) (hRight 0)
      hu
  · intro x hx
    have e : ((fun u ↦ cor3ActualPressure A F u-u * x) '' Ici 0) =
        ((fun u ↦ eq16NativeNegativePressure h u-u * x) '' Ici 0) :=
      image_congr (fun u hu ↦ congrArg (fun p ↦ p-u * x) (E u hu))
    rw [e]
    exact eq16_native_pressure_dual_isLUB h hh hC.le hx hSupp
  · intro x hx
    obtain ⟨u, hu, he⟩ := eq16_native_pressure_dual_attained h hh hC.le hx hSupp
    exact ⟨u, hu, by rw [E u hu.1]; exact he⟩

/-- Exact centered surface convergence named in terms of the native
pressure, with no supplied spectral asymptotic or positivity premise. -/
theorem cor3_actual_roof_decompactifies_centered {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A) (iA : (interior A).Nonempty)
    (hF : IsCompact F) (cF : Convex ℝ F) (iF : (interior F).Nonempty) {ρ : ℝ} (hρ : 0 < ρ)
    (insideF : Metric.closedBall (0 : PhysicalSpace d) ρ ⊆ F) {u : ℝ} (hu : 0 < u) :
    0 < cor3ActualPressure A F u ∧
      ∃ s₀ > 0,
        (∀ s ∈ Ioo 0 s₀, ∃ g, Cor3PhysicalRoof A F s u g) ∧
        (∀ g : ℝ → (Fin d → ℝ) → ℝ,
          (∀ s ∈ Ioo 0 s₀, Cor3PhysicalRoof A F s u (g s)) →
          Tendsto (fun s ↦ (2 : ℝ) * (∫ x, g s x ∂volume) / s^(d + 1))
            (𝓝[>] (0 : ℝ)) (𝓝 (cor3ActualPressure A F u))) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hL, hP, _, _⟩ :=
    cor3_actual_pressure_and_depletion_dual hd A F hA hF cA cF iA iF
  exact ⟨hP u hu, cor3_negative_roof_decompactifies_centered hd A F hA cA hF cF hρ insideF
    hu.le (by simpa only [neg_mul] using (hL u hu.le).1)⟩

/-- The canonical pressure of a recentered physical momentum body is
the pressure of the unchanged original experiment. -/
theorem cor3_actual_pressure_center_momentum {d : ℕ}
    (A F : Set (PhysicalSpace d)) (b : PhysicalSpace d) (u : ℝ) :
    cor3ActualPressure A (physicalTranslate b F) u = cor3ActualPressure A F u := by
  unfold cor3ActualPressure
  congr 1
  funext R
  simpa only [neg_mul] using cor3_actual_angular_pressure_center_momentum A F b R u

end C181Broader
