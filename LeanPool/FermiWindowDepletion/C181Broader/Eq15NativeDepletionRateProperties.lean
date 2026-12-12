/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq15NativeProfileClipLimit
import all LeanPool.FermiWindowDepletion.C181Broader.Eq15NativeProfileClipLimit
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith

/-! # Eq15 Native Depletion Rate Properties -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace C181Broader

/-- The exact rate integral has no contribution beyond the true profile
ceiling C, when the quota fraction is nonnegative. -/
theorem eq15_native_depletion_rate_restrict (h : ℝ → ℝ) {C x : ℝ} (hx : 0 ≤ x)
    (hs : ∀ t, C ≤ t → h t = 0) :
    eq15NativeDepletionRate h x = ∫ t in Ioc (0 : ℝ) C, max (h t-x) 0 := by
  unfold eq15NativeDepletionRate
  have hsub : Ioc (0 : ℝ) C ⊆ Ioi 0 := fun _ hx => hx.1
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub
  intro t ht
  have hCt : C ≤ t := le_of_not_ge (fun h => ht.2 ⟨ht.1, h⟩)
  rw [hs t hCt, zero_sub, max_eq_right (neg_nonpos.mpr hx)]

/-- At each quota, the clipped profile is integrable on every finite
physical depth interval, even when the profile has jumps. -/
theorem eq15_native_clip_integrable (h : ℝ → ℝ) (hh : Antitone h) (x C : ℝ) :
    IntegrableOn (fun t => max (h t-x) 0) (Ioc (0 : ℝ) C) volume :=
  (show Antitone (fun t => max (h t-x) 0) from fun _ _ hle =>
    max_le_max (sub_le_sub_right (hh hle) _) le_rfl).intervalIntegrable.1

/-- The original clipped-profile rate is continuous, convex and
decreasing on its nonnegative quota domain. The continuity follows
with a quantitative true cutoff-length Lipschitz bound. -/
theorem eq15_native_rate_regular (h : ℝ → ℝ) (hh : Antitone h) {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ t, C ≤ t → h t = 0) :
    LipschitzOnWith ⟨C, hC⟩ (eq15NativeDepletionRate h) (Ici 0) ∧
    ConvexOn ℝ (Ici 0) (eq15NativeDepletionRate h) ∧
    AntitoneOn (eq15NativeDepletionRate h) (Ici 0) := by
  let ρ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) C)
  let : IsFiniteMeasure ρ :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hM : ρ.real univ = C := by
    change (volume.restrict (Ioc (0 : ℝ) C)).real univ = C
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hC, sub_zero]
  let f (x t : ℝ) := max (h t-x) 0
  have hI (x : ℝ) : Integrable (f x) ρ := eq15_native_clip_integrable h hh x C
  have hr (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) :
      eq15NativeDepletionRate h x = ∫ t, f x t ∂ρ := eq15_native_depletion_rate_restrict h hx hs
  refine ⟨?_, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [hr x hx, hr y hy]
    simp only [Real.dist_eq]
    rw [← integral_sub (hI x) (hI y)]
    conv_lhs => rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∫ t, ‖f x t-f y t‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, |x-y| ∂ρ := by
        apply integral_mono ((hI x).sub (hI y)).norm (integrable_const _)
        intro t
        change ‖f x t-f y t‖ ≤ _
        rw [Real.norm_eq_abs]
        simpa only [f, sub_self, abs_zero, zero_add] using eq15_native_clipping_point (h t) (h t)
          x y
      _ = _ := by rw [integral_const, smul_eq_mul, hM]; rfl
  · refine ⟨convex_Ici 0, ?_⟩
    intro x hx y hy a b ha hb hab
    have hxy : a * x + b * y ∈ Ici (0 : ℝ) :=
      add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    simp only [smul_eq_mul]
    rw [hr _ hxy, hr x hx, hr y hy,
      ← integral_const_mul a, ← integral_const_mul b,
      ← integral_add ((hI x).const_mul a) ((hI y).const_mul b)]
    apply integral_mono (hI (a * x + b * y)) (((hI x).const_mul a).add ((hI y).const_mul b))
    intro t
    change max (h t-(a * x + b * y)) 0 ≤ a * f x t + b * f y t
    apply max_le
    · have h₁ := mul_le_mul_of_nonneg_left (le_max_left (h t-x) (0 : ℝ)) ha
      have h₂ := mul_le_mul_of_nonneg_left (le_max_left (h t-y) (0 : ℝ)) hb
      change a * (h t-x) ≤ a * f x t at h₁
      change b * (h t-y) ≤ b * f y t at h₂
      nlinarith only [h₁, h₂, congrArg (fun k : ℝ => k * h t) hab]
    · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
  · intro x hx y hy hxy
    rw [hr x hx, hr y hy]
    exact integral_mono (hI y) (hI x) (fun t =>
      max_le_max (sub_le_sub_left hxy (h t)) le_rfl)

/-- Strict positivity below the true mean follows from the verified
right endpoint height, not from a fixed-cutoff count or from excess rates. -/
theorem eq15_native_rate_positive_below_height (h : ℝ → ℝ) (hh : Antitone h)
    {C x : ℝ} (hx : 0 ≤ x) (hxh : x < h 0) (hRight : ContinuousWithinAt h (Ici 0) 0)
    (hs : ∀ t, C ≤ t → h t = 0) : 0 < eq15NativeDepletionRate h x := by
  let a := (x + h 0) / 2
  have hax : x < a := by dsimp [a]; linarith
  have ha : a < h 0 := by dsimp [a]; linarith
  have hC : 0 < C := by
    by_contra! hn
    have hZ := hs 0 hn
    linarith only [hxh, hx, hZ]
  have hEv : ∀ᶠ t : ℝ in 𝓝[Ioi (0 : ℝ)] 0, a < h t :=
    (hRight.mono Ioi_subset_Ici_self).eventually (Ioi_mem_nhds ha)
  rw [eventually_nhdsWithin_iff] at hEv
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 hEv
  let s := min r C / 2
  have hs₀ : 0 < s := half_pos (lt_min hr hC)
  have hsC : s ≤ C := (half_lt_self (lt_min hr hC)).le.trans (min_le_right _ _)
  have hsr : s < r := (half_lt_self (lt_min hr hC)).trans_le (min_le_left _ _)
  have hA (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) s) : a-x ≤ max (h t-x) 0 := by
    have hb : t ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_lt hsr
    exact (sub_le_sub_right (hB t hb ht.1).le _).trans (le_max_left _ _)
  rw [eq15_native_depletion_rate_restrict h hx hs]
  calc
    0 < s * (a-x) := mul_pos hs₀ (sub_pos.mpr hax)
    _ = ∫ _ : ℝ in Ioc (0 : ℝ) s, (a-x) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hs₀.le, sub_zero]
    _ ≤ ∫ t in Ioc (0 : ℝ) s, max (h t-x) 0 :=
      setIntegral_mono_on (integrableOn_const
        (μ:=volume) (s:=Ioc (0 : ℝ) s) (C:=a-x) (by rw [Real.volume_Ioc]; exact
          ENNReal.ofReal_ne_top))
        (eq15_native_clip_integrable h hh x s) measurableSet_Ioc hA
    _ ≤ _ := setIntegral_mono_set (eq15_native_clip_integrable h hh x C)
      (Eventually.of_forall fun _ => le_max_right _ _)
      (Eventually.of_forall fun _ ht => ⟨ht.1, ht.2.trans hsC⟩)

/-- Zero quota reads the first profile moment; quota at the true initial
height has zero action. -/
theorem eq15_native_rate_endpoints (h : ℝ → ℝ) (hh : Antitone h) (hn : ∀ t, 0 ≤ h t) :
    eq15NativeDepletionRate h 0 = (∫ t in Ioi (0 : ℝ), h t) ∧
    eq15NativeDepletionRate h (h 0) = 0 := by
  unfold eq15NativeDepletionRate
  constructor
  · exact integral_congr_ae (Eventually.of_forall fun t => by
      change max (h t-0) 0 = h t
      rw [sub_zero, max_eq_left (hn t)])
  · calc
      _ = ∫ _ : ℝ in Ioi (0 : ℝ), (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        exact max_eq_right (sub_nonpos.mpr (hh (le_of_lt ht)))
      _ = _ := integral_zero _ _

end C181Broader
