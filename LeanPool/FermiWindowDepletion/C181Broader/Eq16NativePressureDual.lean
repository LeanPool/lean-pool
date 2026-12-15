/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq16ActualNativeNegativePressureLimit
public import LeanPool.FermiWindowDepletion.C181Broader.Eq15NativeDepletionRateProperties
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! # Eq16 Native Pressure Dual -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Pointwise Topology

namespace C181Broader

/-- Subtracting the quota penalty from the true pressure is integration
of the untruncated height-minus-quota on the same depth interval. -/
theorem eq16_native_pressure_sub_quota (h : ℝ → ℝ) (hh : Antitone h)
    (x : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    eq16NativeNegativePressure h w-w * x = ∫ t in Ioc (0 : ℝ) w, h t-x := by
  have hI : IntegrableOn h (Ioc (0 : ℝ) w) volume := hh.intervalIntegrable.1
  have hX : IntegrableOn (fun _ : ℝ => x) (Ioc (0 : ℝ) w) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  rw [integral_sub hI hX, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hw, sub_zero]
  rfl

/-- Every nonnegative field gives a lower dual bound to the true clipped
rate, including fields past saturation. -/
theorem eq16_native_pressure_dual_upper (h : ℝ → ℝ) (hh : Antitone h)
    {C x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (hs : ∀ t, C ≤ t → h t = 0) :
    eq16NativeNegativePressure h w-w * x ≤ eq15NativeDepletionRate h x := by
  let W := max C w
  have hCap (t : ℝ) (ht : W ≤ t) : h t = 0 := hs t ((le_max_left C w).trans ht)
  rw [eq16_native_pressure_sub_quota h hh x hw, eq15_native_depletion_rate_restrict h hx hCap]
  have hI : IntegrableOn h (Ioc (0 : ℝ) w) volume := hh.intervalIntegrable.1
  have hX : IntegrableOn (fun _ : ℝ => x) (Ioc (0 : ℝ) w) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  calc
    _ ≤ ∫ t in Ioc (0 : ℝ) w, max (h t-x) 0 :=
      setIntegral_mono_on (hI.sub hX) (eq15_native_clip_integrable h hh x w)
        measurableSet_Ioc (fun _ _ => le_max_left _ _)
    _ ≤ _ := setIntegral_mono_set (eq15_native_clip_integrable h hh x W)
      (Eventually.of_forall fun _ => le_max_right _ _)
      (Eventually.of_forall fun _ ht => ⟨ht.1, ht.2.trans (le_max_right C w)⟩)

/-- The printed Legendre formula is attained on [0,C]. A threshold for
the decreasing profile, rather than differentiability or a saddle point,
gives the exact optimum even through jumps and flat profile regions. -/
theorem eq16_native_pressure_dual_attained (h : ℝ → ℝ) (hh : Antitone h)
    {C x : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) (hs : ∀ t, C ≤ t → h t = 0) :
    ∃ u : ℝ, u ∈ Icc 0 C ∧ eq15NativeDepletionRate h x = eq16NativeNegativePressure h u-u * x := by
  let S := {t ∈ Icc (0 : ℝ) C | h t ≤ x}
  have hCS : C ∈ S := ⟨⟨hC, le_rfl⟩, (hs C le_rfl).symm ▸ hx⟩
  have hN : S.Nonempty := ⟨C, hCS⟩
  have hB : BddBelow S := ⟨0, fun _ ht => ht.1.1⟩
  let u := sInf S
  have hu₀ : 0 ≤ u := le_csInf hN (fun _ ht => ht.1.1)
  have huC : u ≤ C := csInf_le hB hCS
  have hLo (t : ℝ) (ht : 0 < t) (htu : t < u) : x < h t := by
    by_contra! hn
    exact (not_lt_of_ge (csInf_le hB ⟨⟨ht.le, htu.le.trans huC⟩, hn⟩)) htu
  have hHi (t : ℝ) (hut : u < t) : h t ≤ x := by
    obtain ⟨r, hr, hrt⟩ := exists_lt_of_csInf_lt hN hut
    exact (hh hrt.le).trans hr.2
  refine ⟨u, ⟨hu₀, huC⟩, ?_⟩
  rw [eq16_native_pressure_sub_quota h hh x hu₀]
  unfold eq15NativeDepletionRate
  have hs' : Ioc (0 : ℝ) u ⊆ Ioi 0 := fun _ ht => ht.1
  calc
    _ = ∫ t in Ioc (0 : ℝ) u, max (h t-x) 0 := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hs'
      intro t ht
      have hut : u < t := lt_of_not_ge (fun h => ht.2 ⟨ht.1, h⟩)
      rw [max_eq_right (sub_nonpos.mpr (hHi t hut))]
    _ = _ := by
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      exact max_eq_left (sub_nonneg.mpr (hLo t ht.1 ht.2).le)

/-- The literal unbounded nonnegative-field supremum in Eq. (16), using
the attained finite threshold without adding any maximizer hypothesis. -/
theorem eq16_native_pressure_dual_isLUB (h : ℝ → ℝ) (hh : Antitone h)
    {C x : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) (hs : ∀ t, C ≤ t → h t = 0) :
    IsLUB ((fun u : ℝ => eq16NativeNegativePressure h u-u * x) '' Ici 0)
      (eq15NativeDepletionRate h x) := by
  obtain ⟨u, hu, he⟩ := eq16_native_pressure_dual_attained h hh hC hx hs
  refine ⟨?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact eq16_native_pressure_dual_upper h hh hx hv hs
  · intro z hz
    rw [he]
    exact hz ⟨u, hu.1, rfl⟩

/-- The true negative pressure is continuous on the admissible field
side, zero at zero, nonnegative and exactly capped beyond C. -/
theorem eq16_native_pressure_regular (h : ℝ → ℝ) (hh : Antitone h) {C : ℝ}
    (hs : ∀ t, C ≤ t → h t = 0) (hn : ∀ t, 0 ≤ h t) :
    ContinuousOn (eq16NativeNegativePressure h) (Ici 0) ∧
    eq16NativeNegativePressure h 0 = 0 ∧
    (∀ u, 0 ≤ eq16NativeNegativePressure h u) ∧
    ∀ u ≥ C, eq16NativeNegativePressure h u = eq16NativeNegativePressure h C := by
  refine ⟨?_, ?_, fun u => setIntegral_nonneg measurableSet_Ioc (fun t _ => hn t), ?_⟩
  · have hA : Continuous (fun u : ℝ => ∫ t in (0 : ℝ)..u, h t) :=
      intervalIntegral.continuous_primitive (fun a b => hh.intervalIntegrable (μ:=volume)
        (a:=a) (b:=b)) 0
    apply hA.continuousOn.congr
    intro u hu
    exact (intervalIntegral.integral_of_le hu).symm
  · simp [eq16NativeNegativePressure]
  · intro u hu
    unfold eq16NativeNegativePressure
    have hSub : Ioc (0 : ℝ) C ⊆ Ioc 0 u := fun _ ht => ⟨ht.1, ht.2.trans hu⟩
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hSub
    intro t ht
    apply hs
    exact le_of_not_ge (fun h => ht.2 ⟨ht.1.1, h⟩)

end C181Broader
