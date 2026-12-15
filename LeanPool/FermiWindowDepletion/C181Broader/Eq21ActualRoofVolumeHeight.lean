/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq21ActualClosedRoofGeometry
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Eq21 Actual Roof Volume Height -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Pointwise

namespace C181Broader

/-- The actual horizontal section of the native closed roof at a fixed
physical height. -/
@[expose] def eq21ActualRoofSlice {d : ℕ} (K : Set ((Fin d → ℝ) × ℝ)) (t : ℝ) :
    Set (Fin d → ℝ) := (fun q => (q, t)) ⁻¹' K

/-- Every point on the base floor and every summit in the convex roof
span a cone contained in the very same roof. In particular, its precise
horizontal homothetic sections lie in the matching height slices. -/
theorem eq21_actual_roof_cone_slice {d : ℕ} (F : Set (Fin d → ℝ))
    (K : Set ((Fin d → ℝ) × ℝ)) (hK : Convex ℝ K)
    (hBase : F ×ˢ ({0} : Set ℝ) ⊆ K) (p : Fin d → ℝ)
    {H z : ℝ} (hH : 0 < H) (hp : (p, H) ∈ K) (hz : z ∈ Icc 0 H) :
    ((z / H) • p) +ᵥ ((1-z / H) • F) ⊆ eq21ActualRoofSlice K z := by
  let a := z / H
  have ha : 0 ≤ a := div_nonneg hz.1 hH.le
  have ha₁ : a ≤ 1 := (div_le_one hH).2 hz.2
  have haz : a * H = z := div_mul_cancel₀ z hH.ne'
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hf : (x, (0 : ℝ)) ∈ K := hBase ⟨hx, rfl⟩
  have hseg := hK hp hf ha (sub_nonneg.mpr ha₁) (add_sub_cancel _ _)
  change ((a • p + (1-a) • x), z) ∈ K
  have hh : a • (p, H) + (1-a) • (x, (0 : ℝ)) = (a • p + (1-a) • x, z) := by
    apply Prod.ext
    · rfl
    · change a * H + (1-a) * 0 = z
      rw [mul_zero, add_zero, haz]
  exact hh ▸ hseg

private theorem eq21_cone_slice_haar {d : ℕ} (F : Set (Fin d → ℝ))
    (p : Fin d → ℝ) {a : ℝ} (ha : a ≤ 1) :
    volume ((a • p) +ᵥ ((1-a) • F)) = ENNReal.ofReal ((1-a)^d) * volume F := by
  rw [measure_vadd, Measure.addHaar_smul_of_nonneg volume (sub_nonneg.mpr ha),
    Module.finrank_pi, Fintype.card_fin]

private theorem eq21_integral_linear_cone_profile (d : ℕ) {H : ℝ} (hH : 0 < H) :
    (∫ z in Ioc (0 : ℝ) H, (1-z / H)^d) = H / ((d : ℝ) + 1) := by
  rw [← intervalIntegral.integral_of_le hH.le]
  rw [intervalIntegral.integral_comp_sub_div (fun x : ℝ => x^d) hH.ne' 1,
    div_self hH.ne', zero_div, sub_self, sub_zero, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero d), sub_zero, smul_eq_mul, mul_one_div]

/-- Appendix A.4 quantitative cone bound, using the original product
Haar volume on (Fin d → ℝ)×ℝ and the whole exact zero-height floor. -/
theorem eq21_actual_roof_volume_ge_cone {d : ℕ} (F : Set (Fin d → ℝ))
    (hF : IsCompact F) (K : Set ((Fin d → ℝ) × ℝ))
    (hKc : IsCompact K) (hK : Convex ℝ K) (hBase : F ×ˢ ({0} : Set ℝ) ⊆ K)
    (p : Fin d → ℝ) {H : ℝ} (hH : 0 < H) (hp : (p, H) ∈ K) :
    H * volume.real F / ((d : ℝ) + 1) ≤ volume.real K := by
  let V := volume.real F
  let f := fun z : ℝ => (1-z / H)^d * V
  have hV : 0 ≤ V := measureReal_nonneg
  have hNN : ∀ᵐ z ∂(volume.restrict (Ioc (0 : ℝ) H)), 0 ≤ f z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr ((div_le_one hH).2 hz.2)) _) hV
  have hInt : IntegrableOn f (Ioc (0 : ℝ) H) volume := by
    have hC : Continuous f := by dsimp only [f]; fun_prop
    exact hC.intervalIntegrable 0 H |>.1
  have hEval : (∫ z in Ioc (0 : ℝ) H, f z) = H * V / ((d : ℝ) + 1) := by
    unfold f
    rw [integral_mul_const, eq21_integral_linear_cone_profile d hH]
    ring
  have hPoint : ∀ᵐ z ∂(volume.restrict (Ioc (0 : ℝ) H)),
      ENNReal.ofReal (f z) ≤ volume (eq21ActualRoofSlice K z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have hA : z / H ≤ 1 := (div_le_one hH).2 hz.2
    have hVol := eq21_cone_slice_haar F p hA
    have hSub := eq21_actual_roof_cone_slice F K hK hBase p hH hp (show z ∈ Icc 0 H from
      ⟨hz.1.le, hz.2⟩)
    change ENNReal.ofReal ((1-z / H)^d * V) ≤ _
    rw [ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hA) _), show ENNReal.ofReal V = volume F
      from ENNReal.ofReal_toReal hF.measure_lt_top.ne, ← hVol]
    exact measure_mono hSub
  have hVolK : (∫⁻ z : ℝ, volume (eq21ActualRoofSlice K z)) = volume K := by
    change (∫⁻ z : ℝ, (volume : Measure (Fin d → ℝ)) ((fun x => (x, z)) ⁻¹' K)) =
      (volume : Measure (Fin d → ℝ)).prod volume K
    exact (Measure.prod_apply_symm hKc.measurableSet).symm
  have hBound : ENNReal.ofReal (H * V / ((d : ℝ) + 1)) ≤ volume K := calc
    _ = ∫⁻ z in Ioc (0 : ℝ) H, ENNReal.ofReal (f z) := by
      rw [← hEval, ofReal_integral_eq_lintegral_ofReal hInt hNN]
    _ ≤ ∫⁻ z in Ioc (0 : ℝ) H, volume (eq21ActualRoofSlice K z) := lintegral_mono_ae hPoint
    _ ≤ ∫⁻ z : ℝ, volume (eq21ActualRoofSlice K z) := setLIntegral_le_lintegral _ _
    _ = _ := hVolK
  have hTo := ENNReal.toReal_mono hKc.measure_lt_top.ne hBound
  have hPos : 0 ≤ H * V / ((d : ℝ) + 1) := div_nonneg (mul_nonneg hH.le hV) (by positivity)
  rw [ENNReal.toReal_ofReal hPos] at hTo
  exact hTo

/-- Uniform height bound from the volume budget, valid at every point of
the compact native roof and not just at a selected maximal one. -/
theorem eq21_actual_roof_height_of_volume {d : ℕ} (F : Set (Fin d → ℝ))
    (hF : IsCompact F) (hV : 0 < volume.real F) (K : Set ((Fin d → ℝ) × ℝ))
    (hKc : IsCompact K) (hK : Convex ℝ K) (hBase : F ×ˢ ({0} : Set ℝ) ⊆ K)
    (q : (Fin d → ℝ) × ℝ) (hq : q ∈ K) :
    q.2 ≤ ((d : ℝ) + 1) * volume.real K / volume.real F := by
  by_cases hp : 0 < q.2
  · have h := eq21_actual_roof_volume_ge_cone F hF K hKc hK hBase q.1 hp hq
    apply (le_div_iff₀ hV).2
    have hd : 0 < (d : ℝ) + 1 := by positivity
    have h' := (div_le_iff₀ hd).1 h
    simpa only [mul_comm (volume.real K) ((d : ℝ) + 1)] using h'
  · exact (le_of_not_gt hp).trans (div_nonneg (mul_nonneg (by positivity) measureReal_nonneg)
    hV.le)

end C181Broader
