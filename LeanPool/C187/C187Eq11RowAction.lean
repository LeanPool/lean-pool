/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187Eq11ConfigurationEnvelope
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuous, square-integrable representatives of the literal oscillator
kernel acting on a measurable forcing controlled by the absolute pair field. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace C187.PassB

variable {N M : ℕ}
local notation "X" => Configuration N M
local notation "I" => (Fin (N + M) × Fin 2)

theorem continuous_centerConfigurationDensity (s : ℝ) :
    Continuous (centerConfigurationDensity (N := N) (M := M) s) := by
  change Continuous (fun x : X => @centerConfigurationDensity N M s x)
  simp only [centerConfigurationDensity_eq_product]
  apply continuous_finsetProd
  intro i _
  have hg : Continuous (gaussianPDFReal 0 s.toNNReal) := by
    unfold gaussianPDFReal
    fun_prop
  exact hg.comp (PiLp.continuous_apply 2 _ i)

theorem centerConfigurationDensity_memLp_two {s : ℝ} (hs : 0 < s) :
    MemLp (centerConfigurationDensity (N := N) (M := M) s) 2 volume := by
  apply (memLp_two_iff_integrable_sq
    (continuous_centerConfigurationDensity (N := N) (M := M) s).aestronglyMeasurable).mpr
  let g := gaussianPDFReal 0 s.toNNReal
  have hg : Integrable (fun z : ℝ => g z ^ 2) := by
    let C := (Real.sqrt (2 * Real.pi * s))⁻¹
    have h := (integrable_exp_neg_mul_sq (b := s⁻¹) (by positivity)).const_mul (C ^ 2)
    convert h using 1
    funext z
    change (gaussianPDFReal 0 s.toNNReal z) ^ 2 = C ^ 2 * Real.exp (-s⁻¹ * z ^ 2)
    unfold gaussianPDFReal
    rw [Real.coe_toNNReal _ hs.le, sub_zero, mul_pow, pow_two (Real.exp _), ← Real.exp_add]
    congr 2
    field_simp
    ring
  have hprod := C187.integrable_coordinateProduct_of_integrable
    (f := fun (_ : I) z => g z ^ 2) (fun _ => hg)
  convert hprod using 1
  funext x
  rw [centerConfigurationDensity_eq_product, ← Finset.prod_pow]
  rfl

private theorem norm_harmonic_integrand_le {K G : X → X → ℝ} {F W : X → ℝ}
    {C B : ℝ} (hC : 0 ≤ C) (hK0 : ∀ x y, 0 ≤ K x y)
    (hG : ∀ x y, 0 ≤ G x y) (hK : ∀ x y, K x y ≤ C * G x y)
    (x y : X) (hF : |F y| ≤ B * |W y|) :
    ‖K x y * F y‖ ≤ (C * G x y) * (B * |W y|) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK0 x y)]
  exact mul_le_mul (hK x y) hF (abs_nonneg _) (mul_nonneg hC (hG x y))

/-- At fixed positive time the literal all-coordinate kernel action has
an absolutely convergent row integral, a continuous representative and
finite square integral, even when the original forcing is outside L². -/
theorem configurationHarmonicMehler_action_regular {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t)
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (F : X → ℝ) (hFm : AEStronglyMeasurable F volume)
    {B : ℝ} (hB : 0 ≤ B) (hF : ∀ᵐ y ∂volume, |F y| ≤ B * |@configurationPairWeight N M w y|) :
    (∀ x, Integrable (fun y => @configurationHarmonicMehler N M ωx ωy t x y * F y)) ∧
    Continuous (fun x => ∫ y, @configurationHarmonicMehler N M ωx ωy t x y * F y) ∧
    MemLp (fun x => ∫ y, @configurationHarmonicMehler N M ωx ωy t x y * F y) 2 volume := by
  obtain ⟨S, C, hS, hC, hK⟩ :=
    @configurationHarmonicMehler_centerDensity_bound N M ωx ωy t hx hy ht
  let K (x y : X) := @configurationHarmonicMehler N M ωx ωy t x y
  let G (y : X) := @centerConfigurationDensity N M S y
  let H (y : X) := G y * |@configurationPairWeight N M w y|
  let P (x : X) := ∫ y, K x y * F y
  have hH : Integrable H := integrable_centerFreeDensity_mul_abs_configurationPairWeight hw hKato hS
  have hG (y : X) : 0 ≤ G y := centerConfigurationDensity_nonneg S y
  have hHm (y : X) : 0 ≤ H y := mul_nonneg (hG y) (abs_nonneg _)
  have hMeas (x : X) : AEStronglyMeasurable (fun y => K x y * F y) volume :=
    (@continuous_configurationHarmonicMehler_right N M ωx ωy t x).aestronglyMeasurable.mul hFm
  have hDom (x : X) : ∀ᵐ y ∂volume, ‖K x y * F y‖ ≤ (C * B * G x) * H y := by
    filter_upwards [hF] with y hy'
    calc
      _ ≤ (C * (G x * G y)) * (B * |@configurationPairWeight N M w y|) :=
        norm_harmonic_integrand_le hC (configurationHarmonicMehler_nonneg _ _ _)
          (fun a b => mul_nonneg (hG a) (hG b)) hK x y hy'
      _ = _ := by dsimp [H]; ring
  have hInt (x : X) : Integrable (fun y => K x y * F y) :=
    (hH.const_mul (C * B * G x)).mono' (hMeas x) (hDom x)
  have hP : Continuous P := by
    apply continuous_iff_continuousAt.mpr
    intro a
    have hNear : ∀ᶠ x in 𝓝 a, G x < G a + 1 :=
      ((continuous_centerConfigurationDensity (N := N) (M := M) S).continuousAt
        (x := a)) (Iio_mem_nhds (lt_add_one (G a)))
    apply continuousAt_of_dominated (bound := fun y => (C * B * (G a + 1)) * H y)
    · exact Eventually.of_forall hMeas
    · filter_upwards [hNear] with x hx'
      filter_upwards [hDom x] with y hy'
      exact hy'.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx'.le (mul_nonneg hC hB)) (hHm y))
    · exact hH.const_mul _
    · exact ae_of_all _ fun y =>
        ((@continuous_configurationHarmonicMehler_left N M ωx ωy t y).mul
          continuous_const).continuousAt
  refine ⟨hInt, hP, ?_⟩
  have hBoundLP : MemLp (fun x => (C * B * ∫ y, H y) * G x) 2 volume :=
    (centerConfigurationDensity_memLp_two hS).const_mul _
  apply hBoundLP.mono' hP.aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  calc
    ‖P x‖ ≤ ∫ y, ‖K x y * F y‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ y, (C * B * G x) * H y :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (hH.const_mul _) (hDom x)
    _ = _ := by rw [integral_const_mul]; ring

end C187.PassB
