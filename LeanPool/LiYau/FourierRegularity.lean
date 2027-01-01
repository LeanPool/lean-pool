/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.SobolevSmooth

/-! # Rapid decay and inversion for merely integrable functions -/

@[expose] public section

open MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap ContDiff
namespace LiYau.Regularity
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
local notation "μ" => (volume : Measure E)

/-- The function is bounded after multiplication by every polynomial weight in the norm. -/
def Rapid (g : E → ℂ) :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (1 + ‖x‖)^n * ‖g x‖ ≤ C

theorem Rapid.moment {g : E → ℂ} (h : Rapid g) (c : Continuous g) (n : ℕ) :
    Integrable (fun x => ‖x‖^n * ‖g x‖) μ := by
  let d := Module.finrank ℝ E + 1
  have t : (Module.finrank ℝ E : ℝ) < d := by simp [d]
  obtain ⟨C,p,k⟩ := h (d+n)
  have a : Integrable (fun x : E => (1 + ‖x‖) ^ (-(d : ℝ))) μ :=
    integrable_one_add_norm t
  refine (a.const_mul C).mono' (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.rpow_neg (by positivity),
    Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have l := k x
  rw [pow_add,mul_assoc] at l
  rw [mul_comm]
  exact le_trans (by gcongr; linarith) l

theorem forward_pair (φ : 𝓢(E, ℂ)) {v : E → ℂ} (i : Integrable v μ) :
    (∫ x, (𝓕 φ) x • v x) = ∫ x, φ x • (𝓕 v) x := by
  have e : (innerₗ E).flip = innerₗ E := by
    ext x y
    exact real_inner_comm _ _
  have a := VectorFourier.integral_fourierIntegral_smul_eq_flip
    («μ» := μ) (L := innerₗ E) Real.continuous_fourierChar
    (show Continuous (fun z : E × E => inner ℝ z.1 z.2) by fun_prop)
    φ.integrable i
  rw [e] at a
  simpa only [SchwartzMap.fourier_coe] using! a

theorem smooth_of_rapid {f : E → ℂ} (i : Integrable f μ) (a : Rapid (𝓕 f)) :
    ∃ g : E → ℂ, ContDiff ℝ ∞ g ∧ f =ᵐ[μ] g := by
  have c : Continuous (𝓕 f) := by
    apply (Real.contDiff_fourier (N := 0) _).continuous
    intro n j
    have : n = 0 := by simpa using j
    simpa [this] using i.norm
  have h : Integrable (𝓕 f) μ := (integrable_norm_iff c.aestronglyMeasurable).mp
    (by simpa using a.moment c 0)
  have b : ContDiff ℝ ∞ (𝓕 (𝓕 f)) := Real.contDiff_fourier (N := ⊤) (fun n _ => a.moment c n)
  have d : ContDiff ℝ ∞ (𝓕⁻ (𝓕 f)) := by
    simp_rw [funext (Real.fourierInv_eq_fourier_neg (𝓕 f))]
    exact b.comp contDiff_id.neg
  refine ⟨_,d,test_eq i.locallyIntegrable d.continuous.locallyIntegrable ?_⟩
  intro φ
  rw [← inverse_pair φ h,← forward_pair (𝓕⁻ φ) i,fourier_fourierInv_eq]

end
end LiYau.Regularity
