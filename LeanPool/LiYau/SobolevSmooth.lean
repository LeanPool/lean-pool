/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.SobolevMoments

/-! # Smooth representatives of functions in every L² Sobolev space -/

@[expose] public section

open MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap ContDiff
namespace LiYau.Regularity
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
local notation "μ" => (volume : Measure E)

theorem inverse_pair (φ : 𝓢(E, ℂ)) {v : E → ℂ} (i : Integrable v μ) :
    (∫ x, (𝓕⁻ φ) x • v x) = ∫ x, φ x • (𝓕⁻ v) x := by
  have e : (-innerₗ E).flip = -innerₗ E := by
    ext x y
    exact congrArg Neg.neg (real_inner_comm _ _)
  have a := VectorFourier.integral_fourierIntegral_smul_eq_flip
    («μ» := μ) (L := -innerₗ E) Real.continuous_fourierChar
    (show Continuous (fun z : E × E => -inner ℝ z.1 z.2) by fun_prop)
    φ.integrable i
  rw [e] at a
  simpa only [SchwartzMap.fourierInv_coe] using! a

theorem smooth_rep (f : Lp ℂ 2 μ) (h : ∀ s : ℝ, MemSobolev s 2 (f : 𝓢'(E,ℂ))) :
    ∃ g : E → ℂ, ContDiff ℝ ∞ g ∧ f =ᵐ[μ] g := by
  obtain ⟨v,e,a⟩ := moments h
  have c : ContDiff ℝ ∞ (𝓕 (v : E → ℂ)) :=
    Real.contDiff_fourier (N := ⊤) (fun n _ => a n)
  have d : ContDiff ℝ ∞ (𝓕⁻ (v : E → ℂ)) := by
    simp_rw [funext (Real.fourierInv_eq_fourier_neg (v : E → ℂ))]
    exact c.comp contDiff_id.neg
  refine ⟨_,d,test_eq ((Lp.memLp f).locallyIntegrable (by norm_num))
    d.continuous.locallyIntegrable ?_⟩
  intro φ
  have r := congrArg (fun u : 𝓢'(E,ℂ) => 𝓕⁻ u) e
  simp only [fourierInv_fourier_eq] at r
  rw [← Lp.toTemperedDistribution_apply, r, TemperedDistribution.fourierInv_apply,
    Lp.toTemperedDistribution_apply]
  exact inverse_pair φ (memLp_one_iff_integrable.mp (Lp.memLp v))

end
end LiYau.Regularity
