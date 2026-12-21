/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Permanent.ComplexWick
import Mathlib.Analysis.RCLike.Extend
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # Coisometries preserve the standard complex Gaussian law -/

public section
namespace Lieb.Gaussian
open Matrix MeasureTheory Finset
open scoped ComplexConjugate

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem dual_dot (L : StrongDual ℝ (ι → ℂ)) :
    ∃ a : ι → ℂ, ∀ z, L z = (a ⬝ᵥ z).re := by
  classical
  let f := L.extendRCLike (𝕜 := ℂ)
  refine ⟨fun i => f (Pi.single i 1), fun z => ?_⟩
  have hz : f z = ∑ i, f (Pi.single i 1) * z i := by
    rw [← f.sum_comp_single ℂ (fun _ => ℂ) z]
    refine sum_congr rfl fun i _ => ?_
    change f (Pi.single i (z i)) = _
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]
  change _ = (∑ i, f (Pi.single i 1) * z i).re
  rw [← hz]
  exact (StrongDual.re_extendRCLike_apply (𝕜 := ℂ) L z).symm

theorem dot_norm (v : ι → ℂ) : v ⬝ᵥ star v = ((∑ i, ‖v i‖^2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem norm_coisometry [DecidableEq ι] {V : Matrix ι κ ℂ} (hV : V * Vᴴ = 1)
    (v : ι → ℂ) : ∑ j, ‖(v ᵥ* V) j‖^2 = ∑ i, ‖v i‖^2 := by
  apply Complex.ofReal_injective
  rw [← dot_norm, ← dot_norm, star_vecMul, ← dotProduct_mulVec, mulVec_mulVec, hV, one_mulVec]

omit [Fintype ι] in
theorem measurable_mul (V : Matrix ι κ ℂ) : Measurable (V.mulVec) := by
  unfold mulVec dotProduct
  fun_prop

theorem gaussian_map [DecidableEq ι] {V : Matrix ι κ ℂ} (hV : V * Vᴴ = 1) :
    (stdComplexGaussian κ).map V.mulVec = stdComplexGaussian ι := by
  apply Measure.ext_of_charFunDual
  funext L
  obtain ⟨a,ha⟩ := dual_dot L
  have hm : Measurable (fun z => a ⬝ᵥ z) := by unfold dotProduct; fun_prop
  have hmap : ((stdComplexGaussian κ).map V.mulVec).map (fun z => a ⬝ᵥ z) =
      (stdComplexGaussian ι).map (fun z => a ⬝ᵥ z) := by
    rw [Measure.map_map hm (measurable_mul V)]
    simp only [Function.comp_def, dotProduct_mulVec]
    simp only [dotProduct, map_linear_stdComplexGaussian,
      norm_coisometry hV]
  let g := fun z : ℂ => Complex.exp (z.re * Complex.I)
  have h := congrArg (fun μ : Measure ℂ => ∫ z, g z ∂μ) hmap
  rw [integral_map hm.aemeasurable (by unfold g; fun_prop),
    integral_map hm.aemeasurable (by unfold g; fun_prop)] at h
  simp only [charFunDual_apply, ha]
  exact h

end Lieb.Gaussian
