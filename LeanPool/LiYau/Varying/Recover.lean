/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Inversion
public import LeanPool.LiYau.Varying.Uniform

/-! # Uniform spatial derivatives in the original coordinates -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real FourierTransform
open scoped Distributions ContDiff
namespace LiYau.Varying
noncomputable section
variable {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] {f : S → H → ℂ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {w : S → E → ℝ} (e : H ≃L[ℝ] E)
open Subelliptic.Localizer (pull)

theorem recover (a : Decay (fun s => 𝓕 (pull e (w s)))) (i : ∀ s, Integrable (pull e (w s)))
    (c : ∀ s, Continuous (w s)) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s x, ‖iteratedFDeriv ℝ n (w s) x‖ ≤ B := by
  let g (s : S) := 𝓕 (pull e (w s))
  have b (s : S) : Continuous (g s) := by
    apply (Real.contDiff_fourier (N:=0) _).continuous
    intro m j
    have : m = 0 := by simpa using j
    simpa [this] using (i s).norm
  have h (s : S) : Integrable (g s) volume :=
    (integrable_norm_iff (b s).aestronglyMeasurable).mp (by
      simpa using (a.rapid s).moment (b s) 0)
  let L : E →L[ℝ] H := -e.symm.toContinuousLinearMap
  have r (s : S) : w s = Complex.reCLM ∘ (𝓕 (g s) ∘ L) := by
    funext x
    have d : Continuous (pull e (w s)) :=
      Complex.ofRealCLM.continuous.comp ((c s).comp e.continuous)
    have t := (i s).fourierInv_fourier_eq (h s) (d.continuousAt (x:=e.symm x))
    rw [Real.fourierInv_eq_fourier_neg] at t
    change w s x = (𝓕 (𝓕 (pull e (w s))) (-(e.symm x))).re
    rw [t]
    simp [pull]
  obtain ⟨C,p,k⟩ := a.bound b n
  refine ⟨‖Complex.reCLM‖ * (C * ‖L‖^n),by positivity,fun s x => ?_⟩
  have z : ContDiff ℝ ∞ (𝓕 (g s)) :=
    Real.contDiff_fourier (N:=⊤) (fun m _ => (a.rapid s).moment (b s) m)
  rw [r]
  apply (Complex.reCLM.norm_iteratedFDeriv_comp_left (z.comp L.contDiff).contDiffAt
    (by simp : (n : WithTop ℕ∞) ≤ ∞)).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [L.iteratedFDeriv_comp_right z x (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (k s _) (by positivity)

end
end LiYau.Varying
