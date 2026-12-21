/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-! # Gaussian families represented in L²

The scalar-to-joint Gaussian argument used in [BI-2.1], independently of the
construction of the linear isometry or the underlying probability space.
-/

@[expose] public section

namespace GaussianAnalysis
open MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem finite_linear_combination {H : Type*} {Ω : Type*} {ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    (P : Measure Ω) [Fintype ι] [DecidableEq ι] (Φ : H →ₗᵢ[ℝ] Lp ℝ 2 P)
    (f : ι → H) (L : (ι → ℝ) →L[ℝ] ℝ) :
    (fun ω => L (fun i => (Φ (f i) : Ω → ℝ) ω)) =ᵐ[P]
      (Φ (∑ i, L (Pi.single i 1) • f i) : Ω → ℝ) := by
  classical
  -- Expand the finite linear functional with the same coefficients in L².
  have hmap : Φ (∑ i, L (Pi.single i 1) • f i) =
      ∑ i, L (Pi.single i 1) • Φ (f i) := by simp only [map_sum, map_smul]
  rw [hmap]
  have hs := Lp.coeFn_fun_finsetSum Finset.univ
    (fun i => L (Pi.single i 1) • Φ (f i))
  have hall : ∀ᵐ ω ∂P, ∀ i,
      (L (Pi.single i 1) • Φ (f i) : Lp ℝ 2 P) ω =
        L (Pi.single i 1) * (Φ (f i) : Ω → ℝ) ω :=
    ae_all_iff.mpr fun i => Lp.coeFn_smul (L (Pi.single i 1)) (Φ (f i))
  filter_upwards [hs, hall] with ω hsum hallω
  rw [hsum]
  calc
    L (fun i => (Φ (f i) : Ω → ℝ) ω) =
        ∑ i, L (Pi.single i ((Φ (f i) : Ω → ℝ) ω)) := by
      rw [← LinearMap.sum_single_apply (fun _ : ι => ℝ)
        (fun i => (Φ (f i) : Ω → ℝ) ω), map_sum]
    _ = ∑ i, (L (Pi.single i 1) • Φ (f i) : Lp ℝ 2 P) ω := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hallω i, show Pi.single i ((Φ (f i) : Ω → ℝ) ω) =
        (Φ (f i) : Ω → ℝ) ω • Pi.single i (1 : ℝ) by
          simpa only [smul_eq_mul, mul_one] using
            (Pi.single_smul' i ((Φ (f i) : Ω → ℝ) ω) (1 : ℝ))]
      simp only [map_smul, smul_eq_mul]
      exact mul_comm _ _

/-- Scalar Gaussianity of a linear L² family gives joint Gaussianity; [BI-2.1]. -/
theorem gaussian_process_of_L2_scalars {Ω H : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : H →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hg : ∀ f, HasGaussianLaw (Φ f : Ω → ℝ) P) :
    IsGaussianProcess (fun f => (Φ f : Ω → ℝ)) P := by
  classical
  have : IsProbabilityMeasure P := (hg 0).isProbabilityMeasure
  constructor
  intro I
  -- Test the finite vector against each continuous linear functional.
  let X : Ω → (I → ℝ) := fun ω i => (Φ i : Ω → ℝ) ω
  have hXm : AEMeasurable X P :=
    aemeasurable_pi_iff.mpr (fun i => (Lp.aestronglyMeasurable (Φ i)).aemeasurable)
  refine (hasGaussianLaw_iff_charFunDual_map_eq hXm).mpr fun L => ?_
  have hae := finite_linear_combination P Φ (fun i : I => (i : H)) L
  have hscalar : HasGaussianLaw (L ∘ X) P :=
    (hg (∑ i : I, L (Pi.single i 1) • (i : H))).congr hae.symm
  rw [charFunDual_eq_charFun_map_one, AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable
    hXm]
  have hchar := hscalar.charFun_map_eq (1 : ℝ)
  simpa only [RCLike.inner_apply, conj_trivial, mul_one] using hchar

end GaussianAnalysis
