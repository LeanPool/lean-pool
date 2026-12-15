/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Rank.ProductFourier
public import LeanPool.C182DirectionalRank.C182Rank.TransverseTensorSynthesis
public import LeanPool.C182DirectionalRank.U22P.SpatialTrialMaps

/-! Tensorizing cyclic-frequency densities yields a single genuine Cartesian
inverse Fourier integral with the correct 2π convention and rectangular support.
The coefficient array need not factor. -/

@[expose] public section
noncomputable section
namespace U22P
open C182Rank MeasureTheory Set
open scoped FourierTransform
variable {Z ι : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] [Fintype ι]

/-- Finite sum of products of transverse and normal densities on their Cartesian space. -/
def cartDensity (f : ι → Z → ℂ) (g : ι → ℝ → ℂ) (x : Z × ℝ) := ∑ j, f j x.1 * g j x.2

theorem cartDensity_mem (f : ι → Z → ℂ) (g : ι → ℝ → ℂ)
    (f1 : ∀ j, Integrable (f j)) (g1 : ∀ j, Integrable (g j))
    (f2 : ∀ j, MemLp (f j) 2) (g2 : ∀ j, MemLp (g j) 2) :
    Integrable (cartDensity f g) ((volume : Measure Z).prod (volume : Measure ℝ)) ∧
    MemLp (cartDensity f g) 2 ((volume : Measure Z).prod (volume : Measure ℝ)) := by
  constructor
  · exact integrable_finsetSum Finset.univ (fun j _ => (f1 j).mul_prod (g1 j))
  · apply memLp_finsetSum Finset.univ (f:=fun j (x : Z × ℝ) => f j x.1 * g j x.2)
    intro j _
    have f' := (memLp_two_iff_integrable_sq_norm (f2 j).aestronglyMeasurable).mp (f2 j)
    have g' := (memLp_two_iff_integrable_sq_norm (g2 j).aestronglyMeasurable).mp (g2 j)
    apply (memLp_two_iff_integrable_sq_norm ((f2 j).aestronglyMeasurable.comp_fst.mul (g2
        j).aestronglyMeasurable.comp_snd)).mpr
    simpa only [Pi.mul_apply,norm_mul,mul_pow] using f'.mul_prod g'

private theorem inv_linear_scalar {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (c : ℂ) (g : X → ℂ) (s : X) :
    (𝓕⁻ (fun z => c*g z) : X → ℂ) s=c*(𝓕⁻ g : X → ℂ) s := by
  simp only [Real.fourierInv_eq',smul_eq_mul,← integral_const_mul]
  apply integral_congr_ae; filter_upwards with z; ring

theorem cartDensity_inverse (f : ι → Z → ℂ) (g : ι → ℝ → ℂ) (f1 : ∀ j, Integrable (f j))
    (g1 : ∀ j, Integrable (g j)) (y : Z) (s : ℝ) :
    cartesianAngular (cartDensity f g) ((2*Real.pi) • y) ((2*Real.pi)*s) =
      ∑ j, (𝓕⁻ (g j) : ℝ → ℂ) s * (𝓕⁻ (f j) : Z → ℂ) y := by
  rw [cartesian_inverse_fubini (cartDensity f g) (integrable_finsetSum Finset.univ (fun j _ => (f1
      j).mul_prod (g1 j))) y s]
  have he (z : Z) : (𝓕⁻ (fun r => cartDensity f g (z,r)) : ℝ → ℂ) s =
      ∑ j, (𝓕⁻ (g j) : ℝ → ℂ) s * f j z := by
    unfold cartDensity
    rw [inverse_integrable_finset_sum (fun j r => f j z*g j r) (fun j => (g1 j).const_mul _) s]
    simp only [inv_linear_scalar]; apply Finset.sum_congr rfl; intro j _; ring
  simp_rw [he]
  rw [inverse_integrable_finset_sum (fun j z => (𝓕⁻ (g j) : ℝ → ℂ) s * f j z) (fun j => (f1
      j).const_mul _) y]
  simp only [inv_linear_scalar]

theorem cartesian_row_rep (u : ι → Lp ℂ 2 (volume : Measure Z)) (v : ι → NormalL2)
    (f : ι → Z → ℂ) (g : ι → ℝ → ℂ) (f1 : ∀ j, Integrable (f j)) (g1 : ∀ j, Integrable (g j))
    (U : ∀ j, ⇑(u j) =ᵐ[volume] (𝓕⁻ (f j) : Z → ℂ))
    (V : ∀ j, ⇑(v j) =ᵐ[volume] (𝓕⁻ (g j) : ℝ → ℂ)) :
    ⇑(rowAssemble u v) =ᵐ[(volume : Measure Z).prod (volume : Measure ℝ)]
      (fun x : Z × ℝ => cartesianAngular (cartDensity f g) ((2*Real.pi) • x.1)
          ((2*Real.pi)*x.2)) := by
  have hu := Measure.quasiMeasurePreserving_fst (μ:=(volume : Measure Z)) (ν:=(volume : Measure
      ℝ)) |>.tendsto_ae (ae_all_iff.mpr U)
  have hv := Measure.quasiMeasurePreserving_snd (μ:=(volume : Measure Z)) (ν:=(volume : Measure
      ℝ)) |>.tendsto_ae (ae_all_iff.mpr V)
  have hr := (rowField_memLp u (fun j => Lp.memLp (v j))).coeFn_toLp
  filter_upwards [hu,hv,hr] with x hx hy hz
  change ∀ j, u j x.1 = _ at hx
  change ∀ j, v j x.2 = _ at hy
  change rowAssemble u v x = _ at hz
  rw [hz,cartDensity_inverse f g f1 g1]
  simp only [rowField,rowMix,hx,hy]

end U22P
