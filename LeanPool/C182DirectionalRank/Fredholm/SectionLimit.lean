/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.Fredholm.FiniteDeterminant
public import LeanPool.C182DirectionalRank.Fredholm.FeatureMajorant
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Uniform factorial tails turn finite-feature kernel convergence into an actual
limit of unnormalized finite-section determinants. No invariant basis is needed. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped ComplexConjugate BigOperators Topology
namespace C182Fredholm
variable {X ι : Type*} [MeasurableSpace X] [DecidableEq ι]

/-- Feature kernel restricted to the features indexed by a finite section. -/
def sectionKernel (φ : ι → X → ℂ) (s : Finset ι) := kernel (fun j : s => φ j.val)

/-- Integrated Gram matrix for the features indexed by a finite section. -/
def sectionGram (μ : Measure X) (φ : ι → X → ℂ) (s : Finset ι) :=
  gramMatrix μ (fun j : s => φ j.val)

omit [MeasurableSpace X] [DecidableEq ι] in
theorem sectionKernel_eq_sum (φ : ι → X → ℂ) (s : Finset ι) (x y : X) :
    sectionKernel φ s x y = ∑ j ∈ s, conj (φ j x) * φ j y := by
  exact Finset.sum_coe_sort s (fun j => conj (φ j x) * φ j y)

omit [DecidableEq ι] in
theorem coefficient_bound (μ : Measure X) [IsFiniteMeasure μ] {J : Type*} [Fintype J]
    (φ : J → X → ℂ) (b : ℝ) (hb : ∀ x, (∑ j, ‖φ j x‖ ^ 2) ≤ b) (n : ℕ) :
    ‖coefficient μ (kernel φ) n‖ ≤ (b * μ.real Set.univ)^n / n.factorial := by
  let μn := Measure.pi fun _ : Fin n => μ
  have h := norm_integral_le_of_norm_le_const (μ := μn)
    (f := fun p : Fin n → X => (corr (kernel φ) p).re) (C := b^n) <|
      Eventually.of_forall fun p => (Complex.abs_re_le_norm _).trans (corr_finite_bounds φ b hb p).2
  have mass : μn.real Set.univ = μ.real Set.univ ^ n := by
    simp [μn, Measure.real, Measure.pi_univ, ENNReal.toReal_pow]
  rw [mass, ← mul_pow] at h
  simpa only [coefficient, norm_div, Real.norm_natCast] using
    (div_le_div_of_nonneg_right h (Nat.cast_nonneg n.factorial))

/-- Coefficient errors are integrated with a bound uniform in the number of features,
then the alternating orders are summed using the exponential factorial majorant. -/
theorem section_det_tendsto {T : Type*} {l : Filter T} [l.IsCountablyGenerated]
    (μ : Measure X) [IsFiniteMeasure μ] (φ : ι → X → ℂ) (s : T → Finset ι)
    (hφ : ∀ i j, Integrable (fun x => φ i x * conj (φ j x)) μ)
    (b : ℝ) (hb : ∀ t x, (∑ j ∈ s t, ‖φ j x‖ ^ 2) ≤ b)
    (K : X → X → ℂ)
    (hK : ∀ (n : ℕ) (p : Fin n → X), Tendsto (fun t => corr (sectionKernel φ (s t)) p) l (𝓝 (corr
        K p))) :
    Tendsto (fun t => (1 - sectionGram μ φ (s t)).det.re) l
      (𝓝 (∑' n, (-1 : ℝ)^n * coefficient μ K n)) := by
  let c := fun t n => coefficient μ (sectionKernel φ (s t)) n
  let u := fun t n => (-1 : ℝ)^n * c t n
  have hsub (t : T) (x : X) : (∑ j : s t, ‖φ j.val x‖^2) ≤ b := by
    rw [Finset.sum_coe_sort (s t) (fun j => ‖φ j x‖^2)]
    exact hb t x
  have hi (t : T) (n : ℕ) := (integrated_ordered_gram μ (fun j : s t => φ j.val)
    (fun i j => hφ i.val j.val) n).1
  have hc (n : ℕ) : Tendsto (fun t => c t n) l (𝓝 (coefficient μ K n)) := by
    apply Filter.Tendsto.div_const
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => b^n)
    · exact Eventually.of_forall fun t => (hi t n).re.aestronglyMeasurable
    · refine Eventually.of_forall fun t => Eventually.of_forall fun p => ?_
      exact (Complex.abs_re_le_norm _).trans (corr_finite_bounds _ b (hsub t) p).2
    · exact integrable_const _
    · exact Eventually.of_forall fun p => Complex.continuous_re.continuousAt.tendsto.comp (hK n p)
  have hu : Tendsto (fun t => ∑' n, u t n) l (𝓝 (∑' n, (-1 : ℝ)^n * coefficient μ K n)) := by
    apply tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial (b * μ.real
        Set.univ))
    · intro n
      exact tendsto_const_nhds.mul (hc n)
    · refine Eventually.of_forall fun t n => ?_
      simpa only [u,c,sectionKernel,norm_mul,norm_pow,norm_neg,norm_one, one_pow, one_mul] using
        coefficient_bound μ _ b (hsub t) n
  have hsum (t : T) : (∑' n, u t n) = (1 - sectionGram μ φ (s t)).det.re :=
    (finite_kernel_hole μ (fun j : s t => φ j.val) (fun i j => hφ _ _)).tsum_eq
  simpa only [hsum] using hu

end C182Fredholm
