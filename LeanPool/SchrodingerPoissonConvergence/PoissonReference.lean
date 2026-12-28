/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.Providers

/-! # An infinite-lattice Poisson reference for the regulator -/

@[expose] public section

namespace C19SchrodingerPoisson

open LeanDirac C19Core.CoarseGraining Stage1Native.SharedAction
noncomputable section

/-- The consumer uses the native offsets of C19Core on the provider's integer
site type. The reverse offset closes the same directed edge. -/
def infiniteC19 : LeanDirac.C19Lattice CubicSite where
  neighbor := infiniteC19Neighbor
  neighbor_reverse i n := by
    ext a
    simp [infiniteC19Neighbor, LeanDirac.c19_reverse_coord]

private theorem providerNeighbor (i : CubicSite) (n : LeanDirac.C19Neighbor) :
    infiniteC19.neighbor i n = infiniteGeometry.neighbor i n := by
  ext a
  have h : LeanDirac.c19Coord a n = LeanEinstein.V37Substrate.c19Coord a n := rfl
  exact congrArg (fun z => i a + z) h

private theorem providerWeight (n : LeanDirac.C19Neighbor) :
    LeanDirac.c19Weight n = LeanEinstein.V37Substrate.c19Weight n := rfl

theorem infinite_stencil_eq (q : CubicSite → ℂ) (i : CubicSite) :
    stencil infiniteC19 q i = -2 * Stage1Native.scalarC19Laplacian infiniteGeometry q i := by
  simp only [stencil, spectralRulerForce, Stage1Native.scalarC19Laplacian,
    Complex.real_smul, providerNeighbor, providerWeight, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- The gravity provider uses a nonnegative Laplacian with unit quadratic
symbol, while the native spring has the signed coefficient displayed here. -/
theorem spring_is_gravity_operator (q : CubicSite → ℝ) (i : CubicSite) :
    spring infiniteC19 q i = -12 * radialLaplacian infiniteGeometry q i := by
  unfold spring radialLaplacian normalizedWeight
  simp_rw [providerNeighbor, providerWeight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem spring_c19_green (i : CubicSite) :
    spring infiniteC19 LeanEinstein.c19SliceKernel i = if i = 0 then -12 else 0 := by
  rw [spring_is_gravity_operator, LeanEinstein.c19_slice_kernel_fundamental]
  split <;> ring

/-- The Poisson preparation associated with a finite spatial source. -/
def finiteSourcePotential (source : Finset CubicSite) (density : CubicSite → ℝ)
    (i : CubicSite) : ℝ :=
  ∑ j ∈ source, (-(19 / 12 : ℝ) * density j) * LeanEinstein.c19SliceKernel (i - j)

private theorem neighbor_sub (i j : CubicSite) (n : LeanDirac.C19Neighbor) :
    infiniteC19.neighbor i n - j = infiniteC19.neighbor (i - j) n := by
  ext a
  change i a + LeanDirac.c19Coord a n - j a = i a - j a + LeanDirac.c19Coord a n
  ring

private theorem spring_translate_scale (p : CubicSite → ℝ) (c : ℝ) (i j : CubicSite) :
    spring infiniteC19 (fun k => c * p (k - j)) i =
      c * spring infiniteC19 p (i - j) := by
  unfold spring
  simp_rw [neighbor_sub, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

private theorem spring_finite_sum (s : Finset CubicSite) (p : CubicSite → CubicSite → ℝ)
    (i : CubicSite) :
    spring infiniteC19 (fun k => ∑ j ∈ s, p j k) i = ∑ j ∈ s, spring infiniteC19 (p j) i := by
  unfold spring
  simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_comm

/-- The native spring of the prepared potential equals the leading
regulator density load at every integer site, without a periodic zero mode. -/
theorem finite_source_poisson (s : Finset CubicSite) (density : CubicSite → ℝ) (i : CubicSite) :
    spring infiniteC19 (finiteSourcePotential s density) i =
      if i ∈ s then 19 * density i else 0 := by
  classical
  unfold finiteSourcePotential
  rw [spring_finite_sum]
  simp only [spring_translate_scale, spring_c19_green, sub_eq_zero,
    mul_ite, mul_zero]
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi, Finset.sum_eq_single_of_mem i hi]
    · simp
      ring
    · intro j _ hne
      simp [Ne.symm hne]
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero ?_
    intro j hj
    have hij : i ≠ j := fun he => hi (he ▸ hj)
    simp [hij]

/-- The prepared Poisson source is the squared amplitude of the very same
matter profile, provided that profile has finite support. This is a static
leading-order source identity, not a freely evolving coupled solution. -/
theorem matter_sourced_finite_poisson (s : Finset CubicSite)
    (A : Profile CubicSite) (support : ∀ i, i ∉ s → A i = 0)
    (i : CubicSite) :
    spring infiniteC19
      (finiteSourcePotential s (fun j => Complex.normSq (A j))) i =
        19 * Complex.normSq (A i) := by
  rw [finite_source_poisson]
  by_cases hi : i ∈ s
  · simp [hi]
  · simp [hi, support i hi]

private theorem complex_stencil_real (q : CubicSite → ℝ) (i : CubicSite) :
    stencil infiniteC19 (fun j => (q j : ℂ)) i =
      (spring infiniteC19 q i : ℂ) := by
  unfold stencil spectralRulerForce spring
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Complex.real_smul]
  push_cast
  ring

theorem finite_source_stencil (s : Finset CubicSite) (density : CubicSite → ℝ)
    (support : ∀ i ∉ s, density i = 0) (i : CubicSite) :
    stencil infiniteC19 (fun j => (finiteSourcePotential s density j : ℂ)) i =
      19 * (density i : ℂ) := by
  rw [complex_stencil_real, finite_source_poisson]
  by_cases hi : i ∈ s
  · simp [hi]
  · simp [hi, support i hi]

theorem matter_potential_stencil (s : Finset CubicSite)
    (p : Profile CubicSite) (support : ∀ i, i ∉ s → p i = 0) (i : CubicSite) :
    stencil infiniteC19 (fun j =>
      (finiteSourcePotential s (fun a => Complex.normSq (p a)) j : ℂ)) i =
      19 * (Complex.normSq (p i) : ℂ) := by
  rw [complex_stencil_real, matter_sourced_finite_poisson s p support i]
  push_cast
  rfl

/-- Scaling the Green potential by the small spatial parameter gives the
correct leading load in the *scaled* regulator row. This is still a static
source identity; its slow-profile Taylor bound is a separate hypothesis. -/
theorem scaled_matter_source_poisson (s : Finset CubicSite)
    (A : Profile CubicSite) (support : ∀ i, i ∉ s → A i = 0)
    (e : ℝ) (he : e ≠ 0) (i : CubicSite) :
    scaledStencil infiniteC19 e
      (fun j => (e : ℂ) * (finiteSourcePotential s
        (fun k => Complex.normSq (A k)) j : ℂ)) i =
          19 * Complex.normSq (A i) := by
  unfold scaledStencil
  rw [stencil_scale, complex_stencil_real,
    matter_sourced_finite_poisson s A support i]
  have heC : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he
  field_simp [heC]
  push_cast
  rfl

end
end C19SchrodingerPoisson
