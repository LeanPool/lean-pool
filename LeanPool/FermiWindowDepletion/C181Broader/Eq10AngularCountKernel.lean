/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ClassicalWindowReadback
public import LeanPool.C182DirectionalRank.C182TriadOp.Products
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The actual Fredholm spatial left Gram has the printed angular Fermi kernel
on the same physical footprint, including the Jacobian and separation sign. -/
public section
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Pointwise
namespace C181Broader

/-- The angular-frequency kernel obtained by integrating plane waves over the occupied band. -/
@[expose] def eq10AngularCountKernel {d : ℕ} (F : Set (PhysicalSpace d)) (x y : PhysicalSpace d)
  : ℂ :=
  ((2 * Real.pi)^d)⁻¹ • ∫ k in F, Complex.exp (↑(inner ℝ k (x-y)) * Complex.I)

/-- Identification pointwise (not just on generalized eigenvectors) for the same
physical F, with ordinary Lebesgue measures and no symmetry requirement. -/
theorem eq10True_observation_angular {d : ℕ} (F : Set (PhysicalSpace d)) (x y : PhysicalSpace d) :
    (eq10PhysicalSynthesis d).observationKernel (volume.restrict (eq10CycleBand F)) x y =
      eq10AngularCountKernel F x y := by
  let c := 2 * Real.pi
  have c0 : 0 < c := by dsimp [c]; positivity
  let Q := eq10CycleBand F
  have im : c • Q = F := by
    ext k; rw [mem_smul_set_iff_inv_smul_mem₀ c0.ne']
    change c • (c⁻¹ • k) ∈ F ↔ _
    rw [smul_smul, mul_inv_cancel₀ c0.ne', one_smul]
  let w (k : PhysicalSpace d) := Complex.exp (↑(inner ℝ k (x-y)) * Complex.I)
  have ident (p : PhysicalSpace d) :
      (eq10PhysicalSynthesis d).amp p x * conj ((eq10PhysicalSynthesis d).amp p y) = w (c • p) :=
        by
    change Complex.exp (↑(c * inner ℝ p x) * Complex.I) *
      conj (Complex.exp (↑(c * inner ℝ p y) * Complex.I)) = Complex.exp (↑(inner ℝ (c • p)
        (x-y)) * Complex.I)
    rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      real_inner_smul_left, inner_sub_right]
    congr 1
    push_cast
    ring
  change (∫ p in Q, (eq10PhysicalSynthesis d).amp p x * conj ((eq10PhysicalSynthesis d).amp p y))
    = _
  simp_rw [ident]
  rw [Measure.setIntegral_comp_smul_of_pos volume w Q c0, im, finrank_euclideanSpace_fin]
  rfl

/-- For any L² aperture density, GG* is exactly integration against the printed
angular continuum count covariance, not merely a Gram operator of equal rank. -/
theorem eq10True_spatial_angular_count_action {d : ℕ} (F A : Set (PhysicalSpace d))
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] [IsFiniteMeasure (volume.restrict A)]
    (g : Lp ℂ 2 (volume.restrict A)) :
    let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
      (volume.restrict A)
    ⇑(G (G.adjoint g)) =ᵐ[volume.restrict A] (fun x => ∫ y in A, eq10AngularCountKernel F x y * g
      y) := by
  simpa only [eq10True_observation_angular] using
    (eq10PhysicalSynthesis d).observation_product (μ := volume.restrict (eq10CycleBand F)) (ν :=
      volume.restrict A) g

end C181Broader
