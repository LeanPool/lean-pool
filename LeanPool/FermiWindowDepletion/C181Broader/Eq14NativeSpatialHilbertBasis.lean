/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ClassicalSpatialDeterminant
import LeanPool.FermiWindowDepletion.C181Broader.Eq10ApertureHilbertBasis

/-! # Eq14 Native Spatial Hilbert Basis -/

public section
noncomputable section

open Set Filter Function ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace Topology

namespace C181Broader.PhysicalKernelDeterminant

universe u v w
variable {H : Type u} {Y : Type v} {I : Type w}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- The spatial Hilbert basis constructed in the frozen native determinant
proof: each nonzero band eigenmode has its normalized image, with
multiplicity preserved by an embedding. All extra spatial modes have
eigenvalue zero. This exposes the already used basis, not a new operator. -/
theorem eq14_spatial_hilbertBasis_of_band (G : H →L[ℂ] Y)
    (b : HilbertBasis I ℂ H) (ls : I → ℝ)
    (eig : ∀ i, (G.adjoint ∘L G) (b i) = (ls i : ℂ) • b i)
    (hn : ∀ i, 0 ≤ ls i) :
    ∃ (B : Type v) (c : HilbertBasis B ℂ Y)
      (e : {i : I // ls i ≠ 0} ↪ B),
      (∀ i, c (e i) = (((Real.sqrt (ls i.val))⁻¹ : ℝ) : ℂ) • G (b i.val)) ∧
      ∀ j, (G ∘L G.adjoint) (c j) =
        ((Function.extend (fun i => e i) (fun i => ls i.val) 0 j : ℝ) : ℂ) • c j :=
  eq10_spatial_hilbertBasis_of_band G b ls eig hn

end C181Broader.PhysicalKernelDeterminant
