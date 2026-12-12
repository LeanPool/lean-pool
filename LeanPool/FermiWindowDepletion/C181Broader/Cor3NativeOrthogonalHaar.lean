/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NativeWidthSupport
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Cor3 Native Orthogonal Haar -/

public section
noncomputable section
open Set MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.Elementwise

namespace C181Broader

/-- Actual full orthogonal matrix group of the physical Euclidean space.
Using O(d) includes the antipodal convention also in odd dimension. -/
abbrev Cor3NativeOrthogonal (d : ℕ) := Matrix.orthogonalGroup (Fin d) ℝ

/-- The Euclidean orthogonal matrices form a compact set in their actual
entrywise topology, from unit bound and the closed exact unitary equation. -/
theorem cor3_native_orthogonal_isCompact (d : ℕ) :
    IsCompact (Matrix.orthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) := by
  apply Metric.isCompact_iff_isClosed_bounded.2
  have h : Continuous (fun Q : Matrix (Fin d) (Fin d) ℝ => Q * Q.transpose) :=
    continuous_id.matrix_mul continuous_id.matrix_transpose
  refine ⟨?_, ?_⟩
  · have hc : IsClosed ((fun Q : Matrix (Fin d) (Fin d) ℝ => Q * Q.transpose) ⁻¹' {1}) :=
      isClosed_singleton.preimage h
    have he : ((fun Q : Matrix (Fin d) (Fin d) ℝ => Q * Q.transpose) ⁻¹' {1}) =
        (Matrix.orthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) := by
      ext Q
      exact (Matrix.mem_orthogonalGroup_iff (A:=Q)).symm
    exact he ▸ hc
  · have boundedBall : Bornology.IsBounded (Metric.closedBall (0 : Matrix (Fin d) (Fin d) ℝ) 1) :=
      Metric.isBounded_closedBall
    apply boundedBall.subset
    intro Q hQ
    rw [Metric.mem_closedBall, dist_zero_right]
    exact entrywise_sup_norm_bound_of_unitary hQ

instance (d : ℕ) : CompactSpace (Cor3NativeOrthogonal d) :=
  isCompact_iff_compactSpace.mp (cor3_native_orthogonal_isCompact d)

instance (d : ℕ) : MeasurableSpace (Cor3NativeOrthogonal d) := borel _

instance (d : ℕ) : BorelSpace (Cor3NativeOrthogonal d) := ⟨rfl⟩

/-- Haar measure of the actual compact matrix group, normalized by
the full group rather than an arbitrarily chosen compact patch. -/
@[expose] def cor3NativeRotationLaw (d : ℕ) : Measure (Cor3NativeOrthogonal d) :=
  haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ : PositiveCompacts (Cor3NativeOrthogonal d))

/-- Rotation weights come from Haar probability on all orthogonal
matrices, preserving the physical group and no change of coordinates. -/
instance (d : ℕ) : IsProbabilityMeasure (cor3NativeRotationLaw d) where
  measure_univ := haarMeasure_self

instance (d : ℕ) : (cor3NativeRotationLaw d).IsHaarMeasure := by
  unfold cor3NativeRotationLaw
  infer_instance

/-- The genuine matrix action on the actual physical space, transported
through native continuous linear endomorphisms. All orthogonal
isometries occur, with multiplication and inverses preserved. -/
@[expose] def cor3NativeRotationEquiv (d : ℕ) :
    Cor3NativeOrthogonal d ≃* (PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d) :=
  let E := Matrix.toEuclideanCLM (n:=Fin d) (𝕜:=ℝ)
  let E' : Matrix (Fin d) (Fin d) ℝ ≃⋆* (PhysicalSpace d →L[ℝ] PhysicalSpace d) :=
    { toEquiv := E.toEquiv
      map_mul' := map_mul E
      map_star' := map_star E }
  (Unitary.mapEquiv E').toMulEquiv.trans Unitary.linearIsometryEquiv

/-- The action is jointly continuous in the matrix and the original
unscaled physical direction. -/
theorem cor3_native_rotation_continuous_action (d : ℕ) :
    Continuous (fun p : Cor3NativeOrthogonal d × PhysicalSpace d =>
      cor3NativeRotationEquiv d p.1 p.2) := by
  change Continuous (fun p : Cor3NativeOrthogonal d × PhysicalSpace d =>
    Matrix.toEuclideanCLM (n:=Fin d) (𝕜:=ℝ) (p.1 : Matrix (Fin d) (Fin d) ℝ) p.2)
  have hX : Continuous (fun p : Cor3NativeOrthogonal d × PhysicalSpace d => p.2) :=
    continuous_snd
  have hQ : Continuous (fun p : Cor3NativeOrthogonal d × PhysicalSpace d =>
      (p.1 : Matrix (Fin d) (Fin d) ℝ)) := continuous_subtype_val.comp continuous_fst
  have hM : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × PhysicalSpace d =>
      Matrix.toEuclideanCLM (n:=Fin d) (𝕜:=ℝ) p.1 p.2) :=
    Matrix.continuous_uncurry_toEuclideanCLM (n:=Fin d) (𝕜:=ℝ)
  have hProd : Continuous (fun p : Cor3NativeOrthogonal d × PhysicalSpace d =>
      ((p.1 : Matrix (Fin d) (Fin d) ℝ), p.2)) := hQ.prodMk hX
  change Continuous
    ((fun p : Matrix (Fin d) (Fin d) ℝ × PhysicalSpace d =>
      Matrix.toEuclideanCLM (n:=Fin d) (𝕜:=ℝ) p.1 p.2) ∘
      (fun p : Cor3NativeOrthogonal d × PhysicalSpace d =>
        ((p.1 : Matrix (Fin d) (Fin d) ℝ), p.2)))
  exact hM.comp hProd

end C181Broader
