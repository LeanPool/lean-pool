/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.CotangentMetric
public import LeanPool.AtiyahSinger.Geometry.TangentMetric
public import Mathlib.Topology.Homeomorph.Defs

import Mathlib.Algebra.Module.ULift
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# The metric musical identification of the actual tangent and cotangent bundles

Public module ID: M1483.

A supplied smooth positive definite metric on the original tangent fibers
gives the flat map (x,v) ↦ (x,g_x(v,·)). This file fixes that actual formula
before packaging its homeomorphism certificate. The codomain is the existing
continuous-dual cotangent bundle with its native total-space topology.

The metric is mathlib's `ContMDiffRiemannianMetric`, whose fiber forms are
continuous for the original tangent topology. No global tangent norm or new
fiber topology is installed. Finite-dimensional positive definiteness makes
the flat map invertible, and the inverse Gram matrices give a continuous
inverse in the same original local bundle charts.

This is the standard musical isomorphism used to compare the cotangent symbol
picture with the tangent-bundle topological index. The flat map and its
continuous inverse define the homeomorphism used in compact-support K-theory
transport.

Sources: SG II.3, Examples 3.1--3.2, printed p.94, identifies the tangent
representation, the inverse-transpose dual representation and their metric
isomorphism. SG II.5, printed p.113, explicitly identifies T(X) and T*(X)
using the Riemannian metric. The local Gram-matrix argument below expands
that standard identification; it is not a separately numbered lemma in SG.
The map is canonical for the supplied g. Independence of g on compact-support
K-theory is a separate downstream assertion, not part of this definition.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle Set
open scoped Manifold ContDiff Topology


variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]

namespace SmoothTangentMetric

variable (g : SmoothTangentMetric (n := n) (M := M))

-- Human-verified.
-- - Tangent and cotangent bundles and their metric identification. The review covers the documented
--   definition or construction.
/-- The flat musical map sends an original tangent vector to its metric covector. -/
def flatMap : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M →
    CotangentTotalSpace (n := n) (M := M) :=
  fun z ↦ ⟨z.proj, g.inner z.proj z.snd⟩

-- Human-verified.
-- - Tangent and cotangent bundles and their metric identification. The review covers the theorem
--   statement and its documented mathematical correspondence.
/-- The actual flat map is a homeomorphism of the original total-space topologies. -/
theorem isHomeomorph_flatMap : IsHomeomorph g.flatMap := by
  classical
  -- The Riesz maps use the supplied metric and retain each original tangent topology.
  let : RiemannianBundle
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let e (x : M) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x ≃L[ℝ]
      CotangentFiber (n := n) x :=
    (InnerProductSpace.toDual ℝ
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)).toContinuousLinearEquiv
  have hforward : Continuous g.flatMap := by
    exact (g.contMDiff.continuous.comp
      (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n)) _)).clm_bundle_apply continuous_id
  let inverseMap (z : CotangentTotalSpace (n := n) (M := M)) :
      TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M :=
    ⟨z.proj, (e z.proj).symm z.snd⟩
  -- In the same native frames, the inverse Riesz map is the inverse coordinate operator.
  have hcoordinates (x : M) : ContinuousAt
      (fun y ↦ ContinuousLinearMap.inCoordinates (CotangentModel n)
        (CotangentFiber (n := n) (M := M)) (EuclideanSpace ℝ (Fin n))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) : M → Type _)
        x y x y (e y).symm.toContinuousLinearMap) x := by
    let a := trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) : M → Type _) x
    let b := trivializationAt (CotangentModel n) (CotangentFiber (n := n) (M := M)) x
    let A (y : M) : EuclideanSpace ℝ (Fin n) →L[ℝ] CotangentModel n :=
      (b.continuousLinearMapAt ℝ y).comp ((e y).toContinuousLinearMap.comp (a.symmL ℝ y))
    let B (y : M) : CotangentModel n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (a.continuousLinearMapAt ℝ y).comp ((e y).symm.toContinuousLinearMap.comp (b.symmL ℝ y))
    have hAB (y : M) (ha : y ∈ a.baseSet) (hb : y ∈ b.baseSet) :
        (A y).comp (B y) = ContinuousLinearMap.id ℝ (CotangentModel n) ∧
          (B y).comp (A y) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
      constructor
      · apply ContinuousLinearMap.ext
        intro v
        change b.continuousLinearMapAt ℝ y (e y (a.symmL ℝ y
          (a.continuousLinearMapAt ℝ y ((e y).symm (b.symmL ℝ y v))))) = v
        rw [a.symmL_continuousLinearMapAt (R := ℝ) ha, (e y).apply_symm_apply,
          b.continuousLinearMapAt_symmL hb]
      · apply ContinuousLinearMap.ext
        intro v
        change a.continuousLinearMapAt ℝ y ((e y).symm (b.symmL ℝ y
          (b.continuousLinearMapAt ℝ y (e y (a.symmL ℝ y v))))) = v
        rw [b.symmL_continuousLinearMapAt (R := ℝ) hb, (e y).symm_apply_apply,
          a.continuousLinearMapAt_symmL ha]
    have hax : x ∈ a.baseSet := mem_baseSet_trivializationAt _ _ x
    have hbx : x ∈ b.baseSet := mem_baseSet_trivializationAt _ _ x
    have hA : ContinuousAt A x :=
      (continuousAt_hom_bundle (RingHom.id ℝ) (fun y ↦ TotalSpace.mk'
        (EuclideanSpace ℝ (Fin n) →L[ℝ] CotangentModel n) y (g.inner y))).mp
        g.contMDiff.continuous.continuousAt |>.2
    have hinvertible : (A x).IsInvertible :=
      ContinuousLinearMap.IsInvertible.of_inverse (hAB x hax hbx).1 (hAB x hax hbx).2
    have hinverse := (hinvertible.contDiffAt_map_inverse (n := ∞)).continuousAt.comp hA
    change ContinuousAt B x
    apply hinverse.congr_of_eventuallyEq
    filter_upwards [a.open_baseSet.mem_nhds hax, b.open_baseSet.mem_nhds hbx] with y ha hb
    exact (ContinuousLinearMap.inverse_eq (hAB y ha hb).1 (hAB y ha hb).2).symm
  have hinverse : Continuous inverseMap := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact ((hcoordinates z.proj).comp
      (FiberBundle.continuous_proj (CotangentModel n) _).continuousAt).clm_apply_of_inCoordinates
      continuousAt_id (FiberBundle.continuous_proj (CotangentModel n) _).continuousAt
  -- Package the original forward formula with this continuous inverse on the same fibers.
  let h : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M ≃ₜ
      CotangentTotalSpace (n := n) (M := M) :=
    { toFun := g.flatMap
      invFun := inverseMap
      left_inv := by
        rintro ⟨x, v⟩
        change (⟨x, (e x).symm (e x v)⟩ : TangentBundle _ M) = ⟨x, v⟩
        rw [(e x).symm_apply_apply]
      right_inv := by
        rintro ⟨x, ξ⟩
        change (⟨x, e x ((e x).symm ξ)⟩ : CotangentTotalSpace (n := n) (M := M)) = ⟨x, ξ⟩
        rw [(e x).apply_symm_apply]
      continuous_toFun := hforward
      continuous_invFun := hinverse }
  exact h.isHomeomorph

-- Human-verified.
-- - Tangent and cotangent bundles and their metric identification. The review covers the documented
--   definition or construction.
/-- The musical homeomorphism with exactly the specified metric flat map as its forward map. -/
def flatHomeomorph : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M ≃ₜ
    CotangentTotalSpace (n := n) (M := M) :=
  g.isHomeomorph_flatMap.homeomorph g.flatMap

end SmoothTangentMetric

end AtiyahSinger
