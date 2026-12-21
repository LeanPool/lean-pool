/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Algebra.ExteriorTopology
public import LeanPool.AtiyahSinger.Algebra.SpinorWeights
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import LeanPool.AtiyahSinger.Geometry.SpinCliffordSymbol
public import LeanPool.AtiyahSinger.Topology.BundleCohomologyLowRestriction
public import LeanPool.AtiyahSinger.Topology.HermitianMetricPullback
public import LeanPool.AtiyahSinger.Topology.InverseAhat
public import LeanPool.AtiyahSinger.Topology.RationalCohomologyOrientation
public import LeanPool.AtiyahSinger.Topology.SpinCohomologyOrientation
public import LeanPool.AtiyahSinger.Topology.SpinorBundle

/-!
# The original half-spinor character and lower-degree vanishing

Public module ID: M1876.

The half-spinor character is the difference of the degreewise rational Chern
characters of the actual even and odd associated bundles. For a specified
positive-even-rank spin structure, its components below the real rank vanish:
the original Clifford map identifies the two pullbacks off the zero section,
and low-degree Thom restriction detects equality on the original base.

Sources: Spin Geometry III.11, Construction 11.23 and Proposition 11.24, p.238.
The base is arbitrary and the auxiliary Hermitian metrics are supplied explicitly.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle CategoryTheory ComplexBundle
open scoped TensorProduct

attribute [local instance] spinGroupTopology spinGroup_isTopologicalGroup
  orientedOrthogonalFrameTopology exteriorAlgebraNormedAddCommGroup exteriorAlgebraNormedSpace
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology

universe u v

section AssociatedCharacter

variable (m : ℕ) {B : Type u} {P : Type v}
  [TopologicalSpace B] [TopologicalSpace P]
  [MulAction (spinGroup (realSpinorQuadraticForm m))ᵐᵒᵖ P]
  [ContinuousSMul (spinGroup (realSpinorQuadraticForm m))ᵐᵒᵖ P]
  {projection : P → B}
  (hP : IsPrincipalBundle (spinGroup (realSpinorQuadraticForm m)) projection)

-- Human-verified.
-- - The Chern character of the given difference of half-spinor bundles. The review covers the
--   documented definition or construction.
/-- The degree-2k Chern character of the original even-minus-odd associated spinor bundles. -/
def halfSpinorCharacterComponent
    (hPlus : ComplexBundle.ContinuousHermitianMetric (HalfSpinorBundle m hP 0))
    (hMinus : ComplexBundle.ContinuousHermitianMetric (HalfSpinorBundle m hP 1))
    (k : ℕ) : singularCohomology ℚ B (2 * k) :=
  letI : ComplexBundle.IsFiniteRank (HalfSpinorBundle m hP 0) :=
    isFiniteRank_associatedVector hP (complexSpinParityContRepresentation m 0)
      (continuous_complexSpinParityRepresentation m 0)
  letI : ComplexBundle.IsFiniteRank (HalfSpinorBundle m hP 1) :=
    isFiniteRank_associatedVector hP (complexSpinParityContRepresentation m 1)
      (continuous_complexSpinParityRepresentation m 1)
  ComplexBundle.globalChernCharacterComponent (HalfSpinorBundle m hP 0) hPlus k -
    ComplexBundle.globalChernCharacterComponent (HalfSpinorBundle m hP 1) hMinus k

end AssociatedCharacter

variable {m : ℕ} {B : Type u} {P : Type v} {E : B → Type u}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace B] [TopologicalSpace P]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (2 * m))) E)]
  {o : ∀ x, Orientation ℝ (E x) (Fin (2 * m))}
  [MulAction (spinGroup (realSpinorQuadraticForm m))ᵐᵒᵖ P]
  [ContinuousSMul (spinGroup (realSpinorQuadraticForm m))ᵐᵒᵖ P]
  {projection : P → B}
  [FiberBundle (EuclideanSpace ℝ (Fin (2 * m))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (2 * m))) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (2 * m))) E]
  {hm : 0 < m}
  {hP : IsPrincipalBundle (spinGroup (realSpinorQuadraticForm m)) projection}

private theorem pullback_chernCharacter_difference_eq_zero
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (E F : X → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    [ComplexBundle.IsFiniteRank E] [ComplexBundle.IsFiniteRank F]
    (hE : ComplexBundle.ContinuousHermitianMetric E)
    (hF : ComplexBundle.ContinuousHermitianMetric F)
    (f : C(Y, X))
    (e : ComplexBundle.Iso ((f : Y → X) *ᵖ E) ((f : Y → X) *ᵖ F))
    (k : ℕ) :
    singularCohomologyPullback ℚ f (2 * k)
      (globalChernCharacterComponent E hE k - globalChernCharacterComponent F hF k) = 0 := by
  let := isFiniteRank_pullback (E := E) f
  let := isFiniteRank_pullback (E := F) f
  let h := hE.pullback f
  have hleft := globalChernCharacterComponent_pullback E hE f (f *ᵖ E) h
    (ComplexBundle.Iso.refl _) k
  have hright := globalChernCharacterComponent_pullback F hF f (f *ᵖ E) h e k
  rw [map_sub]
  exact sub_eq_zero.mpr (hleft.symm.trans hright)

private def compPullbackIsoOfHom
    {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {F₀ F₁ : X → Type*}
    [∀ x, AddCommGroup (F₀ x)] [∀ x, Module ℂ (F₀ x)]
    [∀ x, AddCommGroup (F₁ x)] [∀ x, Module ℂ (F₁ x)]
    [TopologicalSpace (TotalSpace Unit F₀)] [TopologicalSpace (TotalSpace Unit F₁)]
    [ComplexBundle.IsFiniteRank F₀] [ComplexBundle.IsFiniteRank F₁]
    (p : C(Y, X)) (i : C(Z, Y))
    (c : ComplexBundle.Hom ((p : Y → X) *ᵖ F₀) ((p : Y → X) *ᵖ F₁))
    (hc : ∀ z, Function.Bijective (c.linearMap (i z))) :
    ComplexBundle.Iso ((p.comp i : Z → X) *ᵖ F₀) ((p.comp i : Z → X) *ᵖ F₁) :=
  let := isFiniteRank_pullback (E := F₀) p
  let := isFiniteRank_pullback (E := F₁) p
  let := isFiniteRank_pullback (E := (p : Y → X) *ᵖ F₀) i
  let := isFiniteRank_pullback (E := (p : Y → X) *ᵖ F₁) i
  (pullbackCompIso (E := F₀) p i).symm.trans
    (((c.pullback i).toIso hc).trans (pullbackCompIso (E := F₁) p i))

private def TopologicalSpinStructure.nonzeroBundle_halfSpinorIso
    (S : TopologicalSpinStructure m E o hm hP) :
    ComplexBundle.Iso
      (((bundleProjection (2 * m) E).comp (ContinuousMap.subtypeVal (bundleNonzero (2 * m) E)) :
        bundleNonzero (2 * m) E → B) *ᵖ (HalfSpinorBundle m hP 0))
      (((bundleProjection (2 * m) E).comp (ContinuousMap.subtypeVal (bundleNonzero (2 * m) E)) :
        bundleNonzero (2 * m) E → B) *ᵖ (HalfSpinorBundle m hP 1)) := by
  classical
  let := isFiniteRank_associatedVector hP (complexSpinParityContRepresentation m 0)
    (continuous_complexSpinParityRepresentation m 0)
  let := isFiniteRank_associatedVector hP (complexSpinParityContRepresentation m 1)
    (continuous_complexSpinParityRepresentation m 1)
  let V := EuclideanSpace ℝ (Fin (2 * m))
  let A := bundleNonzero (2 * m) E
  let p := bundleProjection (2 * m) E
  let i := ContinuousMap.subtypeVal A
  -- The supplied spin frame lift makes the original parity symbol invertible off zero.
  let c : ComplexBundle.Hom
      ((p : TotalSpace V E → B) *ᵖ (HalfSpinorBundle m hP 0))
      ((p : TotalSpace V E → B) *ᵖ (HalfSpinorBundle m hP 1)) := S.cliffordParityHom 0
  exact compPullbackIsoOfHom p i c
    (fun z ↦ S.cliffordParity_bijective z.val.proj z.val.snd z.property 0)

-- Human-verified.
-- - The Chern character of the given difference of half-spinor bundles. The review covers the
--   theorem statement and its documented mathematical correspondence.
/-- The original half-spinor difference has no Chern-character component below the real rank. -/
theorem TopologicalSpinStructure.halfSpinorCharacterComponent_eq_zero_of_lt
    (S : TopologicalSpinStructure m E o hm hP)
    (hPlus : ComplexBundle.ContinuousHermitianMetric (HalfSpinorBundle m hP 0))
    (hMinus : ComplexBundle.ContinuousHermitianMetric (HalfSpinorBundle m hP 1))
    (k : ℕ) (hk : k < m) :
    halfSpinorCharacterComponent m hP hPlus hMinus k = 0 := by
  classical
  let FPlus := HalfSpinorBundle m hP (0 : ZMod 2)
  let FMinus := HalfSpinorBundle m hP (1 : ZMod 2)
  let := isFiniteRank_associatedVector hP (complexSpinParityContRepresentation m 0)
    (continuous_complexSpinParityRepresentation m 0)
  let := isFiniteRank_associatedVector hP (complexSpinParityContRepresentation m 1)
    (continuous_complexSpinParityRepresentation m 1)
  let f := (bundleProjection (2 * m) E).comp (ContinuousMap.subtypeVal (bundleNonzero (2 * m) E))
  let e := S.nonzeroBundle_halfSpinorIso
  -- Low-degree restriction is injective by the original relative Thom cochain sequence.
  apply singularCohomologyPullback_nonzeroBundle_injective ℚ (2 * m) E
    S.integralCohomologyOrientation.rationalization (2 * k) (by omega)
  change singularCohomologyPullback ℚ f (2 * k)
    (globalChernCharacterComponent FPlus hPlus k - globalChernCharacterComponent FMinus hMinus k) =
    singularCohomologyPullback ℚ f (2 * k) 0
  have h := pullback_chernCharacter_difference_eq_zero FPlus FMinus hPlus hMinus f e k
  exact h.trans (map_zero (singularCohomologyPullback ℚ f (2 * k)).hom).symm

end AtiyahSinger
