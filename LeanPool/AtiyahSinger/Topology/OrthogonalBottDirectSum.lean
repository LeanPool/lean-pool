/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Algebra.OrthogonalDirectSum
public import LeanPool.AtiyahSinger.Topology.EquivariantBottNaturality
public import LeanPool.AtiyahSinger.Topology.EquivariantBottProduct
public import LeanPool.AtiyahSinger.Topology.EquivariantDifferentGroupProduct

/-!
# Orthogonal block restriction and the original Bott external product

Public module ID: M1975.

ASI I uses equation (2.6), p.494, inside Proposition (4.4), pp.504--505.
The class is the original SG wedge-minus-contraction exterior Bott class.
It is first restricted along the actual orthogonal direct-sum inclusion,
then pulled back by the specified inverse of finAddEquivProd. The result is
the existing different-group external product of the two original Bott classes.

All actions on the product-group domains are the existing native compHom
restrictions. No fresh Bott generator, action, K quotient or compact-control
model is introduced. The human proof retains the ordered exterior map and
the established reciprocal-cutoff/negative-square SG comparison. The product
of the two enlarged controls is kept throughout that comparison. Both ranks
may be zero. This is a topological class equality; it assumes no index formula.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open ComplexBundle

private theorem orthogonalRestriction_smulCommClass {G : Type*} [Monoid G]
    (r : ℕ) (φ : G →* Matrix.orthogonalGroup (Fin r) ℝ) :
    letI := DistribMulAction.compHom (EuclideanSpace ℂ (Fin r)) φ
    SMulCommClass G ℂ (EuclideanSpace ℂ (Fin r)) := by
  let := DistribMulAction.compHom (EuclideanSpace ℂ (Fin r)) φ
  exact ⟨fun g c x ↦ (orthogonalComplexificationRepresentation r (φ g)).map_smul c x⟩

/-- Restricting the native orthogonal complexification preserves joint continuity. -/
theorem orthogonalRestriction_continuousSMul {G : Type*} [Monoid G] [TopologicalSpace G]
    (r : ℕ) (φ : G →ₜ* Matrix.orthogonalGroup (Fin r) ℝ) :
    letI := DistribMulAction.compHom (EuclideanSpace ℂ (Fin r)) φ.toMonoidHom
    ContinuousSMul G (EuclideanSpace ℂ (Fin r)) :=
  MulAction.continuousSMul_compHom (X := EuclideanSpace ℂ (Fin r)) (f := φ.toMonoidHom) φ.continuous

private theorem orthogonalRestriction_unitary {G : Type*} [Monoid G]
    (r : ℕ) (φ : G →* Matrix.orthogonalGroup (Fin r) ℝ) :
    letI := MulAction.compHom (EuclideanSpace ℂ (Fin r)) φ
    ∀ (g : G) (x y : EuclideanSpace ℂ (Fin r)),
      inner ℂ (g • x) (g • y) = inner ℂ x y := by
  intro g x y
  exact orthogonalComplexification_unitary r (φ g) x y

private theorem equivariantExteriorBottClass_externalProduct_of_equiv
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {V W U : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V]
    [DistribMulAction G W] [SMulCommClass G ℂ W] [ContinuousSMul G W]
    [DistribMulAction G U] [SMulCommClass G ℂ U] [ContinuousSMul G U]
    (hV : ∀ (g : G) (x y : V), inner ℂ (g • x) (g • y) = inner ℂ x y)
    (hW : ∀ (g : G) (x y : W), inner ℂ (g • x) (g • y) = inner ℂ x y)
    (hU : ∀ (g : G) (x y : U), inner ℂ (g • x) (g • y) = inner ℂ x y)
    (c : (V × W) ≃L[ℂ] U) (hc : ∀ (g : G) (x : V × W), c (g • x) = g • c x) :
    letI := FiniteDimensional.proper ℂ V
    letI := FiniteDimensional.proper ℂ W
    equivariantSupportTripleKZeroPullback ⟨c, c.continuous⟩ hc c.toHomeomorph.isProperMap
      (equivariantExteriorBottClass hU) =
    equivariantSupportKZeroExternalProduct
      (equivariantExteriorBottClass hV) (equivariantExteriorBottClass hW) := by
  let := FiniteDimensional.proper ℂ V
  let := FiniteDimensional.proper ℂ W
  have hsum (g : G) (x y : WithLp 2 (V × W)) :
      inner ℂ (g • x) (g • y) = inner ℂ x y :=
    congrArg₂ (fun a b : ℂ ↦ a + b)
      (hV g (WithLp.ofLp x).1 (WithLp.ofLp y).1)
      (hW g (WithLp.ofLp x).2 (WithLp.ofLp y).2)
  let e := (WithLp.prodContinuousLinearEquiv 2 ℂ V W).symm
  let t : WithLp 2 (V × W) ≃L[ℂ] U := e.symm.trans c
  have ht (g : G) (x : WithLp 2 (V × W)) : t (g • x) = g • t x :=
    hc g (WithLp.ofLp x)
  -- The specified finite coordinates compare the same unitary exterior classes.
  have hnatural := equivariantExteriorBottClass_natural hsum hU t ht
  have hproduct := equivariantExteriorBottClass_prod hV hW
  let asHilbert : C(V × W, WithLp 2 (V × W)) := ⟨e, e.continuous⟩
  have he (g : G) (x : V × W) : asHilbert (g • x) = g • asHilbert x := rfl
  let firstPullback := equivariantSupportTripleKZeroPullback asHilbert he e.toHomeomorph.isProperMap
  have hproduct' := (congrArg firstPullback hnatural).trans hproduct
  have hcomp := equivariantSupportTripleKZeroPullback_comp
    (⟨t, t.continuous⟩ : C(WithLp 2 (V × W), U))
    asHilbert ht he t.toHomeomorph.isProperMap e.toHomeomorph.isProperMap
  have hvalue := congrArg (fun f ↦ f (equivariantExteriorBottClass hU)) hcomp
  exact hvalue.trans hproduct'

/-- Actual binary orthogonal restriction identifies the original Bott class with the
different-group external product in the specified complex coordinates. -/
theorem orthogonalExteriorBottClass_directSum (p q : ℕ) :
    let := compactSpace_orthogonalGroup p
    let := compactSpace_orthogonalGroup q
    let : DistribMulAction
        (Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ)
        (EuclideanSpace ℂ (Fin p)) :=
      DistribMulAction.compHom _ (ContinuousMonoidHom.fst
        (Matrix.orthogonalGroup (Fin p) ℝ) (Matrix.orthogonalGroup (Fin q) ℝ)).toMonoidHom
    let : ContinuousSMul
        (Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ)
        (EuclideanSpace ℂ (Fin p)) :=
      orthogonalRestriction_continuousSMul p (ContinuousMonoidHom.fst _ _)
    let : DistribMulAction
        (Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ)
        (EuclideanSpace ℂ (Fin q)) :=
      DistribMulAction.compHom _ (ContinuousMonoidHom.snd
        (Matrix.orthogonalGroup (Fin p) ℝ) (Matrix.orthogonalGroup (Fin q) ℝ)).toMonoidHom
    let : ContinuousSMul
        (Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ)
        (EuclideanSpace ℂ (Fin q)) :=
      orthogonalRestriction_continuousSMul q (ContinuousMonoidHom.snd _ _)
    let : DistribMulAction
        (Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ)
        (EuclideanSpace ℂ (Fin (p + q))) :=
      DistribMulAction.compHom _ (orthogonalDirectSumInclusion p q).toMonoidHom
    let : ContinuousSMul
        (Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ)
        (EuclideanSpace ℂ (Fin (p + q))) :=
      orthogonalRestriction_continuousSMul (p + q) (orthogonalDirectSumInclusion p q)
    let e := (EuclideanSpace.finAddEquivProd (𝕜 := ℂ) (n := p) (m := q)).symm
    equivariantSupportTripleKZeroPullback ⟨e, e.continuous⟩
        (orthogonalDirectSumInclusion_complexification p q) e.toHomeomorph.isProperMap
        (equivariantSupportTripleKZeroRestrict (orthogonalDirectSumInclusion p q)
          (equivariantExteriorBottClass (orthogonalComplexification_unitary (p + q)))) =
      equivariantSupportKZeroDifferentGroupExternalProduct
        (equivariantExteriorBottClass (orthogonalComplexification_unitary p))
        (equivariantExteriorBottClass (orthogonalComplexification_unitary q)) := by
  /- Stage 1: equivariantExteriorBottClass_restrict identifies the left
  input with the same original exterior construction on the restricted
  complexification of R^(p+q). All parity bundles, the SG boundary and
  the singleton zero control are retained. Inflate the original p and q
  representations along the two actual product projections.
  Stage 2: use the original Hilbert direct sum WithLp 2 (C^p times C^q).
  Its complex-linear map into C^(p+q) is finAddEquivProd.symm composed
  with WithLp.prodContinuousLinearEquiv. The block-action equality above
  gives its actual equivariance. Apply equivariantExteriorBottClass_natural
  to these two original invariant Hermitian metrics. This step uses the
  full proper linear homeomorphism, not a properness claim for a projection.
  Stage 3: apply equivariantExteriorBottClass_prod to the two inflated
  representations in their given order. Its human proof retains the
  ordered exterior tensor map, the product of enlarged invariant compact
  controls, and the common-control reciprocal homotopy. The odd-odd source
  sign is essential when passing from the reciprocal positive-square
  blocks to the original negative-square SG boundary; no raw boundary
  matrices are silently identified.
  Stage 4: combine the same proper pullbacks. Restriction along fst and
  snd of the two original Bott classes is exactly the definition of
  equivariantSupportKZeroDifferentGroupExternalProduct. This yields the
  displayed equality on the original product carrier with its independent
  action, including either zero rank. No Bott inverse, point index, or
  target Atiyah--Singer formula enters the argument. -/
  intro _ _ firstAction _ secondAction _ sumAction _ c
  let G := Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ
  let V := EuclideanSpace ℂ (Fin p)
  let W := EuclideanSpace ℂ (Fin q)
  let U := EuclideanSpace ℂ (Fin (p + q))
  let fst := ContinuousMonoidHom.fst
    (Matrix.orthogonalGroup (Fin p) ℝ) (Matrix.orthogonalGroup (Fin q) ℝ)
  let snd := ContinuousMonoidHom.snd
    (Matrix.orthogonalGroup (Fin p) ℝ) (Matrix.orthogonalGroup (Fin q) ℝ)
  let : @SMulCommClass G ℂ V firstAction.toMulAction.toSMul _ :=
    orthogonalRestriction_smulCommClass p fst.toMonoidHom
  let : @SMulCommClass G ℂ W secondAction.toMulAction.toSMul _ :=
    orthogonalRestriction_smulCommClass q snd.toMonoidHom
  let : @SMulCommClass G ℂ U sumAction.toMulAction.toSMul _ :=
    orthogonalRestriction_smulCommClass (p + q) (orthogonalDirectSumInclusion p q).toMonoidHom
  have hV := orthogonalRestriction_unitary p fst.toMonoidHom
  have hW := orthogonalRestriction_unitary q snd.toMonoidHom
  have hU := orthogonalRestriction_unitary (p + q) (orthogonalDirectSumInclusion p q).toMonoidHom
  have hproduct := equivariantExteriorBottClass_externalProduct_of_equiv
    hV hW hU c (orthogonalDirectSumInclusion_complexification p q)
  let directPullback : EquivariantSupportTripleKZero G U →+
      EquivariantSupportTripleKZero G (V × W) :=
    equivariantSupportTripleKZeroPullback ⟨c, c.continuous⟩
      (orthogonalDirectSumInclusion_complexification p q) c.toHomeomorph.isProperMap
  have hsumRestrict := equivariantExteriorBottClass_restrict
    (orthogonalComplexification_unitary (p + q)) (orthogonalDirectSumInclusion p q)
  have hleftRestrict := equivariantExteriorBottClass_restrict
    (orthogonalComplexification_unitary p) fst
  have hrightRestrict := equivariantExteriorBottClass_restrict
    (orthogonalComplexification_unitary q) snd
  have hright := congrArg₂ (fun a b ↦ equivariantSupportKZeroExternalProduct a b)
    hleftRestrict hrightRestrict
  exact (congrArg directPullback hsumRestrict).trans (hproduct.trans hright.symm)

end AtiyahSinger
