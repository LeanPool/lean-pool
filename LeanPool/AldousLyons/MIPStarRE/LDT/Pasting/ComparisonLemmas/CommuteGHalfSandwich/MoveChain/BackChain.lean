/-
Copyright (c) 2026 the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu, Ruixuan Deng, Zhengfeng Ji, MIPStarRE contributors
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module

public import LeanPool.AldousLyons.MIPStarRE.LDT.Pasting.ComparisonLemmas.CommuteGHalfSandwich.MoveChain.Chain

/-!
# Section 12 pasting: half-sandwich move-back chain

This module contains the reverse part of the finite commutation chain used in
`lem:commute-g-half-sandwich`.  After the initial move chain and the flat
post-move comparison, these families bring the leading completed-slice
measurement back to the position required by the rotated half-sandwich endpoint.

## References

- `references/ldt-paper/ld-pasting.tex`
- `blueprint/src/chapter/ch09_pasting.tex`
-/

@[expose] public section

namespace MIPStarRE.LDT.Pasting

open MIPStarRE.LDT
open MIPStarRE.LDT.ExpansionHypercubeGraph
open MIPStarRE.LDT.CommutativityPoints
open scoped BigOperators MatrixOrder Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]


/-! ## Move-back chain

The `moveBackChainFamily` and its endpoint lemmas reverse the commutation to
bring the leading `Ghat` back into position.
-/

/-- Reverse the move-chain indexing so that the leading completed-slice factor
is moved back through the product. -/
noncomputable def commuteGHalfSandwichMoveBackChainFamily
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι) (r : ℕ) :
    Fin (r + 1) → IdxOpFamily
      (MoveQ params (r + 1))
      (MoveO params (r + 1))
      (ι × ι)
  | i =>
      commuteGHalfSandwichSecondSliceLiftFamily params family r
        ((commuteGHalfSandwichMoveChainFamily params family r)
          ⟨r - i.val, by omega⟩)

lemma commuteGHalfSandwich_secondSliceLift_moveFamily_eq_swappedFrontMoveStepMid
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι) (r : ℕ)
    (q : MoveQ params (r + 1))
    (ogs : MoveO params (r + 1)) :
    (commuteGHalfSandwichSecondSliceLiftFamily params family r
      (commuteGHalfSandwichMoveFamily params family r) q).outcome
        ogs =
      (commuteGHalfSandwichMoveStepMidFamily params family r
        ((moveTailSwappedFrontQuestionEquiv params r) q)).outcome
        ((moveTailSwappedFrontOutcomeEquiv params r) ogs) := by
  let A := (gHatIdxMeas params family q.2.1).outcome ogs.2.1
  let B := (gHatIdxMeas params family q.1).outcome ogs.1
  let G := (gHatIdxMeas params family (q.2.2 0)).outcome (ogs.2.2 0)
  let T := gHatReverseHalfProductOutcomeOperator params family r
    (pointTupleTail q.2.2) (gHatTupleOutcomeTail ogs.2.2)
  calc
    (commuteGHalfSandwichSecondSliceLiftFamily params family r
      (commuteGHalfSandwichMoveFamily params family r) q).outcome ogs
      = leftTensor (ι₂ := ι) A *
          (leftTensor (ι₂ := ι) (B * G) * rightTensor (ι₁ := ι) T) := by
            simp [commuteGHalfSandwichSecondSliceLiftFamily, commuteGHalfSandwichMoveFamily,
              A, B, G, T, leftTensor_mul_leftTensor]
    _ =
        (leftTensor (ι₂ := ι) A * leftTensor (ι₂ := ι) (B * G)) *
          rightTensor (ι₁ := ι) T := by
          simp [mul_assoc]
    _ = leftTensor (ι₂ := ι) (A * (B * G)) * rightTensor (ι₁ := ι) T := by
          rw [leftTensor_mul_leftTensor]
    _ = (commuteGHalfSandwichMoveStepMidFamily params family r
          ((moveTailSwappedFrontQuestionEquiv params r) q)).outcome
          ((moveTailSwappedFrontOutcomeEquiv params r) ogs) := by
            simp [commuteGHalfSandwichMoveStepMidFamily,
              moveTailSwappedFrontQuestionEquiv, moveTailSwappedFrontOutcomeEquiv,
              moveTailQuestionEquiv, moveTailOutcomeEquiv,
              swappedFrontQuestionEquiv, swappedFrontOutcomeEquiv,
              A, B, G, T, leftTensor_mul_leftTensor, mul_assoc]

lemma commuteGHalfSandwich_commute_eq_swappedFrontMoveStepTarget
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι) (r : ℕ)
    (q : MoveQ params (r + 1))
    (ogs : MoveO params (r + 1)) :
    (commuteGHalfSandwichCommuteFamily params family (r + 1) q).outcome
      ogs =
      (commuteGHalfSandwichMoveStepTargetFamily params family r
        ((moveTailSwappedFrontQuestionEquiv params r) q)).outcome
        ((moveTailSwappedFrontOutcomeEquiv params r) ogs) := by
  simp [commuteGHalfSandwichCommuteFamily,
    moveTailSwappedFrontQuestionEquiv, moveTailSwappedFrontOutcomeEquiv,
    moveTailQuestionEquiv, moveTailOutcomeEquiv,
    swappedFrontQuestionEquiv, swappedFrontOutcomeEquiv,
    commuteGHalfSandwichMoveStepTargetFamily,
    gHatReverseHalfProductOutcomeOperator, leftTensor_mul_leftTensor,
    rightTensor_mul_rightTensor, mul_assoc]

lemma commuteGHalfSandwich_commute_to_moveBackChainFamily_zero
    (params : Parameters) [FieldModel params.q]
    (ψbi : QuantumState (ι × ι))
    (family : IdxPolyFamily params ι)
    (zeta : Error) {r : ℕ}
    (hsc : SDDRel ψbi
      (uniformDistribution (SliceQuestion params))
      (gHatSelfConsistencyLeftFamily params family)
      (gHatSelfConsistencyRightFamily params family)
      (gHatSelfConsistencyError zeta)) :
    SDDOpRel ψbi
      (uniformDistribution (MoveQ params (r + 1)))
      (commuteGHalfSandwichCommuteFamily params family (r + 1))
      ((commuteGHalfSandwichMoveBackChainFamily params family r) 0)
      (gHatSelfConsistencyError zeta) := by
  have htargetMid :
      SDDOpRel ψbi
        (uniformDistribution (MoveTailQ params r))
        (commuteGHalfSandwichMoveStepTargetFamily params family r)
        (commuteGHalfSandwichMoveStepMidFamily params family r)
        (gHatSelfConsistencyError zeta) :=
    Preliminaries.sddOpRel_symm ψbi
      (uniformDistribution (MoveTailQ params r))
      (commuteGHalfSandwichMoveStepMidFamily params family r)
      (commuteGHalfSandwichMoveStepTargetFamily params family r)
      (gHatSelfConsistencyError zeta)
      (commuteGHalfSandwich_moveStepMid_toTarget params ψbi family zeta r hsc)
  have hq :=
    (sddOpRel_uniform_equiv (moveTailSwappedFrontQuestionEquiv params r).symm ψbi
      (commuteGHalfSandwichMoveStepTargetFamily params family r)
      (commuteGHalfSandwichMoveStepMidFamily params family r)
      (gHatSelfConsistencyError zeta)).1 htargetMid
  have ho := CommutativityPoints.sddOpRel_reindex (moveTailSwappedFrontOutcomeEquiv params r).symm
    ψbi
    (uniformDistribution (MoveQ params (r + 1)))
    (fun q => commuteGHalfSandwichMoveStepTargetFamily params family r
      ((moveTailSwappedFrontQuestionEquiv params r) q))
    (fun q => commuteGHalfSandwichMoveStepMidFamily params family r
      ((moveTailSwappedFrontQuestionEquiv params r) q))
    (gHatSelfConsistencyError zeta)
    hq
  exact CommutativityPoints.sddOpRel_congr_outcome ψbi
    (uniformDistribution (MoveQ params (r + 1)))
    _ _
    (commuteGHalfSandwichCommuteFamily params family (r + 1))
    ((commuteGHalfSandwichMoveBackChainFamily params family r) 0)
    (gHatSelfConsistencyError zeta)
    (fun q ogs => by
      simpa using
        (commuteGHalfSandwich_commute_eq_swappedFrontMoveStepTarget params family r q ogs).symm)
    (fun q ogs => by
      let q' : MoveQ params r :=
        (q.1, q.2.2 0, pointTupleTail q.2.2)
      let ogs' : MoveO params r :=
        (ogs.1, ogs.2.2 0, gHatTupleOutcomeTail ogs.2.2)
      have hlast :
          (commuteGHalfSandwichMoveBackChainFamily params family r 0 q).outcome
            ogs =
            (commuteGHalfSandwichSecondSliceLiftFamily params family r
              (commuteGHalfSandwichMoveFamily params family r) q).outcome ogs := by
        let G := (gHatIdxMeas params family q.2.1).outcome ogs.2.1
        have hidx : (⟨r - (0 : Fin (r + 1)).val, by omega⟩ : Fin (r + 1)) =
            Fin.last r := by
          ext
          simp
        calc
          (commuteGHalfSandwichMoveBackChainFamily params family r 0 q).outcome ogs
            = leftTensor (ι₂ := ι) G *
                (commuteGHalfSandwichMoveChainFamily params family r
                  (⟨r - (0 : Fin (r + 1)).val, by omega⟩ : Fin (r + 1)) q').outcome
                  ogs' := by
                  simp [commuteGHalfSandwichMoveBackChainFamily,
                    commuteGHalfSandwichSecondSliceLiftFamily, q', ogs', G]
          _ = leftTensor (ι₂ := ι) G *
                (commuteGHalfSandwichMoveChainFamily params family r (Fin.last r) q').outcome
                  ogs' := by
                  rw [hidx]
          _ = leftTensor (ι₂ := ι) G *
                (commuteGHalfSandwichMoveFamily params family r q').outcome ogs' := by
                  exact congrArg (fun X => leftTensor (ι₂ := ι) G * X)
                    (commuteGHalfSandwich_moveChainFamily_last params family r q' ogs')
          _ = (commuteGHalfSandwichSecondSliceLiftFamily params family r
                (commuteGHalfSandwichMoveFamily params family r) q).outcome ogs := by
                rfl
      calc
        (commuteGHalfSandwichMoveStepMidFamily params family r
          ((moveTailSwappedFrontQuestionEquiv params r) q)).outcome
          ((moveTailSwappedFrontOutcomeEquiv params r) ogs)
            = (commuteGHalfSandwichSecondSliceLiftFamily params family r
                (commuteGHalfSandwichMoveFamily params family r) q).outcome ogs := by
                  exact (commuteGHalfSandwich_secondSliceLift_moveFamily_eq_swappedFrontMoveStepMid
                    params family r q ogs).symm
        _ = (commuteGHalfSandwichMoveBackChainFamily params family r 0 q).outcome ogs := by
              simpa using hlast.symm)
    ho

lemma commuteGHalfSandwich_moveBackChainFamily_zero_eq_secondSliceLift_moveFamily
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι) (r : ℕ)
    (q : MoveQ params (r + 1))
    (ogs : MoveO params (r + 1)) :
    (commuteGHalfSandwichMoveBackChainFamily params family r 0 q).outcome
      ogs =
      (commuteGHalfSandwichSecondSliceLiftFamily params family r
        (commuteGHalfSandwichMoveFamily params family r) q).outcome ogs := by
  let q' : MoveQ params r :=
    (q.1, q.2.2 0, pointTupleTail q.2.2)
  let ogs' : MoveO params r :=
    (ogs.1, ogs.2.2 0, gHatTupleOutcomeTail ogs.2.2)
  let G := (gHatIdxMeas params family q.2.1).outcome ogs.2.1
  have hidx : (⟨r - (0 : Fin (r + 1)).val, by omega⟩ : Fin (r + 1)) =
      Fin.last r := by
    ext
    simp
  calc
    (commuteGHalfSandwichMoveBackChainFamily params family r 0 q).outcome ogs
      = leftTensor (ι₂ := ι) G *
          (commuteGHalfSandwichMoveChainFamily params family r
            (⟨r - (0 : Fin (r + 1)).val, by omega⟩ : Fin (r + 1)) q').outcome ogs' := by
            simp [commuteGHalfSandwichMoveBackChainFamily,
              commuteGHalfSandwichSecondSliceLiftFamily, q', ogs', G]
    _ = leftTensor (ι₂ := ι) G *
          (commuteGHalfSandwichMoveChainFamily params family r (Fin.last r) q').outcome
            ogs' := by
            rw [hidx]
    _ = leftTensor (ι₂ := ι) G *
          (commuteGHalfSandwichMoveFamily params family r q').outcome ogs' := by
            exact congrArg (fun X => leftTensor (ι₂ := ι) G * X)
              (commuteGHalfSandwich_moveChainFamily_last params family r q' ogs')
    _ = (commuteGHalfSandwichSecondSliceLiftFamily params family r
          (commuteGHalfSandwichMoveFamily params family r) q).outcome ogs := by
            rfl



end MIPStarRE.LDT.Pasting
