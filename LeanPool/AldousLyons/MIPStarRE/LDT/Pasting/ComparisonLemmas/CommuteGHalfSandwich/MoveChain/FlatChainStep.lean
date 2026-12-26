/-
Copyright (c) 2026 the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu, Ruixuan Deng, Zhengfeng Ji, MIPStarRE contributors
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module

public import LeanPool.AldousLyons.MIPStarRE.LDT.Pasting.ComparisonLemmas.CommuteGHalfSandwich.MoveChain.FlatChain
public import LeanPool.AldousLyons.MIPStarRE.LDT.Pasting.ComparisonLemmas.CommuteGHalfSandwich.MoveChain.BackChain

/-!
# Section 12 pasting: half-sandwich flat-chain steps

This module proves the adjacent-edge estimates for the post-move and combined
flat chains.  These estimates are the local inputs to the final chain
composition in the proof of `commuteGHalfSandwich_core`.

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


/-! ## Flat-chain step lemmas

`postMoveFlatStep` builds the edges within the post-move phase, and
`flatChainStep` stitches the move-chain prefix and the post-move suffix
into one combined chain.
-/
private lemma commuteGHalfSandwich_postMoveFlatStep_zero
    (params : Parameters) [FieldModel params.q]
    (ψbi : QuantumState (ι × ι))
    (family : IdxPolyFamily params ι)
    (gamma zeta : Error)
    (hcom : SDDOpRel ψbi
      (uniformDistribution (SlicePairQuestion params))
      (gHatPairProductLeft params family)
      (gHatPairProductRight params family)
      (gHatCommutationError params gamma zeta))
    (i : Fin (commuteGHalfSandwichPostMoveFlatLength 0)) :
    SDDOpRel ψbi
        (uniformDistribution (MoveQ params 0))
        ((commuteGHalfSandwichPostMoveFlatFamily params family 0) i.castSucc)
        ((commuteGHalfSandwichPostMoveFlatFamily params family 0) i.succ)
        ((commuteGHalfSandwichPostMoveFlatError params gamma zeta 0) i) := by
  fin_cases i
  have hcomm0 := commuteGHalfSandwich_step_commute params ψbi family gamma zeta 0 hcom
  exact CommutativityPoints.sddOpRel_congr_outcome ψbi
    (uniformDistribution (SliceQuestion params × SliceQuestion params × PointTuple params 0))
    (commuteGHalfSandwichMoveFamily params family 0)
    (commuteGHalfSandwichCommuteFamily params family 0)
    (commuteGHalfSandwichMoveFamily params family 0)
    (commuteGHalfSandwichRecursiveTargetFamily params family 0)
    (gHatCommutationError params gamma zeta)
    (fun _ _ => rfl)
    (fun q ogs => commuteGHalfSandwich_commuteFamily_zero_eq_recursiveTarget params family
        q ogs)
    hcomm0

private lemma commuteGHalfSandwich_postMoveFlatStep_first
    (params : Parameters) [FieldModel params.q]
    (ψbi : QuantumState (ι × ι))
    (family : IdxPolyFamily params ι)
    (gamma zeta : Error)
    (hcom : SDDOpRel ψbi
      (uniformDistribution (SlicePairQuestion params))
      (gHatPairProductLeft params family)
      (gHatPairProductRight params family)
      (gHatCommutationError params gamma zeta))
    {r : ℕ} (i : Fin (commuteGHalfSandwichPostMoveFlatLength (r + 1)))
    (hi0 : i.val = 0) :
    SDDOpRel ψbi
        (uniformDistribution (MoveQ params (r + 1)))
        ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1)) i.castSucc)
        ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1)) i.succ)
        ((commuteGHalfSandwichPostMoveFlatError params gamma zeta (r + 1)) i) := by
  have hcomm1 := commuteGHalfSandwich_step_commute
      params ψbi family gamma zeta (r + 1) hcom
  have hsrc_eq :
      ∀ q ogs,
        ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1))
            i.castSucc q).outcome
          ogs =
          (commuteGHalfSandwichMoveFamily params family (r + 1) q).outcome ogs := by
    intro q ogs
    simp [commuteGHalfSandwichPostMoveFlatFamily, hi0]
  have htgt_eq :
      ∀ q ogs,
        ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1))
            i.succ q).outcome
          ogs =
          (commuteGHalfSandwichCommuteFamily params family (r + 1) q).outcome ogs := by
    intro q ogs
    simp [commuteGHalfSandwichPostMoveFlatFamily, hi0]
  simpa [commuteGHalfSandwichPostMoveFlatError, hi0] using
    (CommutativityPoints.sddOpRel_congr_outcome ψbi
      (uniformDistribution (SliceQuestion params × SliceQuestion params ×
          PointTuple params (r + 1)))
      (commuteGHalfSandwichMoveFamily params family (r + 1))
      (commuteGHalfSandwichCommuteFamily params family (r + 1))
      ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1)) i.castSucc)
      ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1)) i.succ)
      (gHatCommutationError params gamma zeta)
      (fun q ogs => (hsrc_eq q ogs).symm)
      (fun q ogs => (htgt_eq q ogs).symm)
      hcomm1)

private lemma commuteGHalfSandwich_postMoveFlatStep_second
    (params : Parameters) [FieldModel params.q]
    (ψbi : QuantumState (ι × ι))
    (family : IdxPolyFamily params ι)
    (gamma zeta : Error)
    (hsc : SDDRel ψbi
      (uniformDistribution (SliceQuestion params))
      (gHatSelfConsistencyLeftFamily params family)
      (gHatSelfConsistencyRightFamily params family)
      (gHatSelfConsistencyError zeta))
    {r : ℕ} (i : Fin (commuteGHalfSandwichPostMoveFlatLength (r + 1)))
    (hi0 : i.val ≠ 0) (hi1 : i.val = 1) :
    SDDOpRel ψbi
        (uniformDistribution (MoveQ params (r + 1)))
        ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1)) i.castSucc)
        ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1)) i.succ)
        ((commuteGHalfSandwichPostMoveFlatError params gamma zeta (r + 1)) i) := by
  have hzero := commuteGHalfSandwich_commute_to_moveBackChainFamily_zero params ψbi
    family zeta (r := r) hsc
  have hsrc_eq :
      ∀ q ogs,
        ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1))
          i.castSucc q).outcome
          ogs =
          (commuteGHalfSandwichCommuteFamily params family (r + 1) q).outcome ogs := by
    intro q ogs
    simp [commuteGHalfSandwichPostMoveFlatFamily, hi1]
  have htgt_eq :
      ∀ q ogs,
        ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1))
          i.succ q).outcome
          ogs =
          ((commuteGHalfSandwichMoveBackChainFamily params family r) 0 q).outcome
            ogs := by
    intro q ogs
    have hi2 : i.val + 1 ≠ 0 := by omega
    have hi2' : i.val + 1 ≠ 1 := by omega
    have hinner0_nat : i.val - 1 = 0 := by omega
    have hinner0 :
        (⟨i.val - 1, by
            have hi_lt : i.val < commuteGHalfSandwichPostMoveFlatLength r + 2 := by
              exact i.isLt
            omega⟩ : Fin (commuteGHalfSandwichPostMoveFlatLength r + 1)) = 0 := by
      apply Fin.ext
      simp [hinner0_nat]
    let q' : MoveQ params r :=
      (q.1, q.2.2 0, pointTupleTail q.2.2)
    let ogs' : MoveO params r :=
      (ogs.1, ogs.2.2 0, gHatTupleOutcomeTail ogs.2.2)
    have hzero_active :
        ((commuteGHalfSandwichPostMoveFlatFamily params family r) 0 q').outcome ogs' =
          (commuteGHalfSandwichMoveFamily params family r q').outcome ogs' :=
      commuteGHalfSandwich_postMoveFlatFamily_zero_active params family r q' ogs'
    have hsecond_eq :
        (commuteGHalfSandwichPrefixSecondSliceLeftFamily params family (r + 1)
          (commuteGHalfSandwichSplitSuccLiftFamily params r
            ((commuteGHalfSandwichPostMoveFlatFamily params family r) 0)) q).outcome
              ogs =
          (commuteGHalfSandwichSecondSliceLiftFamily params family r
            (commuteGHalfSandwichMoveFamily params family r) q).outcome ogs := by
      calc
        (commuteGHalfSandwichPrefixSecondSliceLeftFamily params family (r + 1)
          (commuteGHalfSandwichSplitSuccLiftFamily params r
            ((commuteGHalfSandwichPostMoveFlatFamily params family r) 0)) q).outcome ogs
            = (commuteGHalfSandwichSecondSliceLiftFamily params family r
                ((commuteGHalfSandwichPostMoveFlatFamily params family r) 0)
                  q).outcome ogs := by
                  rw [
          commuteGHalfSandwich_prefixSecondSliceLeft_splitSuccLift_eq_secondSliceLift
                  ]
        _ = (commuteGHalfSandwichSecondSliceLiftFamily params family r
              (commuteGHalfSandwichMoveFamily params family r)
              q).outcome ogs := by
            change leftTensor (ι₂ := ι)
              ((gHatIdxMeas params family q.2.1).outcome ogs.2.1) *
                (((commuteGHalfSandwichPostMoveFlatFamily params family r) 0
                  q').outcome ogs') = _
            exact congrArg
              (fun X =>
                let G := (gHatIdxMeas params family q.2.1).outcome ogs.2.1
                leftTensor (ι₂ := ι) G * X)
              hzero_active
    have hi_ne_zero : i ≠ 0 := by
      intro hi
      subst i
      exact hi0 rfl
    calc
      ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1))
          i.succ q).outcome ogs
        = (commuteGHalfSandwichPrefixSecondSliceLeftFamily params family (r + 1)
            (commuteGHalfSandwichSplitSuccLiftFamily params r
              ((commuteGHalfSandwichPostMoveFlatFamily params family r) 0)) q).outcome
            ogs := by
                conv_lhs => simp [commuteGHalfSandwichPostMoveFlatFamily, hi2, hi2']
                simp [hi_ne_zero, hinner0]
      _ = (commuteGHalfSandwichSecondSliceLiftFamily params family r
            (commuteGHalfSandwichMoveFamily params family r) q).outcome ogs := hsecond_eq
      _ = ((commuteGHalfSandwichMoveBackChainFamily params family r) 0 q).outcome
            ogs := by
            simpa using
              (commuteGHalfSandwich_moveBackChainFamily_zero_eq_secondSliceLift_moveFamily
                params family r q ogs).symm
  simpa [commuteGHalfSandwichPostMoveFlatError, hi0, hi1] using
    (CommutativityPoints.sddOpRel_congr_outcome ψbi
      (uniformDistribution (SliceQuestion params × SliceQuestion params ×
          PointTuple params (r + 1)))
      (commuteGHalfSandwichCommuteFamily params family (r + 1))
      ((commuteGHalfSandwichMoveBackChainFamily params family r) 0)
      ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1)) i.castSucc)
      ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1)) i.succ)
      (gHatSelfConsistencyError zeta)
      (fun q ogs => (hsrc_eq q ogs).symm)
      (fun q ogs => (htgt_eq q ogs).symm)
      hzero)

lemma commuteGHalfSandwich_postMoveFlatStep
    (params : Parameters) [FieldModel params.q]
    (ψbi : QuantumState (ι × ι))
    (family : IdxPolyFamily params ι)
    (gamma zeta : Error)
    (hsc : SDDRel ψbi
      (uniformDistribution (SliceQuestion params))
      (gHatSelfConsistencyLeftFamily params family)
      (gHatSelfConsistencyRightFamily params family)
      (gHatSelfConsistencyError zeta))
    (hcom : SDDOpRel ψbi
      (uniformDistribution (SlicePairQuestion params))
      (gHatPairProductLeft params family)
      (gHatPairProductRight params family)
      (gHatCommutationError params gamma zeta)) :
    ∀ r (i : Fin (commuteGHalfSandwichPostMoveFlatLength r)),
      SDDOpRel ψbi
        (uniformDistribution (MoveQ params r))
        ((commuteGHalfSandwichPostMoveFlatFamily params family r) i.castSucc)
        ((commuteGHalfSandwichPostMoveFlatFamily params family r) i.succ)
        ((commuteGHalfSandwichPostMoveFlatError params gamma zeta r) i)
  | 0, i => commuteGHalfSandwich_postMoveFlatStep_zero params ψbi family gamma zeta hcom i
  | r + 1, i => by
      by_cases hi0 : i.val = 0
      · exact commuteGHalfSandwich_postMoveFlatStep_first params ψbi family gamma zeta hcom i hi0
      · by_cases hi1 : i.val = 1
        · exact commuteGHalfSandwich_postMoveFlatStep_second
            params ψbi family gamma zeta hsc i hi0 hi1
        · let j : Fin (commuteGHalfSandwichPostMoveFlatLength r) :=
            ⟨i.val - 2, by
              have hi_lt : i.val < commuteGHalfSandwichPostMoveFlatLength r + 2 := by
                exact i.isLt
              omega⟩
          have hsmall := commuteGHalfSandwich_postMoveFlatStep params ψbi family gamma zeta hsc
              hcom r j
          have hprefix := commuteGHalfSandwich_prefixSecondSliceLeftLift params ψbi family (r + 1)
            (commuteGHalfSandwichSplitSuccLiftFamily params r
              ((commuteGHalfSandwichPostMoveFlatFamily params family r) j.castSucc))
            (commuteGHalfSandwichSplitSuccLiftFamily params r
              ((commuteGHalfSandwichPostMoveFlatFamily params family r) j.succ))
            ((commuteGHalfSandwichPostMoveFlatError params gamma zeta r) j)
            (commuteGHalfSandwich_splitSuccLift params ψbi r
              ((commuteGHalfSandwichPostMoveFlatFamily params family r) j.castSucc)
              ((commuteGHalfSandwichPostMoveFlatFamily params family r) j.succ)
              ((commuteGHalfSandwichPostMoveFlatError params gamma zeta r) j)
              hsmall)
          have hsrc_eq :
              ∀ q ogs,
                ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1))
                  i.castSucc q).outcome
                  ogs =
                  (commuteGHalfSandwichPrefixSecondSliceLeftFamily params family (r + 1)
                    (commuteGHalfSandwichSplitSuccLiftFamily params r
                      ((commuteGHalfSandwichPostMoveFlatFamily params family r) j.castSucc))
                        q).outcome ogs := by
            intro q ogs
            have hsrc_not0 : i.val ≠ 0 := hi0
            have hsrc_not1 : i.val ≠ 1 := hi1
            simp [commuteGHalfSandwichPostMoveFlatFamily, hsrc_not0, hsrc_not1, j]
          have htgt_eq :
              ∀ q ogs,
                ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1))
                  i.succ q).outcome
                  ogs =
                  (commuteGHalfSandwichPrefixSecondSliceLeftFamily params family (r + 1)
                    (commuteGHalfSandwichSplitSuccLiftFamily params r
                      ((commuteGHalfSandwichPostMoveFlatFamily params family r) j.succ))
                        q).outcome ogs := by
            intro q ogs
            have htgt_not0 : i.val + 1 ≠ 0 := by omega
            have htgt_not1 : i.val + 1 ≠ 1 := by omega
            have hi_ne_zero : i ≠ 0 := by
              intro hi
              subst i
              exact hi0 rfl
            have hj_succ :
                (j.succ : Fin (commuteGHalfSandwichPostMoveFlatLength r + 1)) =
                  ⟨i.val - 1, by
                    have hi_lt : i.val < commuteGHalfSandwichPostMoveFlatLength r + 2 := by
                      exact i.isLt
                    omega⟩ := by
              apply Fin.ext
              dsimp [j]
              omega
            calc
              ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1))
                  i.succ q).outcome ogs
                = (commuteGHalfSandwichPrefixSecondSliceLeftFamily params family (r + 1)
                    (commuteGHalfSandwichSplitSuccLiftFamily params r
                      ((commuteGHalfSandwichPostMoveFlatFamily params family r)
                        ⟨i.val - 1, by
                          have hi_lt : i.val < commuteGHalfSandwichPostMoveFlatLength r + 2 := by
                            exact i.isLt
                          omega⟩)) q).outcome ogs := by
                        conv_lhs => simp [commuteGHalfSandwichPostMoveFlatFamily, htgt_not0,
                            htgt_not1]
                        simp [hi_ne_zero]
              _ = (commuteGHalfSandwichPrefixSecondSliceLeftFamily params family (r + 1)
                    (commuteGHalfSandwichSplitSuccLiftFamily params r
                      ((commuteGHalfSandwichPostMoveFlatFamily params family r) j.succ))
                        q).outcome ogs := by
                        have hidx :
                            ((commuteGHalfSandwichPostMoveFlatFamily params family r)
                              ⟨i.val - 1, by
                                have hi_lt :
                                    i.val < commuteGHalfSandwichPostMoveFlatLength r + 2 := by
                                  exact i.isLt
                                omega⟩) =
                              ((commuteGHalfSandwichPostMoveFlatFamily params family r)
                                j.succ) := by
                                exact congrArg
                                  (fun idx =>
                                    (commuteGHalfSandwichPostMoveFlatFamily params family r) idx)
                                  hj_succ.symm
                        simp [hidx]
          simpa [commuteGHalfSandwichPostMoveFlatError, hi0, hi1, j] using
            (CommutativityPoints.sddOpRel_congr_outcome ψbi
              (uniformDistribution (SliceQuestion params × SliceQuestion params ×
                  PointTuple params (r + 1)))
              (commuteGHalfSandwichPrefixSecondSliceLeftFamily params family (r + 1)
                (commuteGHalfSandwichSplitSuccLiftFamily params r
                  ((commuteGHalfSandwichPostMoveFlatFamily params family r) j.castSucc)))
              (commuteGHalfSandwichPrefixSecondSliceLeftFamily params family (r + 1)
                (commuteGHalfSandwichSplitSuccLiftFamily params r
                  ((commuteGHalfSandwichPostMoveFlatFamily params family r) j.succ)))
              ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1)) i.castSucc)
              ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1)) i.succ)
              ((commuteGHalfSandwichPostMoveFlatError params gamma zeta r) j)
              (fun q ogs => (hsrc_eq q ogs).symm)
              (fun q ogs => (htgt_eq q ogs).symm)
              hprefix)

private lemma commuteGHalfSandwich_flatChainStep_zero
    (params : Parameters) [FieldModel params.q]
    (ψbi : QuantumState (ι × ι))
    (family : IdxPolyFamily params ι)
    (gamma zeta : Error)
    (hsc : SDDRel ψbi
      (uniformDistribution (SliceQuestion params))
      (gHatSelfConsistencyLeftFamily params family)
      (gHatSelfConsistencyRightFamily params family)
      (gHatSelfConsistencyError zeta))
    (hcom : SDDOpRel ψbi
      (uniformDistribution (SlicePairQuestion params))
      (gHatPairProductLeft params family)
      (gHatPairProductRight params family)
      (gHatCommutationError params gamma zeta)) :
    ∀ i : Fin (commuteGHalfSandwichFlatChainLength 0),
      SDDOpRel ψbi
        (uniformDistribution (MoveQ params 0))
        ((commuteGHalfSandwichFlatChainFamily params family 0) i.castSucc)
        ((commuteGHalfSandwichFlatChainFamily params family 0) i.succ)
        ((commuteGHalfSandwichFlatChainError params gamma zeta 0) i) := by
  intro i
  fin_cases i
  let izero : Fin (commuteGHalfSandwichPostMoveFlatLength 0) :=
    ⟨0, by simp [commuteGHalfSandwichPostMoveFlatLength]⟩
  have hstep :=
    commuteGHalfSandwich_postMoveFlatStep params ψbi family gamma zeta hsc hcom 0
      izero
  have htransport :
      SDDOpRel ψbi (uniformDistribution (MoveQ params 0))
        (commuteGHalfSandwichMoveSourceFamily params family 0)
        (commuteGHalfSandwichRecursiveTargetFamily params family 0)
        (commuteGHalfSandwichPostMoveFlatError params gamma zeta 0 izero) :=
    CommutativityPoints.sddOpRel_congr_outcome ψbi
      (uniformDistribution (MoveQ params 0))
      (commuteGHalfSandwichMoveFamily params family 0)
      (commuteGHalfSandwichRecursiveTargetFamily params family 0)
      (commuteGHalfSandwichMoveSourceFamily params family 0)
      (commuteGHalfSandwichRecursiveTargetFamily params family 0)
      (commuteGHalfSandwichPostMoveFlatError params gamma zeta 0 izero)
      (fun q ogs => by
        simp [commuteGHalfSandwichMoveSourceFamily, commuteGHalfSandwichMoveFamily,
          gHatHalfProductOutcomeOperator, gHatReverseHalfProductOutcomeOperator,
          leftTensor_one, leftTensor_mul_leftTensor, mul_assoc])
      (fun _ _ => rfl)
      hstep
  simpa [commuteGHalfSandwichFlatChainFamily, commuteGHalfSandwichFlatChainError,
    commuteGHalfSandwichPostMoveFlatLength, commuteGHalfSandwichPostMoveFlatFamily,
    commuteGHalfSandwichMoveChainFamily, izero] using
    htransport

lemma commuteGHalfSandwich_flatChainStep
    (params : Parameters) [FieldModel params.q]
    (ψbi : QuantumState (ι × ι))
    (family : IdxPolyFamily params ι)
    (gamma zeta : Error)
    (hsc : SDDRel ψbi
      (uniformDistribution (SliceQuestion params))
      (gHatSelfConsistencyLeftFamily params family)
      (gHatSelfConsistencyRightFamily params family)
      (gHatSelfConsistencyError zeta))
    (hcom : SDDOpRel ψbi
      (uniformDistribution (SlicePairQuestion params))
      (gHatPairProductLeft params family)
      (gHatPairProductRight params family)
      (gHatCommutationError params gamma zeta)) :
    ∀ r (i : Fin (commuteGHalfSandwichFlatChainLength r)),
      SDDOpRel ψbi
        (uniformDistribution (MoveQ params r))
        ((commuteGHalfSandwichFlatChainFamily params family r) i.castSucc)
        ((commuteGHalfSandwichFlatChainFamily params family r) i.succ)
        ((commuteGHalfSandwichFlatChainError params gamma zeta r) i)
  | 0, i => commuteGHalfSandwich_flatChainStep_zero params ψbi family gamma zeta hsc hcom i
  | r + 1, i => by
      by_cases hi : i.val < r + 1
      · let imove : Fin (r + 1) := ⟨i.val, hi⟩
        have hmove := commuteGHalfSandwich_moveChain_step params ψbi family zeta hsc (r + 1) imove
        have hsrc_eq :
            ∀ q ogs,
              ((commuteGHalfSandwichFlatChainFamily params family (r + 1))
                  i.castSucc q).outcome
                ogs =
                ((commuteGHalfSandwichMoveChainFamily params family (r + 1))
                  imove.castSucc q).outcome ogs := by
          intro q ogs
          have hsrc_le : i.val ≤ r + 1 := by omega
          conv_lhs => simp [commuteGHalfSandwichFlatChainFamily, hsrc_le]
          rfl
        have htgt_eq :
            ∀ q ogs,
              ((commuteGHalfSandwichFlatChainFamily params family (r + 1))
                  i.succ q).outcome
                ogs =
                ((commuteGHalfSandwichMoveChainFamily params family (r + 1))
                  imove.succ q).outcome ogs := by
          intro q ogs
          have htgt_le : i.val ≤ r := by omega
          conv_lhs => simp [commuteGHalfSandwichFlatChainFamily, htgt_le]
          rfl
        simpa [commuteGHalfSandwichFlatChainError, hi] using
          (CommutativityPoints.sddOpRel_congr_outcome ψbi
            (uniformDistribution (SliceQuestion params × SliceQuestion params ×
                PointTuple params (r + 1)))
            ((commuteGHalfSandwichMoveChainFamily params family (r + 1)) imove.castSucc)
            ((commuteGHalfSandwichMoveChainFamily params family (r + 1)) imove.succ)
            ((commuteGHalfSandwichFlatChainFamily params family (r + 1)) i.castSucc)
            ((commuteGHalfSandwichFlatChainFamily params family (r + 1)) i.succ)
            (gHatSelfConsistencyError zeta)
            (fun q ogs => (hsrc_eq q ogs).symm)
            (fun q ogs => (htgt_eq q ogs).symm)
            hmove)
      · have hge : r + 1 ≤ i.val := by omega
        by_cases hboundary : i.val = r + 1
        · have hcomm1 := commuteGHalfSandwich_step_commute
            params ψbi family gamma zeta (r + 1) hcom
          have hsrc_eq :
              ∀ q ogs,
                ((commuteGHalfSandwichFlatChainFamily params family (r + 1))
                  i.castSucc q).outcome
                  ogs =
                  (commuteGHalfSandwichMoveFamily params family (r + 1) q).outcome ogs := by
            intro q ogs
            have hsrc_le : i.val ≤ r + 1 := by omega
            conv_lhs => simp [commuteGHalfSandwichFlatChainFamily, hsrc_le]
            simpa [hboundary, Fin.last] using
              commuteGHalfSandwich_moveChainFamily_last params family (r + 1) q ogs
          have htgt_eq :
              ∀ q ogs,
                ((commuteGHalfSandwichFlatChainFamily params family (r + 1))
                  i.succ q).outcome
                  ogs =
                  (commuteGHalfSandwichCommuteFamily params family (r + 1) q).outcome ogs := by
            intro q ogs
            have htgt_not : ¬ i.val ≤ r := by omega
            have hone_lt : 1 < commuteGHalfSandwichPostMoveFlatLength (r + 1) + 1 := by
              rw [commuteGHalfSandwich_postMoveFlatLength_eq]
              omega
            calc
              ((commuteGHalfSandwichFlatChainFamily params family (r + 1))
                  i.succ q).outcome ogs
                = (commuteGHalfSandwichPostMoveFlatFamily params family (r + 1)
                    ⟨i.val - r, by
                      simp [hboundary]⟩ q).outcome ogs := by
                        conv_lhs => simp [commuteGHalfSandwichFlatChainFamily, htgt_not]
              _ = (commuteGHalfSandwichPostMoveFlatFamily params family (r + 1)
                    ⟨1, by exact hone_lt⟩ q).outcome ogs := by
                    have hone :
                        (⟨i.val - r, by simp [hboundary]⟩ :
                          Fin (commuteGHalfSandwichPostMoveFlatLength (r + 1) + 1)) =
                          ⟨1, by exact hone_lt⟩ := by
                      apply Fin.ext
                      simp [hboundary]
                    exact congrArg
                      (fun idx => ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1))
                  idx q).outcome ogs)
                      hone
                  _ = (commuteGHalfSandwichCommuteFamily params family (r + 1) q).outcome
                    ogs := by
                    exact
                      commuteGHalfSandwich_postMoveFlatFamily_one_active
                        params family (r := r) q ogs
          simpa [commuteGHalfSandwichFlatChainError, hi, hboundary,
            commuteGHalfSandwichPostMoveFlatError] using
            (CommutativityPoints.sddOpRel_congr_outcome ψbi
              (uniformDistribution (SliceQuestion params × SliceQuestion params ×
                  PointTuple params (r + 1)))
              (commuteGHalfSandwichMoveFamily params family (r + 1))
              (commuteGHalfSandwichCommuteFamily params family (r + 1))
              ((commuteGHalfSandwichFlatChainFamily params family (r + 1)) i.castSucc)
              ((commuteGHalfSandwichFlatChainFamily params family (r + 1)) i.succ)
              (gHatCommutationError params gamma zeta)
              (fun q ogs => (hsrc_eq q ogs).symm)
              (fun q ogs => (htgt_eq q ogs).symm)
              hcomm1)
        · let j : Fin (commuteGHalfSandwichPostMoveFlatLength (r + 1)) :=
            ⟨i.val - (r + 1), by
              have hi_lt : i.val < (r + 1) + commuteGHalfSandwichPostMoveFlatLength (r + 1) := by
                exact i.isLt
              omega⟩
          have hsmall := commuteGHalfSandwich_postMoveFlatStep params ψbi family gamma zeta hsc
              hcom (r + 1) j
          have hsrc_eq :
              ∀ q ogs,
                ((commuteGHalfSandwichFlatChainFamily params family (r + 1))
                  i.castSucc q).outcome
                  ogs =
                  ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1))
                  j.castSucc q).outcome ogs := by
            intro q ogs
            have hsrc_not : ¬ i.val ≤ r + 1 := by omega
            have hj_castSucc :
                (⟨i.val - (r + 1), by
                    exact Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩ :
                  Fin (commuteGHalfSandwichPostMoveFlatLength (r + 1) + 1)) = j.castSucc := by
              apply Fin.ext
              simp [j]
            conv_lhs => simp [commuteGHalfSandwichFlatChainFamily, hsrc_not]
            exact congrArg
              (fun idx => ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1))
                  idx q).outcome ogs)
              hj_castSucc
          have htgt_eq :
              ∀ q ogs,
                ((commuteGHalfSandwichFlatChainFamily params family (r + 1))
                  i.succ q).outcome
                  ogs =
                  ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1))
                    j.succ q).outcome ogs := by
            intro q ogs
            have htgt_not : ¬ i.val ≤ r := by omega
            have hge2 : r + 2 ≤ i.val := by omega
            have hval : i.val - r = (i.val - (r + 1)) + 1 := by
              omega
            have hj_succ :
                (⟨i.val - r, by
                    rw [hval]
                    simpa [j] using j.succ.is_lt⟩ :
                  Fin (commuteGHalfSandwichPostMoveFlatLength (r + 1) + 1)) = j.succ := by
              apply Fin.ext
              simp [j, hval]
            conv_lhs => simp [commuteGHalfSandwichFlatChainFamily, htgt_not]
            exact congrArg
              (fun idx => ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1))
                  idx q).outcome ogs)
              hj_succ
          simpa [commuteGHalfSandwichFlatChainError, hi, hboundary, j] using
            (CommutativityPoints.sddOpRel_congr_outcome ψbi
              (uniformDistribution (SliceQuestion params × SliceQuestion params ×
                  PointTuple params (r + 1)))
              ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1)) j.castSucc)
              ((commuteGHalfSandwichPostMoveFlatFamily params family (r + 1)) j.succ)
              ((commuteGHalfSandwichFlatChainFamily params family (r + 1)) i.castSucc)
              ((commuteGHalfSandwichFlatChainFamily params family (r + 1)) i.succ)
              ((commuteGHalfSandwichPostMoveFlatError params gamma zeta (r + 1)) j)
              (fun q ogs => (hsrc_eq q ogs).symm)
              (fun q ogs => (htgt_eq q ogs).symm)
              hsmall)



end MIPStarRE.LDT.Pasting
