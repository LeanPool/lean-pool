/-
Copyright (c) 2026 the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu, Ruixuan Deng, Zhengfeng Ji, MIPStarRE contributors
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module

public import LeanPool.AldousLyons.MIPStarRE.LDT.Pasting.ComparisonLemmas.CommuteGHalfSandwich.MoveChain.Chain

/-!
# Section 12 pasting: half-sandwich flat chain

This module defines the post-move and combined flat chains used after the
distinguished completed-slice factor has been moved to the right tensor
register.  The chain alternates between pairwise commutation and
self-consistency steps, with an explicit error sequence for the final
composition.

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


/-! ## Post-move flat chain and flat-chain definitions

The post-move flat chain (`postMoveFlatFamily`, `postMoveFlatError`) and the
combined flat chain (`flatChainFamily`, `flatChainError`) together with their
endpoint and summation lemmas.
-/
/-- Length of the post-move part of the flat chain. -/
@[reducible] def commuteGHalfSandwichPostMoveFlatLength : ℕ → ℕ
  | 0 => 1
  | r + 1 => commuteGHalfSandwichPostMoveFlatLength r + 2

/-- Operator-family sequence for the post-move part of the flat chain. -/
noncomputable def commuteGHalfSandwichPostMoveFlatFamily
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι) :
    (r : ℕ) → Fin (commuteGHalfSandwichPostMoveFlatLength r + 1) → IdxOpFamily
      (MoveQ params r)
      (MoveO params r)
      (ι × ι)
  | 0, i =>
      if i.val = 0 then
        commuteGHalfSandwichMoveFamily params family 0
      else
        commuteGHalfSandwichRecursiveTargetFamily params family 0
  | r + 1, i =>
      if i.val = 0 then
        commuteGHalfSandwichMoveFamily params family (r + 1)
      else if i.val = 1 then
        commuteGHalfSandwichCommuteFamily params family (r + 1)
      else
        commuteGHalfSandwichPrefixSecondSliceLeftFamily params family (r + 1)
          (commuteGHalfSandwichSplitSuccLiftFamily params r
            ((commuteGHalfSandwichPostMoveFlatFamily params family r)
                ⟨i.val - 2, by
                  have hi_lt : i.val < commuteGHalfSandwichPostMoveFlatLength r + 3 := by
                    exact i.isLt
                  omega⟩))

/-- Error sequence for the post-move flat chain. -/
noncomputable def commuteGHalfSandwichPostMoveFlatError
    (params : Parameters) [FieldModel params.q]
    (gamma zeta : Error) :
    (r : ℕ) → Fin (commuteGHalfSandwichPostMoveFlatLength r) → Error
  | 0, _ => gHatCommutationError params gamma zeta
  | r + 1, i =>
      if hi0 : i.val = 0 then
        gHatCommutationError params gamma zeta
      else if hi1 : i.val = 1 then
        gHatSelfConsistencyError zeta
      else
        commuteGHalfSandwichPostMoveFlatError params gamma zeta r
          ⟨i.val - 2, by
            have hi_lt : i.val < commuteGHalfSandwichPostMoveFlatLength r + 2 := by
              exact i.isLt
            omega⟩

lemma commuteGHalfSandwich_postMoveFlatError_sum
    (params : Parameters) [FieldModel params.q]
    (gamma zeta : Error) :
    ∀ r,
      ∑ i : Fin (commuteGHalfSandwichPostMoveFlatLength r),
        commuteGHalfSandwichPostMoveFlatError params gamma zeta r i =
          (2 : Error) * (r : Error) * zeta + ((r + 1 : ℕ) : Error)
              * gHatCommutationError params gamma zeta
  | 0 => by
      simp [commuteGHalfSandwichPostMoveFlatLength, commuteGHalfSandwichPostMoveFlatError]
  | r + 1 => by
      have hone_lt : 1 < commuteGHalfSandwichPostMoveFlatLength (r + 1) := by
        simp [commuteGHalfSandwichPostMoveFlatLength]
      change ∑ i : Fin (commuteGHalfSandwichPostMoveFlatLength r + 2),
        commuteGHalfSandwichPostMoveFlatError params gamma zeta (r + 1) i = _
      rw [Fin.sum_univ_succ]
      rw [Fin.sum_univ_succ]
      simp [commuteGHalfSandwichPostMoveFlatError,
        commuteGHalfSandwich_postMoveFlatError_sum params gamma zeta r,
        gHatSelfConsistencyError]
      ring

/-- Length of the combined move and post-move flat chain. -/
@[reducible] def commuteGHalfSandwichFlatChainLength (r : ℕ) : ℕ :=
  r + commuteGHalfSandwichPostMoveFlatLength r

/-- Operator-family sequence obtained by concatenating the move chain and the
post-move flat chain. -/
noncomputable def commuteGHalfSandwichFlatChainFamily
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι) (r : ℕ) :
    Fin (commuteGHalfSandwichFlatChainLength r + 1) → IdxOpFamily
      (MoveQ params r)
      (MoveO params r)
      (ι × ι)
  | i =>
      if hi : i.val < r + 1 then
        commuteGHalfSandwichMoveChainFamily params family r ⟨i.val, hi⟩
      else
        commuteGHalfSandwichPostMoveFlatFamily params family r
          ⟨i.val - r, by
            have hi_lt : i.val < r + commuteGHalfSandwichPostMoveFlatLength r + 1 := i.isLt
            omega⟩

/-- Error sequence for the combined flat chain. -/
noncomputable def commuteGHalfSandwichFlatChainError
    (params : Parameters) [FieldModel params.q]
    (gamma zeta : Error) (r : ℕ) :
    Fin (commuteGHalfSandwichFlatChainLength r) → Error
  | i =>
      if hi : i.val < r then
        gHatSelfConsistencyError zeta
      else
        commuteGHalfSandwichPostMoveFlatError params gamma zeta r
          ⟨i.val - r, by
            have hi_lt : i.val < r + commuteGHalfSandwichPostMoveFlatLength r := i.isLt
            omega⟩

lemma commuteGHalfSandwich_commuteFamily_zero_eq_recursiveTarget
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι)
    (q : SliceQuestion params × SliceQuestion params × PointTuple params 0)
    (ogs : GHatOutcome params × GHatOutcome params × GHatTupleOutcome params 0) :
    (commuteGHalfSandwichCommuteFamily params family 0 q).outcome
      ogs =
      (commuteGHalfSandwichRecursiveTargetFamily params family 0 q).outcome ogs := by
  simp [commuteGHalfSandwichCommuteFamily, commuteGHalfSandwichRecursiveTargetFamily,
    headTailRotatedFamily, gHatHalfProductOutcomeOperator, gHatReverseHalfProductOutcomeOperator,
    rightTensor_one,
    leftTensor_mul_leftTensor]

lemma commuteGHalfSandwich_postMoveFlatLength_eq
    (r : ℕ) :
    commuteGHalfSandwichPostMoveFlatLength r = 2 * r + 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp [commuteGHalfSandwichPostMoveFlatLength, ih, Nat.mul_add,
        Nat.add_left_comm, Nat.add_comm]

lemma commuteGHalfSandwich_secondSliceLift_recursiveTarget
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι) (r : ℕ)
    (q : MoveQ params (r + 1))
    (ogs : MoveO params (r + 1)) :
    (commuteGHalfSandwichSecondSliceLiftFamily params family r
      (commuteGHalfSandwichRecursiveTargetFamily params family r) q).outcome
        ogs =
      (commuteGHalfSandwichRecursiveTargetFamily params family (r + 1) q).outcome ogs := by
  simp [commuteGHalfSandwichSecondSliceLiftFamily,
    commuteGHalfSandwichRecursiveTargetFamily, headTailRotatedFamily,
    gHatHalfProductOutcomeOperator,
    leftTensor_mul_leftTensor, mul_assoc]

lemma commuteGHalfSandwich_postMoveFlatFamily_zero_active
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι) :
    ∀ r q ogs,
      (commuteGHalfSandwichPostMoveFlatFamily params family r 0 q).outcome
        ogs =
        (commuteGHalfSandwichMoveFamily params family r q).outcome ogs
  | 0, q, ogs => by
      simp [commuteGHalfSandwichPostMoveFlatFamily, commuteGHalfSandwichMoveFamily,
        leftTensor_mul_leftTensor]
  | r + 1, q, ogs => by
      simp [commuteGHalfSandwichPostMoveFlatFamily]

lemma commuteGHalfSandwich_postMoveFlatFamily_one_active
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι) (r : ℕ)
    (q : MoveQ params (r + 1))
    (ogs : MoveO params (r + 1)) :
    (commuteGHalfSandwichPostMoveFlatFamily params family (r + 1)
      ⟨1, by
        rw [commuteGHalfSandwich_postMoveFlatLength_eq]
        omega⟩ q).outcome
          ogs =
      (commuteGHalfSandwichCommuteFamily params family (r + 1) q).outcome ogs := by
  simp [commuteGHalfSandwichPostMoveFlatFamily]

lemma commuteGHalfSandwich_postMoveFlatFamily_last_active
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι) :
    ∀ r q ogs,
      (commuteGHalfSandwichPostMoveFlatFamily params family r
          (Fin.last (commuteGHalfSandwichPostMoveFlatLength r)) q).outcome
            ogs =
        (commuteGHalfSandwichRecursiveTargetFamily params family r q).outcome ogs
  | 0, q, ogs => by
      simp [commuteGHalfSandwichPostMoveFlatFamily, commuteGHalfSandwichPostMoveFlatLength,
        commuteGHalfSandwichRecursiveTargetFamily, headTailRotatedFamily,
        gHatHalfProductOutcomeOperator,
        leftTensor_mul_leftTensor]
  | r + 1, q, ogs => by
      let q' : SliceQuestion params × PointTuple params (r + 1) := (q.1, q.2.2)
      let ogs' : GHatOutcome params × GHatTupleOutcome params (r + 1) := (ogs.1, ogs.2.2)
      let q'' : MoveQ params r :=
        (splitSuccQuestionEquiv params r) q'
      let ogs'' : MoveO params r :=
        (splitSuccOutcomeEquiv params r) ogs'
      have hsmall :
          (commuteGHalfSandwichPostMoveFlatFamily params family r
              (Fin.last (commuteGHalfSandwichPostMoveFlatLength r)) q'').outcome ogs'' =
            (commuteGHalfSandwichRecursiveTargetFamily params family r
              q'').outcome ogs'' := by
        simpa using commuteGHalfSandwich_postMoveFlatFamily_last_active params family r
          q'' ogs''
      have hsmall' :
          (commuteGHalfSandwichPostMoveFlatFamily params family r
              ⟨2 * (r + 1) - 1, by
                rw [commuteGHalfSandwich_postMoveFlatLength_eq]
                omega⟩ q'').outcome ogs'' =
            (commuteGHalfSandwichRecursiveTargetFamily params family r q'').outcome ogs'' := by
        have hlast_idx :
            (⟨2 * (r + 1) - 1, by
                have hlt : 2 * (r + 1) - 1 < commuteGHalfSandwichPostMoveFlatLength r + 1 := by
                  rw [commuteGHalfSandwich_postMoveFlatLength_eq]
                  omega
                exact hlt⟩ : Fin (commuteGHalfSandwichPostMoveFlatLength r + 1)) =
              Fin.last (commuteGHalfSandwichPostMoveFlatLength r) := by
          ext
          simp [Fin.last, commuteGHalfSandwich_postMoveFlatLength_eq, Nat.mul_add,
             Nat.add_comm]
        simpa [hlast_idx] using hsmall
      calc
        (commuteGHalfSandwichPostMoveFlatFamily params family (r + 1)
            (Fin.last (commuteGHalfSandwichPostMoveFlatLength (r + 1))) q).outcome ogs
          = (commuteGHalfSandwichPrefixSecondSliceLeftFamily params family (r + 1)
              (commuteGHalfSandwichSplitSuccLiftFamily params r
                (commuteGHalfSandwichPostMoveFlatFamily params family r
                  ⟨2 * (r + 1) - 1, by
                    have hlt :
                        2 * (r + 1) - 1 < commuteGHalfSandwichPostMoveFlatLength r + 1 := by
                      rw [commuteGHalfSandwich_postMoveFlatLength_eq]
                      omega
                    exact hlt⟩)) q).outcome ogs := by
                have hlength_ne : commuteGHalfSandwichPostMoveFlatLength (r + 1) ≠ 1 := by
                  rw [commuteGHalfSandwich_postMoveFlatLength_eq]
                  omega
                have hindex :
                    (⟨2 * r + 1, by
                        rw [commuteGHalfSandwich_postMoveFlatLength_eq]
                        omega⟩ : Fin (commuteGHalfSandwichPostMoveFlatLength r + 1)) =
                      ⟨2 * (r + 1) - 1, by
                        rw [commuteGHalfSandwich_postMoveFlatLength_eq]
                        omega⟩ := by
                  apply Fin.ext
                  dsimp
                  omega
                simp [commuteGHalfSandwichPostMoveFlatFamily,
                  commuteGHalfSandwich_postMoveFlatLength_eq, hlength_ne, hindex]
        _ = (commuteGHalfSandwichPrefixSecondSliceLeftFamily params family (r + 1)
              (commuteGHalfSandwichSplitSuccLiftFamily params r
                (commuteGHalfSandwichRecursiveTargetFamily params family r)) q).outcome ogs := by
                change
                  leftTensor (ι₂ := ι)
                      ((gHatIdxMeas params family q.2.1).outcome ogs.2.1) *
                    ((commuteGHalfSandwichPostMoveFlatFamily params family r
                        ⟨2 * (r + 1) - 1, by
                          have hlt :
                              2 * (r + 1) - 1 < commuteGHalfSandwichPostMoveFlatLength r + 1 := by
                            rw [commuteGHalfSandwich_postMoveFlatLength_eq]
                            omega
                          exact hlt⟩ q'').outcome ogs'') =
                    leftTensor (ι₂ := ι)
                        ((gHatIdxMeas params family q.2.1).outcome ogs.2.1) *
                      ((commuteGHalfSandwichRecursiveTargetFamily params family r q'').outcome
                        ogs'')
                exact congrArg
                  (fun X =>
                    let G := (gHatIdxMeas params family q.2.1).outcome ogs.2.1
                    leftTensor (ι₂ := ι) G * X)
                  hsmall'
        _ = (commuteGHalfSandwichRecursiveTargetFamily params family (r + 1) q).outcome ogs := by
              exact (commuteGHalfSandwich_prefixSecondSliceLeft_splitSuccLift_eq_secondSliceLift
                  params family r
                (commuteGHalfSandwichRecursiveTargetFamily params family r) q ogs).trans
                  (commuteGHalfSandwich_secondSliceLift_recursiveTarget params family r q ogs)

lemma commuteGHalfSandwich_flatChainFamily_zero
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι)
    (r : ℕ) (q : MoveQ params r)
    (ogs : MoveO params r) :
    (commuteGHalfSandwichFlatChainFamily params family r 0 q).outcome
      ogs =
      (commuteGHalfSandwichMoveSourceFamily params family r q).outcome ogs := by
  simp [commuteGHalfSandwichFlatChainFamily,
    commuteGHalfSandwich_moveChainFamily_zero params family r]

lemma commuteGHalfSandwich_flatChainError_sum
    (params : Parameters) [FieldModel params.q]
    (gamma zeta : Error) :
    ∀ r,
      ∑ i : Fin (commuteGHalfSandwichFlatChainLength r),
        commuteGHalfSandwichFlatChainError params gamma zeta r i =
          4 * (r : Error) * zeta + ((r + 1 : ℕ) : Error) * gHatCommutationError params gamma zeta
  | 0 => by
      simp [commuteGHalfSandwichFlatChainLength, commuteGHalfSandwichFlatChainError,
        commuteGHalfSandwichPostMoveFlatError,
        commuteGHalfSandwichPostMoveFlatLength]
  | r + 1 => by
      have hhead : ∀ x : Fin (r + 1), (x : ℕ) ≤ r := by
        intro x
        exact Nat.le_of_lt_succ x.is_lt
      have htail : ∀ x : Fin (commuteGHalfSandwichPostMoveFlatLength (r + 1)),
          ¬ r + 1 + (x : ℕ) ≤ r := by
        intro x
        omega
      change ∑ i : Fin ((r + 1) + commuteGHalfSandwichPostMoveFlatLength (r + 1)),
        commuteGHalfSandwichFlatChainError params gamma zeta (r + 1) i = _
      rw [Fin.sum_univ_add]
      simp [commuteGHalfSandwichFlatChainError,
        commuteGHalfSandwich_postMoveFlatError_sum params gamma zeta (r + 1),
        gHatSelfConsistencyError, hhead, htail]
      ring

lemma commuteGHalfSandwich_flatChainFamily_last
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι)
    (r : ℕ) (q : MoveQ params r)
    (ogs : MoveO params r) :
    (commuteGHalfSandwichFlatChainFamily params family r
      (Fin.last (commuteGHalfSandwichFlatChainLength r)) q).outcome
        ogs =
      (commuteGHalfSandwichRecursiveTargetFamily params family r q).outcome ogs := by
  have hnot : ¬ (commuteGHalfSandwichFlatChainLength r : ℕ) < r + 1 := by
    unfold commuteGHalfSandwichFlatChainLength
    rw [commuteGHalfSandwich_postMoveFlatLength_eq]
    omega
  have hidx :
      (⟨commuteGHalfSandwichPostMoveFlatLength r, Nat.lt_succ_self _⟩ :
          Fin (commuteGHalfSandwichPostMoveFlatLength r + 1)) =
        Fin.last (commuteGHalfSandwichPostMoveFlatLength r) := by
    rfl
  calc
    (commuteGHalfSandwichFlatChainFamily params family r
        (Fin.last (commuteGHalfSandwichFlatChainLength r)) q).outcome ogs
      = (commuteGHalfSandwichPostMoveFlatFamily params family r
          (Fin.last (commuteGHalfSandwichPostMoveFlatLength r)) q).outcome ogs := by
            simp [commuteGHalfSandwichFlatChainFamily, hnot, hidx]
    _ = (commuteGHalfSandwichRecursiveTargetFamily params family r q).outcome ogs := by
          exact commuteGHalfSandwich_postMoveFlatFamily_last_active params family r q ogs



end MIPStarRE.LDT.Pasting
