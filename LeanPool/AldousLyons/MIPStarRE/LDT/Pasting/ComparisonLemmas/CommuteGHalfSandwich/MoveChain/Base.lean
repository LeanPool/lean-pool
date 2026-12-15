/-
Copyright (c) 2026 the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu, Ruixuan Deng, Zhengfeng Ji, MIPStarRE contributors
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module

public import LeanPool.AldousLyons.MIPStarRE.LDT.Pasting.ComparisonLemmas.CommuteGHalfSandwich.Setup.StepLemmas.Split
public import LeanPool.AldousLyons.MIPStarRE.LDT.Pasting.ComparisonLemmas.CommuteGHalfSandwich.Setup.StepLemmas.Move

/-!
# Section 12 pasting: half-sandwich move-chain base

This module introduces the question and outcome types used by the finite
commutation chain in `lem:commute-g-half-sandwich`.  It also defines the first
recursive target family and proves the equivalence between the source
split-successor comparison and the first move-chain comparison.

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

/-! ## Recursive target family and the split-succ equivalence

These are the basic building blocks for the half-sandwich commutation chain:
type abbreviations, the recursive target family, and the split-succ equivalence
(`split_succ_iff`) plus the prefix-second-slice-left lemma.
-/
/-- Questions for the move-chain state with two distinguished slice coordinates
and an `r`-tuple tail. -/
abbrev MoveQ (params : Parameters) (r : ℕ) :=
  SliceQuestion params × SliceQuestion params × PointTuple params r

/-- Outcomes matching `MoveQ`: two distinguished completed-slice outcomes and
an `r`-tuple tail. -/
abbrev MoveO (params : Parameters) [FieldModel params.q] (r : ℕ) :=
  GHatOutcome params × GHatOutcome params × GHatTupleOutcome params r

/-- Questions for the move-chain step after exposing the first tail coordinate. -/
abbrev MoveTailQ (params : Parameters) (r : ℕ) :=
  SliceQuestion params × SliceQuestion params × SliceQuestion params × PointTuple params r

/-- Outcomes for `MoveTailQ`, with three distinguished completed-slice
outcomes and an `r`-tuple tail. -/
abbrev MoveTailO (params : Parameters) [FieldModel params.q] (r : ℕ) :=
  GHatOutcome params × GHatOutcome params × GHatOutcome params × GHatTupleOutcome params r

/-- The recursive target family obtained after one distinguished factor has
been moved into the rotated half-product. -/
noncomputable def commuteGHalfSandwichRecursiveTargetFamily
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι) (r : ℕ) :
    IdxOpFamily (MoveQ params r)
      (MoveO params r)
      (ι × ι) :=
  fun q =>
    { outcome := fun ogs =>
        leftTensor (ι₂ := ι) ((gHatIdxMeas params family q.2.1).outcome ogs.2.1) *
          (headTailRotatedFamily params family r (q.1, q.2.2)).outcome (ogs.1, ogs.2.2)
      total := 0 }

lemma commuteGHalfSandwich_recursiveTarget_eq_split
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι) (r : ℕ)
    (q : MoveQ params r)
    (ogs : MoveO params r) :
    (commuteGHalfSandwichRecursiveTargetFamily params family r q).outcome
      ogs =
      (headTailRotatedFamily params family (r + 1) (q.1, Fin.cons q.2.1 q.2.2)).outcome
        (ogs.1, Fin.cons ogs.2.1 ogs.2.2) := by
  let A := (gHatIdxMeas params family q.2.1).outcome ogs.2.1
  let T := gHatHalfProductOutcomeOperator params family r q.2.2 ogs.2.2
  let G := (gHatIdxMeas params family q.1).outcome ogs.1
  have htail :
      T = gHatHalfProductOutcomeOperator params family r
        (pointTupleTail (Fin.cons q.2.1 q.2.2))
        (gHatTupleOutcomeTail (Fin.cons ogs.2.1 ogs.2.2)) := by
    rfl
  calc
    (commuteGHalfSandwichRecursiveTargetFamily params family r q).outcome ogs
      = leftTensor (ι₂ := ι) (A * (T * G)) := by
          simp [commuteGHalfSandwichRecursiveTargetFamily, headTailRotatedFamily,
            A, T, G, leftTensor_mul_leftTensor]
    _ = leftTensor (ι₂ := ι)
          (A * (gHatHalfProductOutcomeOperator params family r
            (pointTupleTail (Fin.cons q.2.1 q.2.2))
            (gHatTupleOutcomeTail (Fin.cons ogs.2.1 ogs.2.2)) * G)) := by
              exact congrArg (fun X => leftTensor (ι₂ := ι) (A * (X * G))) htail.symm
    _ = (headTailRotatedFamily params family (r + 1) (q.1, Fin.cons q.2.1 q.2.2)).outcome
          (ogs.1, Fin.cons ogs.2.1 ogs.2.2) := by
            simp [headTailRotatedFamily, A, G, gHatHalfProductOutcomeOperator,
               leftTensor_mul_leftTensor, mul_assoc]

lemma commuteGHalfSandwich_split_succ_iff
    (params : Parameters) [FieldModel params.q]
    (ψbi : QuantumState (ι × ι))
    (family : IdxPolyFamily params ι) (r : ℕ) (δ : Error) :
    SDDOpRel ψbi
      (uniformDistribution (SliceQuestion params × PointTuple params (r + 1)))
      (headTailOrderedFamily params family (r + 1))
      (headTailRotatedFamily params family (r + 1))
      δ ↔
    SDDOpRel ψbi
      (uniformDistribution (MoveQ params r))
      (commuteGHalfSandwichMoveSourceFamily params family r)
      (commuteGHalfSandwichRecursiveTargetFamily params family r)
      δ := by
  constructor
  · intro h
    have hq :=
      (sddOpRel_uniform_equiv (splitSuccQuestionEquiv params r) ψbi
        (headTailOrderedFamily params family (r + 1))
        (headTailRotatedFamily params family (r + 1)) δ).1 h
    have ho := CommutativityPoints.sddOpRel_reindex (splitSuccOutcomeEquiv params r)
      ψbi
      (uniformDistribution (MoveQ params r))
      (fun q =>
        headTailOrderedFamily params family (r + 1) ((splitSuccQuestionEquiv params r).symm q))
      (fun q =>
        headTailRotatedFamily params family (r + 1) ((splitSuccQuestionEquiv params r).symm q))
      δ hq
    exact CommutativityPoints.sddOpRel_congr_outcome ψbi
      (uniformDistribution (MoveQ params r))
      _ _
      (commuteGHalfSandwichMoveSourceFamily params family r)
      (commuteGHalfSandwichRecursiveTargetFamily params family r)
      δ
      (fun q ogs => by
        simpa [splitSuccQuestionEquiv, splitSuccOutcomeEquiv] using
          (commuteGHalfSandwich_moveSource_eq_split params family r
            q
            ogs).symm)
      (fun q ogs => by
        simpa [splitSuccQuestionEquiv, splitSuccOutcomeEquiv] using
          (commuteGHalfSandwich_recursiveTarget_eq_split params family r
            q
            ogs).symm)
      ho
  · intro h
    have ho := CommutativityPoints.sddOpRel_reindex (splitSuccOutcomeEquiv params r).symm
      ψbi
      (uniformDistribution (MoveQ params r))
      (commuteGHalfSandwichMoveSourceFamily params family r)
      (commuteGHalfSandwichRecursiveTargetFamily params family r)
      δ h
    have hq := CommutativityPoints.sddOpRel_congr_outcome ψbi
      (uniformDistribution (MoveQ params r))
      _ _
      (fun q =>
        headTailOrderedFamily params family (r + 1) ((splitSuccQuestionEquiv params r).symm q))
      (fun q =>
        headTailRotatedFamily params family (r + 1) ((splitSuccQuestionEquiv params r).symm q))
      δ
      (fun q ogs => by
        have hogs : (ogs.1, Fin.cons (ogs.2 0) (gHatTupleOutcomeTail ogs.2)) = ogs :=
          (splitSuccOutcomeEquiv params r).left_inv ogs
        simpa [splitSuccQuestionEquiv, splitSuccOutcomeEquiv, hogs] using
          (commuteGHalfSandwich_moveSource_eq_split params family r
            q ((splitSuccOutcomeEquiv params r) ogs)))
      (fun q ogs => by
        have hogs : (ogs.1, Fin.cons (ogs.2 0) (gHatTupleOutcomeTail ogs.2)) = ogs :=
          (splitSuccOutcomeEquiv params r).left_inv ogs
        simpa [splitSuccQuestionEquiv, splitSuccOutcomeEquiv, hogs] using
          (commuteGHalfSandwich_recursiveTarget_eq_split params family r
            q ((splitSuccOutcomeEquiv params r) ogs)))
      ho
    exact (sddOpRel_uniform_equiv (splitSuccQuestionEquiv params r) ψbi
      (headTailOrderedFamily params family (r + 1))
      (headTailRotatedFamily params family (r + 1)) δ).2 hq

end MIPStarRE.LDT.Pasting
