/-
Copyright (c) 2026 the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu, Ruixuan Deng, Zhengfeng Ji, MIPStarRE contributors
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module

public import LeanPool.AldousLyons.MIPStarRE.LDT.Pasting.ComparisonLemmas.CommuteGHalfSandwich.MoveChain.Lifting

/-!
# Section 12 pasting: half-sandwich move chain

This module defines the recursive sequence of operator families which moves a
completed-slice factor through the half-product.  The adjacent edges in this
sequence are supplied by the self-consistency estimate for the completed-slice
family.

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


/-! ## Move chain: recursive family, step lemma, and aggregate

The recursive `moveChainFamily` indexed over `Fin (r+1)`, with the step lemma
`moveChain_step` and the aggregate lemma `move_chain` that composes the
`r` self-consistency edges.
-/
/-- The finite sequence of operator families which moves the distinguished
completed-slice factor across an `r`-tuple tail. -/
noncomputable def commuteGHalfSandwichMoveChainFamily
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι) :
    (r : ℕ) → Fin (r + 1) → IdxOpFamily
      (MoveQ params r)
      (MoveO params r)
      (ι × ι)
  | 0, _ => commuteGHalfSandwichMoveSourceFamily params family 0
  | r + 1, i =>
      if hi : i.val < r + 1 then
        commuteGHalfSandwichMoveChainLiftFamily params family r
          (commuteGHalfSandwichMoveChainFamily params family r ⟨i.val, hi⟩)
      else
        commuteGHalfSandwichMoveFamily params family (r + 1)

lemma commuteGHalfSandwich_moveChainFamily_zero
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι) :
    ∀ r q ogs,
      (commuteGHalfSandwichMoveChainFamily params family r 0 q).outcome
        ogs =
        (commuteGHalfSandwichMoveSourceFamily params family r q).outcome ogs
  | 0, q, ogs => by rfl
  | r + 1, q, ogs => by
      simp [commuteGHalfSandwichMoveChainFamily, commuteGHalfSandwichMoveChainLiftFamily,
        commuteGHalfSandwichMoveSourceFamily,
        commuteGHalfSandwich_moveChainFamily_zero params family r,
        gHatHalfProductOutcomeOperator, leftTensor_mul_leftTensor, mul_assoc]

lemma commuteGHalfSandwich_moveChainFamily_last
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι) :
    ∀ r q ogs,
      (commuteGHalfSandwichMoveChainFamily params family r (Fin.last r) q).outcome
        ogs =
        (commuteGHalfSandwichMoveFamily params family r q).outcome ogs
  | 0, q, ogs => by
      simp [commuteGHalfSandwichMoveChainFamily,
        commuteGHalfSandwichMoveSourceFamily, commuteGHalfSandwichMoveFamily,
        gHatHalfProductOutcomeOperator, gHatReverseHalfProductOutcomeOperator]
  | r + 1, q, ogs => by
      simp [commuteGHalfSandwichMoveChainFamily]

lemma commuteGHalfSandwich_moveChain_step
    (params : Parameters) [FieldModel params.q]
    (ψbi : QuantumState (ι × ι))
    (family : IdxPolyFamily params ι)
    (zeta : Error)
    (hsc : SDDRel ψbi
      (uniformDistribution (SliceQuestion params))
      (gHatSelfConsistencyLeftFamily params family)
      (gHatSelfConsistencyRightFamily params family)
      (gHatSelfConsistencyError zeta)) :
    ∀ r (i : Fin r),
      SDDOpRel ψbi
        (uniformDistribution (MoveQ params r))
        ((commuteGHalfSandwichMoveChainFamily params family r) i.castSucc)
        ((commuteGHalfSandwichMoveChainFamily params family r) i.succ)
        (gHatSelfConsistencyError zeta)
  | 0, i => Fin.elim0 i
  | r + 1, i => by
      by_cases hi : i.val < r
      · have hsmall :=
          commuteGHalfSandwich_moveChain_step params ψbi family zeta hsc r ⟨i.val, hi⟩
        let j : Fin r := ⟨i.val, hi⟩
        have hsrc : i.val < r + 1 := Nat.lt_trans hi (Nat.lt_succ_self r)
        have hj_cast : j.castSucc = i := by
          ext
          rfl
        have hj_succ :
            j.succ = (⟨i.val + 1, Nat.succ_lt_succ hi⟩ : Fin (r + 1)) := by
          ext
          rfl
        simpa [commuteGHalfSandwichMoveChainFamily, hi,
          hsrc, Nat.succ_lt_succ hi, hj_cast, hj_succ] using
          commuteGHalfSandwich_moveChainLift params ψbi family r
            ((commuteGHalfSandwichMoveChainFamily params family r) j.castSucc)
            ((commuteGHalfSandwichMoveChainFamily params family r) j.succ)
            (gHatSelfConsistencyError zeta)
            hsmall
      · have hilast : i.val = r := by omega
        have hi_last : i = Fin.last r := Fin.ext hilast
        cases hi_last
        have hlast := commuteGHalfSandwich_moveChainLift_moveFamily_last params ψbi family zeta
            r hsc
        have hlastIndex : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = Fin.last r := by
          ext
          rfl
        simpa [commuteGHalfSandwichMoveChainFamily, hlastIndex] using
          (CommutativityPoints.sddOpRel_congr_outcome ψbi
            (uniformDistribution (SliceQuestion params × SliceQuestion params ×
                PointTuple params (r + 1)))
            (commuteGHalfSandwichMoveChainLiftFamily params family r
              (commuteGHalfSandwichMoveFamily params family r))
            (commuteGHalfSandwichMoveFamily params family (r + 1))
            (commuteGHalfSandwichMoveChainLiftFamily params family r
              (commuteGHalfSandwichMoveChainFamily params family r (Fin.last r)))
            (commuteGHalfSandwichMoveFamily params family (r + 1))
            (gHatSelfConsistencyError zeta)
            (fun q ogs => by
              simp [commuteGHalfSandwichMoveChainLiftFamily,
                commuteGHalfSandwich_moveChainFamily_last params family r
                  (q.2.1, q.2.2 0, pointTupleTail q.2.2)
                  (ogs.2.1, ogs.2.2 0, gHatTupleOutcomeTail ogs.2.2)])
            (fun _ _ => rfl)
            hlast)

end MIPStarRE.LDT.Pasting
