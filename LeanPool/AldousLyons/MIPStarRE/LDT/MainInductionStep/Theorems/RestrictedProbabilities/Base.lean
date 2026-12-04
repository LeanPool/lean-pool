/-
Copyright (c) 2026 the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu, Ruixuan Deng, Zhengfeng Ji, MIPStarRE contributors
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module

public import LeanPool.AldousLyons.MIPStarRE.LDT.MainInductionStep.Statements
public import LeanPool.AldousLyons.MIPStarRE.LDT.Test.StrategyFailures
public import LeanPool.AldousLyons.MIPStarRE.LDT.CommutativityPoints.Approximation
public import LeanPool.AldousLyons.MIPStarRE.LDT.Basic.DistributionAvg

/-!
# Section 6 -- Restricted Probability Common Lemmas

This module contains the averaging and scalar normalization lemmas shared by the
axis-parallel, diagonal, and answer-valued restricted-probability bounds.

## References

- `blueprint/src/chapter/ch10_induction.tex`
-/

@[expose] public section

namespace MIPStarRE.LDT.MainInductionStep

open MIPStarRE.LDT
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Repackage a restriction height, a slice point, and an auxiliary index as an
ambient successor point paired with the same auxiliary index.  This is the
product-compatible form of `CommutativityPoints.pointNextEquiv` used by both
ordinary and answer-valued diagonal restriction averages. -/
def pointAppendProdEquiv (params : Parameters) (β : Type*) :
    Fq params × (Point params × β) ≃ Point params.next × β where
  toFun := fun xb => (appendPoint params xb.2.1 xb.1, xb.2.2)
  invFun := fun ub => (pointHeight params ub.1, (truncatePoint params ub.1, ub.2))
  left_inv := fun xb => Prod.ext (pointHeight_appendPoint params xb.2.1 xb.1)
    (Prod.ext (truncatePoint_appendPoint params xb.2.1 xb.1) rfl)
  right_inv := fun ub =>
    Prod.ext ((CommutativityPoints.pointNextEquiv params).left_inv ub.1) rfl

/-- Reindex a uniform average over a restriction height and a point, retaining
an auxiliary finite index, by appending the height as the final coordinate. -/
lemma avgOver_uniform_pointAppend_prod
    (params : Parameters)
    (β : Type*) [Fintype β] [Nonempty β]
    (g : Point params.next × β → Error) :
    avgOver (uniformDistribution (Fq params × (Point params × β)))
        (fun xs => g (appendPoint params xs.2.1 xs.1, xs.2.2)) =
      avgOver (uniformDistribution (Point params.next × β)) g := by
  classical
  let e := pointAppendProdEquiv params β
  have h :=
    (MIPStarRE.LDT.avgOver_uniform_equiv
      (e := e)
      (f := fun xs : Fq params × (Point params × β) => g (e xs)))
  calc
    avgOver (uniformDistribution (Fq params × (Point params × β)))
        (fun xs => g (appendPoint params xs.2.1 xs.1, xs.2.2))
        = avgOver (uniformDistribution (Point params.next × β))
            (fun b => g (e (e.symm b))) := by
              exact h
    _ = avgOver (uniformDistribution (Point params.next × β)) g := by
          apply avgOver_congr
          intro b
          exact congrArg g (e.right_inv b)

/-- Reindex a restricted diagonal sample together with a restriction height as
the corresponding embedded restricted diagonal sample in the successor
dimension. -/
lemma avgOver_uniform_restrictedDiagonalSample_append
    (params : Parameters)
    (j : Fin params.m)
    (g : RestrictedDiagonalSample params.next (embedCoord params j) → Error) :
    avgOver (uniformDistribution (Fq params × RestrictedDiagonalSample params j))
        (fun xs => g (appendPoint params xs.2.1 xs.1, xs.2.2)) =
      avgOver (uniformDistribution
        (RestrictedDiagonalSample params.next (embedCoord params j))) g := by
  let β := Fin (j.val + 1) → Fq params
  let g' : Point params.next × β → Error := fun b => g b
  calc
    avgOver (uniformDistribution (Fq params × RestrictedDiagonalSample params j))
        (fun xs => g (appendPoint params xs.2.1 xs.1, xs.2.2))
        = avgOver (uniformDistribution (Fq params × (Point params × β)))
            (fun xs => g' (appendPoint params xs.2.1 xs.1, xs.2.2)) := by
              rfl
    _ = avgOver (uniformDistribution (Point params.next × β)) g' := by
          exact avgOver_uniform_pointAppend_prod params β g'
    _ = avgOver (uniformDistribution
          (RestrictedDiagonalSample params.next (embedCoord params j))) g := by
          rfl

/-- Averaging the self-consistency defect over all horizontal restrictions
recovers the ambient self-consistency defect. -/
lemma selfConsistencyRestrictedAverage_eq
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params.next ι) :
    avgOver (uniformDistribution (Fq params))
        (fun x => (xRestrictedStrategy params strategy x).selfConsistencyFailureProbability) =
      strategy.selfConsistencyFailureProbability := by
  let g : Point params.next → Error :=
    fun u =>
      qBipartiteSSCDefect strategy.state ((strategy.pointMeasurement u).toSubMeas)
  calc
    avgOver (uniformDistribution (Fq params))
        (fun x => (xRestrictedStrategy params strategy x).selfConsistencyFailureProbability)
      = avgOver (uniformDistribution (Fq params))
          (fun x => avgOver (uniformDistribution (Point params))
            (fun u => g (appendPoint params u x))) := by
              rfl
    _ = avgOver (uniformDistribution (Point params.next)) g := by
          simpa using (CommutativityPoints.avgOver_uniform_pointNext_decompose params g).symm
    _ = strategy.selfConsistencyFailureProbability := by
          rfl

/-- The weighted average over embedded transverse directions is bounded by the
ambient average over all directions. -/
lemma weighted_embedded_average_le_full_average
    (params : Parameters)
    (f : Fin params.next.m → Error)
    (hf : ∀ i, 0 ≤ f i) :
    sliceTransverseDirectionWeight params *
        avgOver (uniformDistribution (Fin params.m)) (fun i => f (embedCoord params i)) ≤
      avgOver (uniformDistribution (Fin params.next.m)) f := by
  have hm : (params.m : Error) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt params.hm)
  have hnextm : (params.next.m : Error) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt params.next.hm)
  have hsum_le :
      ∑ i : Fin params.m, f (embedCoord params i) ≤ ∑ j : Fin params.next.m, f j := by
    classical
    calc
      ∑ i : Fin params.m, f (embedCoord params i)
        = Finset.sum
            (((Finset.univ : Finset (Fin params.m)).image (embedCoord params)))
            (fun j => f j) := by
            symm
            refine Finset.sum_image ?_
            intro a _ b _ hab
            exact embedCoord_injective params hab
      _ ≤ ∑ j : Fin params.next.m, f j := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (by simp) ?_
            intro j _ _
            exact hf j
  calc
    sliceTransverseDirectionWeight params *
        avgOver (uniformDistribution (Fin params.m)) (fun i => f (embedCoord params i))
      = sliceTransverseDirectionWeight params *
          ∑ i : Fin params.m, (1 / (params.m : Error)) * f (embedCoord params i) := by
            simp [avgOver, uniformDistribution, Fintype.card_fin]
    _ = ∑ i : Fin params.m,
          (sliceTransverseDirectionWeight params * (1 / (params.m : Error)))
              * f (embedCoord params i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro i _
            ring
    _ = ∑ i : Fin params.m, (1 / (params.next.m : Error)) * f (embedCoord params i) := by
            have hnext : (params.next.m : Error) = (params.m : Error) + 1 := by
              simp
            have hplus_ne : (params.m : Error) + 1 ≠ 0 := hnext ▸ hnextm
            have hweight :
                sliceTransverseDirectionWeight params =
                  (params.m : Error) / ((params.m : Error) + 1) := by
              unfold sliceTransverseDirectionWeight
              push_cast
              ring
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [hweight, hnext]
            field_simp
    _ = (1 / (params.next.m : Error)) * ∑ i : Fin params.m, f (embedCoord params i) := by
            symm
            rw [Finset.mul_sum]
    _ ≤ (1 / (params.next.m : Error)) * ∑ j : Fin params.next.m, f j := by
            exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ∑ j : Fin params.next.m, (1 / (params.next.m : Error)) * f j := by
            rw [Finset.mul_sum]
    _ = avgOver (uniformDistribution (Fin params.next.m)) f := by
            simp [avgOver, uniformDistribution, Fintype.card_fin]

/-- Remove the transverse-direction weight from an averaged restricted bound. -/
lemma weighted_bound_to_average
    (params : Parameters)
    {a b : Error}
    (h : sliceTransverseDirectionWeight params * a ≤ b) :
    a ≤ sliceConditioningLoss params * b := by
  have hmul :
      sliceConditioningLoss params * (sliceTransverseDirectionWeight params * a) ≤
        sliceConditioningLoss params * b :=
    mul_le_mul_of_nonneg_left h (by
      unfold sliceConditioningLoss
      positivity)
  have hcancel :
      sliceConditioningLoss params * (sliceTransverseDirectionWeight params * a) = a := by
    unfold sliceConditioningLoss sliceTransverseDirectionWeight
    have hm : (params.m : Error) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt params.hm)
    have hms : (((params.m + 1 : ℕ) : Error)) ≠ 0 := by
      exact_mod_cast (Nat.succ_ne_zero params.m)
    field_simp [hm, hms]
  calc
    a = sliceConditioningLoss params * (sliceTransverseDirectionWeight params * a) := by
          symm
          exact hcancel
    _ ≤ sliceConditioningLoss params * b := hmul

end MIPStarRE.LDT.MainInductionStep
