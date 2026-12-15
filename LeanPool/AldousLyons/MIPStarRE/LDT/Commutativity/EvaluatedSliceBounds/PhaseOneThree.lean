/-
Copyright (c) 2026 the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu, Ruixuan Deng, Zhengfeng Ji, MIPStarRE contributors
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module

public import Mathlib.Tactic.NormNum.RealSqrt
public import LeanPool.AldousLyons.MIPStarRE.LDT.Commutativity.Scaffold.Products
public import LeanPool.AldousLyons.MIPStarRE.LDT.Preliminaries.CauchySchwarz

/-!
# Section 11 commutativity: the phase-1 evaluated-slice insertion bound

Closeness-of-inner-product side conditions for inserting Bob's measurement
into the first evaluated-slice step of the paper proof.  The normalization
lemmas remain formulated at the level needed by the evaluated-slice transport
arguments, but the public bound in this file is now the phase-1 insertion
estimate.

## References

- `references/ldt-paper/commutativity-G.tex`
- `blueprint/src/chapter/ch08_commutativity.tex`
-/

@[expose] public section

namespace MIPStarRE.LDT.Commutativity

open MIPStarRE.LDT
open MIPStarRE.LDT.ExpansionHypercubeGraph
open MIPStarRE.LDT.CommutativityPoints
open scoped BigOperators MatrixOrder Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma leftTensor_normalizationConditionSquare_le_one
    {OutcomeA OutcomeB : Type*} [Fintype OutcomeA] [Fintype OutcomeB]
    (P : SubMeas OutcomeA ι) (Q : ProjSubMeas OutcomeB ι) :
    ∑ a : OutcomeA,
        (∑ b : OutcomeB,
          leftTensor (ι₂ := ι) (Q.outcome b * P.outcome a * Q.outcome b)) *
        (∑ b : OutcomeB,
          leftTensor (ι₂ := ι) (Q.outcome b * P.outcome a * Q.outcome b))ᴴ ≤
      1 := by
  let T : OutcomeA → MIPStarRE.Quantum.Op ι := fun a =>
    ∑ b : OutcomeB, Q.outcome b * P.outcome a * Q.outcome b
  calc
    ∑ a : OutcomeA,
        (∑ b : OutcomeB,
          leftTensor (ι₂ := ι) (Q.outcome b * P.outcome a * Q.outcome b)) *
        (∑ b : OutcomeB,
          leftTensor (ι₂ := ι) (Q.outcome b * P.outcome a * Q.outcome b))ᴴ
      = ∑ a : OutcomeA, leftTensor (ι₂ := ι) (T a * (T a)ᴴ) := by
          refine Finset.sum_congr rfl ?_
          intro a _
          have hsum :
              (∑ b : OutcomeB,
                  leftTensor (ι₂ := ι) (Q.outcome b * P.outcome a * Q.outcome b)) =
                leftTensor (ι₂ := ι) (T a) := by
            simp [T, leftTensor_finset_sum]
          rw [hsum]
          have hleft_adj :
              (leftTensor (ι₂ := ι) (T a))ᴴ = leftTensor (ι₂ := ι) ((T a)ᴴ) := by
            simpa [leftTensor, opTensor] using
              (conjTranspose_opTensor (ι₁ := ι) (ι₂ := ι)
                (T a) (1 : MIPStarRE.Quantum.Op ι))
          rw [hleft_adj, leftTensor_mul_leftTensor]
    _ = leftTensor (ι₂ := ι) (∑ a : OutcomeA, T a * (T a)ᴴ) := by
          rw [← leftTensor_finset_sum (ι₂ := ι) Finset.univ (fun a => T a * (T a)ᴴ)]
    _ = leftTensor (ι₂ := ι) (normalizationConditionSquareOperator P Q) := by
          simp [T, normalizationConditionSquareOperator,
            normalizationConditionSquareFamily,
            normalizationConditionSandwichedTotalOperator,
            normalizationConditionSandwichedTotalFamily,
            normalizationConditionSandwichedFamily,
            normalizationConditionSandwichedOperator, postprocess]
    _ ≤ 1 := by
          exact leftTensor_le_one (ι₂ := ι) <| by
            simpa [normalizationConditionSquareOperator] using
              (normalizationConditionSquareFamily P Q).total_le_one

/-- View the `params.next` point measurement with the outcome type rewritten as
`Fq params`. -/
noncomputable def evaluatedSlicePointMeas
    (params : Parameters) [FieldModel params.q]
    (strategy : SymStrat params.next ι) :
    IdxMeas (Point params.next) (Fq params) ι :=
  fun u => by
    simpa [Parameters.next] using
      (strategy.pointMeasurement u).toMeasurement

/-- Phase-1 insertion step for `evaluatedSlice_scalar_chain_bound`.

This is the `eq:gcom8 -> eq:apply-add-an-a-once` comparison: transport the
pointwise `consSubMeas` control to the second coordinate of an evaluated-slice
question, then apply `closenessOfIP` with the left-sandwich family
`G_a^{u,x} G_b^{v,y} G_a^{u,x}`.  The inserted term is kept in the explicit
`G^y \otimes A_b^{v,y}` form coming from `totalSandwichFamily`. -/
lemma evaluatedSlice_phaseOne_insert_bound
    (params : Parameters) [FieldModel params.q]
    (strategy : SymStrat params.next ι)
    (zeta : Error)
    (hnorm : strategy.state.IsNormalized)
    (family : IdxPolyFamily params ι)
    (hcombined_snd : SDDRel strategy.state
      (uniformDistribution (EvaluatedSliceQuestion params))
      (fun q => evaluatedPointFamilyLeft params family q.2)
      (fun q =>
        (MIPStarRE.LDT.Preliminaries.totalSandwichFamily
          (evaluatedPointFamily params family)
          (evaluatedSlicePointMeas params strategy) q.2))
      (4 * zeta)) :
    let 𝒟 := uniformDistribution (EvaluatedSliceQuestion params)
    let inserted : EvaluatedSliceQuestion params → Error := fun q =>
      ∑ b : Fq params, ∑ a : Fq params,
        ev strategy.state
          (leftTensor (ι₂ := ι)
              (((evaluatedSliceFirstFactor params family q).outcome a) *
                ((evaluatedSliceSecondFactor params family q).outcome b) *
                ((evaluatedSliceFirstFactor params family q).outcome a)) *
            ((MIPStarRE.LDT.Preliminaries.totalSandwichFamily
              (evaluatedPointFamily params family)
              (evaluatedSlicePointMeas params strategy) q.2).outcome b))
    |avgOver 𝒟
        (fun q => ∑ ab : EvaluatedSliceOutcome params,
          evaluatedSliceABABTerm params strategy family q ab) -
      avgOver 𝒟 inserted| ≤ 2 * Real.sqrt zeta := by
  let pointMeas : IdxMeas (Point params.next) (Fq params) ι :=
    evaluatedSlicePointMeas params strategy
  let 𝒟 : Distribution (EvaluatedSliceQuestion params) :=
    uniformDistribution (EvaluatedSliceQuestion params)
  let A : EvaluatedSliceQuestion params → Fq params → MIPStarRE.Quantum.Op (ι × ι) :=
    fun q => (leftPlacedSubMeas (ιB := ι) (evaluatedSliceSecondFactor params family q)).outcome
  let B : EvaluatedSliceQuestion params → Fq params → MIPStarRE.Quantum.Op (ι × ι) :=
    fun q b =>
      ((MIPStarRE.LDT.Preliminaries.totalSandwichFamily
        (evaluatedPointFamily params family)
        pointMeas q.2).outcome b)
  let C : EvaluatedSliceQuestion params → Fq params → Fq params →
      MIPStarRE.Quantum.Op (ι × ι) :=
    fun q b a =>
      leftTensor (ι₂ := ι)
        (((evaluatedSliceFirstFactor params family q).outcome a) *
          ((evaluatedSliceSecondFactor params family q).outcome b) *
          ((evaluatedSliceFirstFactor params family q).outcome a))
  have h𝒟 :
      ∑ q ∈ 𝒟.support, 𝒟.weight q ≤ 1 := by
    simpa [𝒟] using
      uniformDistribution_weight_sum_le_one (EvaluatedSliceQuestion params)
  have hAB :
      avgOver 𝒟 (fun q => qSDDCore strategy.state (A q) (B q)) ≤ 4 * zeta := by
    simpa [𝒟, A, B, pointMeas, Parameters.next, sddError, qSDD,
      evaluatedSliceSecondFactor, evaluatedPointFamily, evaluatedPointFamilyLeft,
      leftPlacedSubMeas, IdxSubMeas.liftLeft, SubMeas.liftLeft,
      MIPStarRE.LDT.Preliminaries.totalSandwichFamily] using
      hcombined_snd.squaredDistanceBound
  have hC :
      ∀ q,
        ∑ b : Fq params,
          (∑ a : Fq params, C q b a) * (∑ a : Fq params, C q b a)ᴴ ≤ 1 := by
    intro q
    simpa [C, evaluatedSliceFirstFactor, evaluatedSliceSecondFactor,
      evaluatedSliceFirstProj] using
      leftTensor_normalizationConditionSquare_le_one
        (ι := ι)
        (P := evaluatedSliceSecondFactor params family q)
        (Q := evaluatedSliceFirstProj params family q)
  have hzeta_nonneg : 0 ≤ zeta := by
    have hsdd_nonneg :
        0 ≤ sddError strategy.state
          (uniformDistribution (EvaluatedSliceQuestion params))
          (fun q => (IdxSubMeas.liftLeft (evaluatedPointFamily params family)) q.2)
          (fun q =>
            (MIPStarRE.LDT.Preliminaries.totalSandwichFamily
              (evaluatedPointFamily params family)
              pointMeas q.2)) := by
      exact sddError_nonneg strategy.state
        (uniformDistribution (EvaluatedSliceQuestion params))
        (fun q => (IdxSubMeas.liftLeft (evaluatedPointFamily params family)) q.2)
        (fun q =>
          (MIPStarRE.LDT.Preliminaries.totalSandwichFamily
            (evaluatedPointFamily params family)
            pointMeas q.2))
    have hfour : 0 ≤ 4 * zeta := le_trans hsdd_nonneg hcombined_snd.squaredDistanceBound
    nlinarith
  have hABAB :
      avgOver 𝒟
          (fun q => ∑ ab : EvaluatedSliceOutcome params,
            evaluatedSliceABABTerm params strategy family q ab) =
        avgOver 𝒟
          (fun q => ∑ b : Fq params, ∑ a : Fq params,
            ev strategy.state
              (C q b a * A q b)) := by
    apply avgOver_congr
    intro q
    calc
      ∑ ab : EvaluatedSliceOutcome params, evaluatedSliceABABTerm params strategy family q ab
        = ∑ a : Fq params, ∑ b : Fq params,
            ev strategy.state
              (leftTensor (ι₂ := ι)
                (((evaluatedSliceFirstFactor params family q).outcome a) *
                  ((evaluatedSliceSecondFactor params family q).outcome b) *
                  ((evaluatedSliceFirstFactor params family q).outcome a) *
                  ((evaluatedSliceSecondFactor params family q).outcome b))) := by
              simpa [evaluatedSliceABABTerm, evaluatedSliceFirstFactor,
                evaluatedSliceSecondFactor, evaluatedPointFamily, leftTensor_mul_leftTensor,
                mul_assoc] using
                (Fintype.sum_prod_type' (f := fun a : Fq params => fun b : Fq params =>
                  ev strategy.state
                    (leftTensor (ι₂ := ι)
                      (((evaluatedSliceFirstFactor params family q).outcome a) *
                        ((evaluatedSliceSecondFactor params family q).outcome b) *
                        ((evaluatedSliceFirstFactor params family q).outcome a) *
                        ((evaluatedSliceSecondFactor params family q).outcome b)))))
      _ = ∑ b : Fq params, ∑ a : Fq params,
            ev strategy.state (C q b a * A q b) := by
              rw [Finset.sum_comm]
              simp [A, C, leftTensor_mul_leftTensor, mul_assoc]
  have hclose :=
    MIPStarRE.LDT.Preliminaries.closenessOfIP
      strategy.state hnorm 𝒟 h𝒟 A B C (4 * zeta) hAB hC
  calc
    |avgOver 𝒟
        (fun q => ∑ ab : EvaluatedSliceOutcome params,
          evaluatedSliceABABTerm params strategy family q ab) -
      avgOver 𝒟
        (fun q => ∑ b : Fq params, ∑ a : Fq params,
          ev strategy.state (C q b a * B q b))| =
        |avgOver 𝒟 (fun q => ∑ b : Fq params, ∑ a : Fq params,
            ev strategy.state (C q b a * A q b)) -
          avgOver 𝒟 (fun q => ∑ b : Fq params, ∑ a : Fq params,
            ev strategy.state (C q b a * B q b))| := by
          rw [hABAB]
    _ ≤ Real.sqrt (4 * zeta) := hclose
    _ = 2 * Real.sqrt zeta := by
          rw [Real.sqrt_mul (show 0 ≤ (4 : Error) by positivity)]
          norm_num

end MIPStarRE.LDT.Commutativity
