/-
Copyright (c) 2026 the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu, Ruixuan Deng, Zhengfeng Ji, MIPStarRE contributors
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module

public import LeanPool.AldousLyons.MIPStarRE.LDT.Basic.DistributionAvg
public import LeanPool.AldousLyons.MIPStarRE.LDT.Commutativity.Transport.FullSlice.Bridges.Closeness
public import LeanPool.AldousLyons.MIPStarRE.LDT.Commutativity.Transport.FullSlice.Bridges.ClosenessXEval
public import LeanPool.AldousLyons.MIPStarRE.LDT.Commutativity.Transport.FullSlice.Bridges.QSDD
public import LeanPool.AldousLyons.MIPStarRE.LDT.Commutativity.Transport.FullSlice.ZeroBounds
public import LeanPool.AldousLyons.MIPStarRE.LDT.Commutativity.Transport.EvaluationSpecialization
public import LeanPool.AldousLyons.MIPStarRE.LDT.Commutativity.EvaluatedSliceCommutation.Averages

/-!
# Section 11 commutativity: scalar marginalization lemmas

Schwartz–Zippel marginalization helpers (`eq:evaluate-gcom-at-points`,
`eq:gcom4-diff`) used in the final full-slice commutation theorem.

The public lemmas `fullSlice_scalar_marginalize_x` and
`fullSlice_scalar_marginalize_y` are pure scalar inequalities.  Their proofs
compose internal tensor-form comparisons over the tensor averages defined in
`Transport/FullSlice/Averages.lean`, with `closenessOfIP` at cost `√ζ` each.

See `docs/decisions/713-scalar-tensor-decision.md` for the full decision record.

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

/-- The evaluated point family viewed as a projective submeasurement family. -/
private noncomputable def evaluatedPointProj
    (params : Parameters) [FieldModel params.q]
    (family : IdxPolyFamily params ι) :
    IdxProjSubMeas (Point params.next) (Fq params) ι :=
  fun u =>
    { toSubMeas := evaluatedPointFamily params family u
      proj := evaluatedPointFamily_outcome_proj params family u }

/-- Triangle inequality with explicit bounds for an intermediate point. -/
private lemma abs_sub_le_of_two_step
    {a b c e₁ e₂ : Error}
    (hab : |a - b| ≤ e₁) (hbc : |b - c| ≤ e₂) :
    |a - c| ≤ e₁ + e₂ :=
  (abs_sub_le a b c).trans (add_le_add hab hbc)

/-- Summing the inner outcome in an `ABA` expectation turns it into the
submeasurement total. -/
private lemma sum_ev_leftTensor_sandwich_total
    {α : Type*} [Fintype α]
    (ψ : QuantumState (ι × ι)) (A : MIPStarRE.Quantum.Op ι) (B : SubMeas α ι) :
    (∑ b : α, ev ψ (leftTensor (ι₂ := ι) (A * B.outcome b * A))) =
      ev ψ (leftTensor (ι₂ := ι) (A * B.total * A)) := by
  rw [← ev_sum ψ (fun b : α => leftTensor (ι₂ := ι) (A * B.outcome b * A))]
  congr 1
  rw [← B.sum_eq_total]
  rw [Matrix.mul_sum]
  rw [Matrix.sum_mul]
  rw [leftTensor_finset_sum]

/-- Summing the right-register outcome in the middle switch-sandwich term turns
it into the submeasurement total. -/
private lemma sum_ev_middle_total
    {α : Type*} [Fintype α]
    (ψ : QuantumState (ι × ι)) (G : MIPStarRE.Quantum.Op ι) (A : SubMeas α ι) :
    (∑ a : α, ev ψ (leftTensor (ι₂ := ι) G * rightTensor (ι₁ := ι) (A.outcome a))) =
      ev ψ (leftTensor (ι₂ := ι) G * rightTensor (ι₁ := ι) A.total) := by
  rw [← ev_sum ψ (fun a : α => leftTensor (ι₂ := ι) G *
    rightTensor (ι₁ := ι) (A.outcome a))]
  congr 1
  rw [← A.sum_eq_total]
  rw [← Matrix.mul_sum]
  rw [rightTensor_finset_sum]

/-- Averaging the middle total in an `ABA` sandwich produces the averaged
slice operator `G = E_y Gʸ`. -/
private lemma avgOver_slice_total_left_sandwich_eq
    (params : Parameters) [FieldModel params.q]
    (ψ : QuantumState (ι × ι)) (family : IdxPolyFamily params ι)
    (A : MIPStarRE.Quantum.Op ι) :
    avgOver (uniformDistribution (Fq params))
        (fun y => ev ψ (leftTensor (ι₂ := ι) (A * (family.meas y).total * A))) =
      ev ψ (leftTensor (ι₂ := ι) A *
        leftTensor (ι₂ := ι) (IdxPolyFamily.averagedSubMeas family).total *
        leftTensor (ι₂ := ι) A) := by
  rw [← ev_leftTensor_averageOperatorOverDistribution ψ (uniformDistribution (Fq params))
    (fun y => A * (family.meas y).total * A)]
  rw [averageOperatorOverDistribution_mul_left_right]
  simp [IdxPolyFamily.averagedSubMeas, averageIdxSubMeas,
    leftTensor_mul_leftTensor, mul_assoc]

/-- Full-slice cubic first term as the left switch-sandwich expectation. -/
private lemma fullSliceABAAvg_eq_leftSandwichExpectation
    (params : Parameters) [FieldModel params.q]
    (strategy : SymStrat params.next ι) (family : IdxPolyFamily params ι) :
    fullSliceABAAvg params strategy family =
      MIPStarRE.LDT.Preliminaries.leftSandwichExpectation strategy.state
        (uniformDistribution (Fq params)) family.meas
        ((IdxPolyFamily.averagedSubMeas family).total) := by
  classical
  unfold fullSliceABAAvg MIPStarRE.LDT.Preliminaries.leftSandwichExpectation
  rw [avgOver_uniform_prod (α := Fq params) (β := Fq params) (f := fun x y =>
    ∑ gh : FullSliceOutcome params,
      ev strategy.state (leftTensor (ι₂ := ι)
        ((family.meas x).toSubMeas.outcome gh.1 *
          (family.meas y).toSubMeas.outcome gh.2 *
          (family.meas x).toSubMeas.outcome gh.1)))]
  apply avgOver_congr
  intro x
  simp only [Fintype.sum_prod_type]
  rw [avgOver_sum]
  apply Finset.sum_congr rfl
  intro g _
  calc
    avgOver (uniformDistribution (Fq params))
        (fun y => ∑ h : Polynomial params,
          ev strategy.state (leftTensor (ι₂ := ι)
            ((family.meas x).outcome g * (family.meas y).outcome h *
              (family.meas x).outcome g)))
        = avgOver (uniformDistribution (Fq params))
            (fun y => ev strategy.state (leftTensor (ι₂ := ι)
              ((family.meas x).outcome g * (family.meas y).total *
                (family.meas x).outcome g))) := by
            apply avgOver_congr
            intro y
            exact sum_ev_leftTensor_sandwich_total strategy.state
              ((family.meas x).outcome g) (family.meas y).toSubMeas
    _ = ev strategy.state
          (leftTensor (ι₂ := ι) ((family.meas x).outcome g) *
            leftTensor (ι₂ := ι) (IdxPolyFamily.averagedSubMeas family).total *
            leftTensor (ι₂ := ι) ((family.meas x).outcome g)) := by
            exact avgOver_slice_total_left_sandwich_eq params strategy.state family
              ((family.meas x).outcome g)

/-- Evaluated-slice cubic first term as the evaluated left switch-sandwich expectation. -/
private lemma evaluatedSliceABAAvg_eq_leftSandwichExpectation
    (params : Parameters) [FieldModel params.q]
    (strategy : SymStrat params.next ι) (family : IdxPolyFamily params ι) :
    evaluatedSliceABAAvg params strategy family =
      MIPStarRE.LDT.Preliminaries.leftSandwichExpectation strategy.state
        (uniformDistribution (Point params.next))
        (evaluatedPointProj params family)
        ((IdxPolyFamily.averagedSubMeas family).total) := by
  classical
  unfold evaluatedSliceABAAvg MIPStarRE.LDT.Preliminaries.leftSandwichExpectation
    evaluatedPointProj
  change avgOver (uniformDistribution (Point params.next × Point params.next))
      (fun uv => (fun u v => ∑ ab : Fq params × Fq params,
        evaluatedSliceABATerm params strategy family (u, v) ab) uv.1 uv.2) =
    avgOver (uniformDistribution (Point params.next))
      (fun q => ∑ a : Fq params,
        ev strategy.state
          (leftTensor (ι₂ := ι) ((evaluatedPointFamily params family q).outcome a) *
            leftTensor (ι₂ := ι) (IdxPolyFamily.averagedSubMeas family).total *
            leftTensor (ι₂ := ι) ((evaluatedPointFamily params family q).outcome a)))
  rw [avgOver_uniform_prod (α := Point params.next) (β := Point params.next)
    (f := fun u v => ∑ ab : Fq params × Fq params,
      evaluatedSliceABATerm params strategy family (u, v) ab)]
  apply avgOver_congr
  intro u
  simp only [Fintype.sum_prod_type]
  rw [avgOver_sum]
  apply Finset.sum_congr rfl
  intro a _
  unfold evaluatedSliceABATerm
  calc
    avgOver (uniformDistribution (Point params.next))
        (fun v => ∑ b : Fq params,
          ev strategy.state (leftTensor (ι₂ := ι)
            ((evaluatedPointFamily params family u).outcome a *
              (evaluatedPointFamily params family v).outcome b *
              (evaluatedPointFamily params family u).outcome a)))
        = avgOver (uniformDistribution (Point params.next))
            (fun v => ev strategy.state (leftTensor (ι₂ := ι)
              ((evaluatedPointFamily params family u).outcome a *
                (evaluatedPointFamily params family v).total *
                (evaluatedPointFamily params family u).outcome a))) := by
            apply avgOver_congr
            intro v
            exact sum_ev_leftTensor_sandwich_total strategy.state
              ((evaluatedPointFamily params family u).outcome a)
              (evaluatedPointFamily params family v)
    _ = avgOver (uniformDistribution (Fq params))
          (fun y => ev strategy.state (leftTensor (ι₂ := ι)
            ((evaluatedPointFamily params family u).outcome a *
              (family.meas y).total *
              (evaluatedPointFamily params family u).outcome a))) := by
            have h := CommutativityPoints.avgOver_uniform_pointNext_height params
              (fun y : Fq params => ev strategy.state (leftTensor (ι₂ := ι)
                ((evaluatedPointFamily params family u).outcome a *
                  (family.meas y).total *
                  (evaluatedPointFamily params family u).outcome a)))
            rw [← h]
            apply avgOver_congr
            intro v
            simp [evaluatedPointFamily, IdxPolyFamily.evaluatedAtNextPoint, evaluateAt,
              postprocess_total]
    _ = ev strategy.state
          (leftTensor (ι₂ := ι) ((evaluatedPointFamily params family u).outcome a) *
            leftTensor (ι₂ := ι) (IdxPolyFamily.averagedSubMeas family).total *
            leftTensor (ι₂ := ι) ((evaluatedPointFamily params family u).outcome a)) := by
            exact avgOver_slice_total_left_sandwich_eq params strategy.state family
              ((evaluatedPointFamily params family u).outcome a)

/-- The full and evaluated switch-sandwich middle terms are the same `G ⊗ G` average. -/
private lemma fullSlice_middleSandwichExpectation_eq_evaluated
    (params : Parameters) [FieldModel params.q]
    (strategy : SymStrat params.next ι) (family : IdxPolyFamily params ι) :
    MIPStarRE.LDT.Preliminaries.middleSandwichExpectation strategy.state
        (uniformDistribution (Fq params)) family.meas
        ((IdxPolyFamily.averagedSubMeas family).total) =
      MIPStarRE.LDT.Preliminaries.middleSandwichExpectation strategy.state
        (uniformDistribution (Point params.next))
        (evaluatedPointProj params family)
        ((IdxPolyFamily.averagedSubMeas family).total) := by
  classical
  unfold MIPStarRE.LDT.Preliminaries.middleSandwichExpectation evaluatedPointProj
  let G : MIPStarRE.Quantum.Op ι := (IdxPolyFamily.averagedSubMeas family).total
  change avgOver (uniformDistribution (Fq params))
      (fun x => ∑ a : Polynomial params,
        ev strategy.state (leftTensor (ι₂ := ι) G *
          rightTensor (ι₁ := ι) ((family.meas x).outcome a))) =
    avgOver (uniformDistribution (Point params.next))
      (fun u => ∑ a : Fq params,
        ev strategy.state (leftTensor (ι₂ := ι) G *
          rightTensor (ι₁ := ι) ((evaluatedPointFamily params family u).outcome a)))
  calc
    avgOver (uniformDistribution (Fq params))
        (fun x => ∑ a : Polynomial params,
          ev strategy.state (leftTensor (ι₂ := ι) G *
            rightTensor (ι₁ := ι) ((family.meas x).outcome a))) =
      avgOver (uniformDistribution (Fq params))
        (fun x => ev strategy.state (leftTensor (ι₂ := ι) G *
          rightTensor (ι₁ := ι) ((family.meas x).total))) := by
        apply avgOver_congr
        intro x
        exact sum_ev_middle_total strategy.state G (family.meas x).toSubMeas
    _ = avgOver (uniformDistribution (Point params.next))
        (fun u => ev strategy.state (leftTensor (ι₂ := ι) G *
          rightTensor (ι₁ := ι) ((evaluatedPointFamily params family u).total))) := by
        symm
        calc
          avgOver (uniformDistribution (Point params.next))
              (fun u => ev strategy.state (leftTensor (ι₂ := ι) G *
                rightTensor (ι₁ := ι) ((evaluatedPointFamily params family u).total))) =
            avgOver (uniformDistribution (Point params.next))
              (fun u => ev strategy.state (leftTensor (ι₂ := ι) G *
                rightTensor (ι₁ := ι) ((family.meas (pointHeight params u)).total))) := by
              apply avgOver_congr
              intro u
              simp [evaluatedPointFamily, IdxPolyFamily.evaluatedAtNextPoint, evaluateAt,
                postprocess_total]
          _ = avgOver (uniformDistribution (Fq params))
              (fun x => ev strategy.state (leftTensor (ι₂ := ι) G *
                rightTensor (ι₁ := ι) ((family.meas x).total))) := by
              exact CommutativityPoints.avgOver_uniform_pointNext_height params
                (fun x : Fq params => ev strategy.state (leftTensor (ι₂ := ι) G *
                  rightTensor (ι₁ := ι) ((family.meas x).total)))
    _ = avgOver (uniformDistribution (Point params.next))
        (fun u => ∑ a : Fq params,
          ev strategy.state (leftTensor (ι₂ := ι) G *
            rightTensor (ι₁ := ι) ((evaluatedPointFamily params family u).outcome a))) := by
        apply avgOver_congr
        intro u
        exact (sum_ev_middle_total strategy.state G (evaluatedPointFamily params family u)).symm

/-- Paper first-term switch-sandwich transport
(`commutativity-G.tex` lines 295--305), stated in the public scalar API.

The paper does not use an `md/q` Schwartz--Zippel step for the cubic first term.
Instead, both the full and evaluated cubic terms are compared to the common
`G ⊗ G` switch-sandwich center, costing `2√ζ` on each side. -/
lemma fullSlice_scalar_marginalize_x
    (params : Parameters) [FieldModel params.q]
    (strategy : SymStrat params.next ι) (family : IdxPolyFamily params ι)
    (zeta : Error)
    (hnorm : strategy.state.IsNormalized)
    (hself : family.StronglySelfConsistent strategy.state zeta) :
    |fullSliceABAAvg params strategy family -
        evaluatedSliceABAAvg params strategy family| ≤
      4 * Real.sqrt zeta := by
  let G : MIPStarRE.Quantum.Op ι := (IdxPolyFamily.averagedSubMeas family).total
  have hG : MIPStarRE.LDT.Preliminaries.OpBounded01 G := by
    refine ⟨?_, ?_⟩
    · simpa [G] using (IdxPolyFamily.averagedSubMeas family).total_nonneg
    · simpa [G] using sub_nonneg.mpr (IdxPolyFamily.averagedSubMeas family).total_le_one
  have hfullApprox :
      MIPStarRE.LDT.Preliminaries.BipartiteSDDRel strategy.state
        (uniformDistribution (Fq params))
        (IdxProjSubMeas.toIdxSubMeas family.meas)
        (IdxProjSubMeas.toIdxSubMeas family.meas) zeta := by
    refine ⟨?_⟩
    simpa [MIPStarRE.LDT.Preliminaries.BipartiteSDDRel]
      using hself.sliceSelfConsistency.squaredDistanceBound
  have hfullSwitch :=
    MIPStarRE.LDT.Preliminaries.switchSandwich strategy.state
      (uniformDistribution (Fq params)) hnorm
      (uniformDistribution_weight_sum_le_one (Fq params))
      family.meas G hG zeta hfullApprox
  have hevalRel :=
    evaluatedPointFamily_selfConsistency_of_stronglySelfConsistent
      params strategy family zeta hself
  have hevalApprox :
      MIPStarRE.LDT.Preliminaries.BipartiteSDDRel strategy.state
        (uniformDistribution (Point params.next))
        (IdxProjSubMeas.toIdxSubMeas (evaluatedPointProj params family))
        (IdxProjSubMeas.toIdxSubMeas (evaluatedPointProj params family)) zeta := by
    refine ⟨?_⟩
    have hleft :
        evaluatedPointFamilyLeft params family =
          IdxSubMeas.liftLeft
            (IdxProjSubMeas.toIdxSubMeas (evaluatedPointProj params family)) := by
      funext u
      rfl
    have hright :
        evaluatedPointFamilyRight params family =
          IdxSubMeas.liftRight
            (IdxProjSubMeas.toIdxSubMeas (evaluatedPointProj params family)) := by
      funext u
      rfl
    rw [← hleft, ← hright]
    exact hevalRel.squaredDistanceBound
  have hevalSwitch :=
    MIPStarRE.LDT.Preliminaries.switchSandwich strategy.state
      (uniformDistribution (Point params.next)) hnorm
      (uniformDistribution_weight_sum_le_one (Point params.next))
      (evaluatedPointProj params family) G hG zeta hevalApprox
  let fullCenter : Error :=
    MIPStarRE.LDT.Preliminaries.middleSandwichExpectation strategy.state
      (uniformDistribution (Fq params)) family.meas G
  let evalCenter : Error :=
    MIPStarRE.LDT.Preliminaries.middleSandwichExpectation strategy.state
      (uniformDistribution (Point params.next)) (evaluatedPointProj params family) G
  have hfull :
      |fullSliceABAAvg params strategy family - fullCenter| ≤ 2 * Real.sqrt zeta := by
    simpa [fullCenter, G, fullSliceABAAvg_eq_leftSandwichExpectation]
      using hfullSwitch.leftSandwichTransfer
  have heval :
      |evalCenter - evaluatedSliceABAAvg params strategy family| ≤ 2 * Real.sqrt zeta := by
    have h := hevalSwitch.leftSandwichTransfer
    have h' : |evaluatedSliceABAAvg params strategy family - evalCenter| ≤
        2 * Real.sqrt zeta := by
      simpa [evalCenter, G, evaluatedSliceABAAvg_eq_leftSandwichExpectation] using h
    rwa [abs_sub_comm]
  have hcenter : fullCenter = evalCenter := by
    simpa [fullCenter, evalCenter, G]
      using fullSlice_middleSandwichExpectation_eq_evaluated params strategy family
  have htri := abs_sub_le_of_two_step hfull (by simpa [hcenter] using heval)
  calc
    |fullSliceABAAvg params strategy family - evaluatedSliceABAAvg params strategy family|
      ≤ 2 * Real.sqrt zeta + 2 * Real.sqrt zeta := htri
    _ = 4 * Real.sqrt zeta := by ring

/-- Paper-faithful second-term transport bound.

The proved x-prefix (`eq:gcom4` plus `eq:gcom4-diff`, paper lines 332--354)
costs `md/q + √ζ`; the proved line-359 `closenessOfIP` comparison costs `√ζ`;
the line-360 scalar↔tensor comparison is proved in
`xEvaluatedFullSliceABABAvg_to_xEvaluatedFullSliceABABtensorAvg` and costs
another `√ζ`; and the proved y-tail uses y-Schwartz--Zippel marginalization
(paper lines 369--385) plus the `√ζ` doubly-evaluated scalar↔tensor comparison. Thus
the whole scalar second-term comparison costs `2·md/q + 4√ζ`. -/
lemma fullSlice_scalar_marginalize_y
    (params : Parameters) [FieldModel params.q]
    (strategy : SymStrat params.next ι) (family : IdxPolyFamily params ι)
    (zeta : Error)
    (hnorm : strategy.state.IsNormalized)
    (hself : family.StronglySelfConsistent strategy.state zeta) :
    |fullSliceABABAvg params strategy family -
        evaluatedSliceABABAvg params strategy family| ≤
      (2 * ((↑params.m : Error) * ↑params.d / ↑params.q) + 4 * Real.sqrt zeta) := by
  let yClose :=
    xEvaluatedSliceBABAtensor_to_xEvaluatedFullSliceABABAvg
      params strategy family zeta hnorm hself
  have hxPrefix :=
    fullSliceABAB_to_xEvaluatedSliceBABAtensorAvg
      params strategy family zeta hnorm hself
  have htail :=
    xEvaluatedFullSliceABABtensor_to_evaluatedSliceABABAvg
      params strategy family zeta hnorm hself
  have hsecond :=
    xEvaluatedFullSliceABABAvg_to_xEvaluatedFullSliceABABtensorAvg
      params strategy family zeta hnorm hself
  have hclose := abs_sub_le_of_two_step yClose hsecond
  have hclose_bound :
      |xEvaluatedSliceBABAtensorAvg params strategy family -
          xEvaluatedFullSliceABABtensorAvg params strategy family| ≤
        2 * Real.sqrt zeta := by
    calc
      |xEvaluatedSliceBABAtensorAvg params strategy family -
          xEvaluatedFullSliceABABtensorAvg params strategy family|
        ≤ Real.sqrt zeta + Real.sqrt zeta := hclose
      _ = 2 * Real.sqrt zeta := by ring
  have hprefix := abs_sub_le_of_two_step hxPrefix hclose_bound
  have h := abs_sub_le_of_two_step hprefix htail
  calc
    |fullSliceABABAvg params strategy family -
        evaluatedSliceABABAvg params strategy family|
      ≤ (((↑params.m : Error) * ↑params.d / ↑params.q + Real.sqrt zeta) +
          2 * Real.sqrt zeta) +
          ((↑params.m : Error) * ↑params.d / ↑params.q + Real.sqrt zeta) := h
    _ = 2 * ((↑params.m : Error) * ↑params.d / ↑params.q) +
          4 * Real.sqrt zeta := by ring

end MIPStarRE.LDT.Commutativity
