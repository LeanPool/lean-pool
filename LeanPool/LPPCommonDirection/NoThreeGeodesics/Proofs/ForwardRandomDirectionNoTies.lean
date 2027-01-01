/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.AtomlessCoordinateAvoidance
import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.CoordinateLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ForwardCorrection
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DefaultedPassageLimits

/-!
# No ties at forward measurable random directions

The diagonal Busemann increment splits into a future measurable correction and an independent
difference of two weights. Atomlessness makes equality with that correction have probability
zero at each specified vertex. This supports Lemma 7.2 of *Geodesics with a common direction in
the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/-- Independent real random variables agree with probability zero when the first variable has an
atomless law. -/
private theorem ae_ne_of_independent_atomless
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hIndep : IndepFun X Y P)
    (hAtomless : ∀ c : ℝ, P {ω | X ω = c} = 0) :
    ∀ᵐ ω ∂P, X ω ≠ Y ω := by
  have hDiagonalMeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hMarginalAtomless (c : ℝ) : (P.map X) {c} = 0 := by
    rw [Measure.map_apply hX (measurableSet_singleton c)]
    exact hAtomless c
  have hProductNullSwap : ((P.map Y).prod (P.map X))
      {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    apply Measure.measure_prod_null_of_ae_null hDiagonalMeas
    exact Filter.Eventually.of_forall fun t => by
      have hSection : Prod.mk t ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = ({t} : Set ℝ) := by
        ext s
        change (t = s) ↔ s = t
        exact eq_comm
      change (P.map X) (Prod.mk t ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
      rw [hSection]
      exact hMarginalAtomless t
  have hProductNull : ((P.map X).prod (P.map Y))
      {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    calc
      ((P.map X).prod (P.map Y)) {p : ℝ × ℝ | p.1 = p.2} =
          (Measure.map Prod.swap ((P.map Y).prod (P.map X)))
            {p : ℝ × ℝ | p.1 = p.2} := by rw [Measure.prod_swap]
      _ = ((P.map Y).prod (P.map X))
          (Prod.swap ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) := by
            rw [Measure.map_apply measurable_swap hDiagonalMeas]
      _ = ((P.map Y).prod (P.map X)) {p : ℝ × ℝ | p.1 = p.2} := by
            congr 1
            ext p
            exact eq_comm
      _ = 0 := hProductNullSwap
  have hComplement : {ω : Ω | ¬ X ω ≠ Y ω} =
      (fun ω => (X ω, Y ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, not_not]
    rfl
  rw [ae_iff]
  change P {ω | ¬ X ω ≠ Y ω} = 0
  rw [hComplement, ← Measure.map_apply (hX.prodMk hY) hDiagonalMeas,
    hIndep.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
  exact hProductNull

/-- *Geodesics with a common direction*, Lemma 7.2.

For each specified forward measurable random direction, neither Busemann branch has a tie at
the specified vertex. -/
theorem Proof.no_tie_at_forward_random_direction
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g)
    (x : Lattice) (Θ : WeightEnvironment → ClosedDirection)
    (hΘ : @Measurable WeightEnvironment ClosedDirection
      (futureSigma (antidiagonalLevel x + 2)) inferInstance Θ) :
    ∀ᵐ ω ∂weightLaw μ, ∀ ξ : Direction,
      closedDirection ξ = Θ ω →
      ∀ plus : Bool, ¬HasTie (branchField P ξ plus ω) x := by
  classical
  -- The correction theorem supplies a measurable future value and its exact
  -- reconstruction of either branch along the random direction.
  have hDenseUniv : Dense (Set.univ : Set Direction) := dense_univ
  obtain ⟨D, _, hDcount, hDdense⟩ := hDenseUniv.exists_countable_dense_subset
  obtain ⟨hCorrectionMeasurable, E, hEMeasurable, hEfull, hEsubset,
      hReconstruction⟩ :=
    Proof.forward_correction_spec μ hμ hneg hpos g hShape P
      D hDcount hDdense
  let east : Lattice := x + e₁
  let north : Lattice := x + e₂
  let pairWeights : WeightEnvironment → ℝ × ℝ :=
    fun ω => (ω east, ω north)
  let coordinateSigma : Lattice → MeasurableSpace Environment :=
    fun z => MeasurableSpace.comap (fun ω : Environment => ω z)
      (inferInstance : MeasurableSpace ℝ)
  let futureSites : Set Lattice :=
    {z | antidiagonalLevel x + 2 ≤ antidiagonalLevel z}
  let pairSites : Set Lattice := {east, north}
  -- The adjacent pair occupies level `x + 1`; the correction reads only
  -- coordinates at levels at least `x + 2`.
  have hEastLevel : antidiagonalLevel east = antidiagonalLevel x + 1 := by
    simp [east, antidiagonalLevel, latticeEast]; omega
  have hNorthLevel : antidiagonalLevel north = antidiagonalLevel x + 1 := by
    simp [north, antidiagonalLevel, latticeNorth]; omega
  have hPairFutureDisjoint : Disjoint pairSites futureSites := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hf
    rcases Set.mem_insert_iff.mp hz with he | hn
    · subst z
      change antidiagonalLevel x + 2 ≤ antidiagonalLevel east at hf
      rw [hEastLevel] at hf
      omega
    · have hn : z = north := Set.mem_singleton_iff.mp hn
      subst z
      change antidiagonalLevel x + 2 ≤ antidiagonalLevel north at hf
      rw [hNorthLevel] at hf
      omega
  -- Product coordinates are independent; disjoint site sets give independent
  -- sigma fields for the pair and the full future.
  have hCoordinates : iIndepFun
      (fun z (ω : WeightEnvironment) => ω z) (weightLaw μ) := by
    simpa only [weightLaw] using iIndepFun_environment_eval μ
  have hCoordinateSpaces : iIndep
      (fun z => coordinateSigma z) (weightLaw μ) :=
    (iIndepFun_iff_iIndep (fun _ : Lattice => inferInstance)
      (fun z (ω : WeightEnvironment) => ω z) (weightLaw μ)).mp hCoordinates
  have hCoordinateLe : ∀ z,
      coordinateSigma z ≤ (inferInstance : MeasurableSpace Environment) :=
    fun z => by
      simpa [coordinateSigma, MeasurableSpace.pi] using
        (measurable_pi_apply (X := fun _ : Lattice => ℝ) z).comap_le
  have hSeparatedSpaces : Indep
      (⨆ z ∈ pairSites, coordinateSigma z)
      (⨆ z ∈ futureSites, coordinateSigma z) (weightLaw μ) :=
    indep_iSup_of_disjoint hCoordinateLe hCoordinateSpaces hPairFutureDisjoint
  have hPairSigma_eq :
      ((inferInstance : MeasurableSpace ℝ).prod
        (inferInstance : MeasurableSpace ℝ)).comap pairWeights =
          coordinateSigma east ⊔ coordinateSigma north := by
    dsimp [pairWeights, coordinateSigma]
    exact MeasurableSpace.comap_prodMk _ _
  have hPairSigma_le : coordinateSigma east ⊔ coordinateSigma north ≤
      ⨆ z ∈ pairSites, coordinateSigma z := by
    rw [← hPairSigma_eq, MeasurableSpace.comap_prodMk]
    refine sup_le ?_ ?_
    · exact le_iSup_of_le east (le_iSup_of_le (by simp [pairSites]) le_rfl)
    · exact le_iSup_of_le north (le_iSup_of_le (by simp [pairSites]) le_rfl)
  have hFutureSigma_eq : futureSigma (antidiagonalLevel x + 2) =
      ⨆ z ∈ futureSites, coordinateSigma z := by
    unfold futureSigma
    rfl
  have hPairFuture : Indep (coordinateSigma east ⊔ coordinateSigma north)
      (futureSigma (antidiagonalLevel x + 2)) (weightLaw μ) := by
    exact indep_of_indep_of_le hSeparatedSpaces hPairSigma_le
      (by rw [hFutureSigma_eq])
  -- The pair difference has an atomless law: each product-law fiber is a
  -- singleton section, which has zero one-site mass.
  let difference : WeightEnvironment → ℝ :=
    fun ω => ω east - ω north
  let pairDifference : ℝ × ℝ → ℝ := fun p => p.1 - p.2
  have hPairMeas : @Measurable WeightEnvironment (ℝ × ℝ)
      (coordinateSigma east ⊔ coordinateSigma north) inferInstance
      pairWeights := by
    apply measurable_iff_comap_le.mpr
    exact hPairSigma_eq.le
  have hPairAmbientMeas : @Measurable WeightEnvironment (ℝ × ℝ)
      (inferInstance : MeasurableSpace WeightEnvironment) inferInstance pairWeights := by
    dsimp [pairWeights]
    exact (measurable_pi_apply east).prodMk (measurable_pi_apply north)
  have hPairDifferenceMeas : Measurable pairDifference := by
    dsimp [pairDifference]
    fun_prop
  have hDifferenceMeas : @Measurable WeightEnvironment ℝ
      (inferInstance : MeasurableSpace WeightEnvironment) inferInstance difference := by
    have hEq : difference = pairDifference ∘ pairWeights := by
      funext ω
      rfl
    rw [hEq]
    exact Measurable.comp hPairDifferenceMeas hPairAmbientMeas
  have hPairLaw : (weightLaw μ).map pairWeights = μ.prod μ := by
    have hEastNorth : east ≠ north := by
      intro h
      have hCoord := congrArg Prod.fst h
      simp [east, north, latticeEast, latticeNorth] at hCoord
    have hIndependent := hCoordinates.indepFun hEastNorth
    rw [hIndependent.map_prod_eq_prod_map_map
      (measurable_pi_apply east).aemeasurable
      (measurable_pi_apply north).aemeasurable]
    change ((Measure.infinitePi (fun _ : Lattice => μ)).map
        (fun ω : WeightEnvironment => ω east)).prod
        ((Measure.infinitePi (fun _ : Lattice => μ)).map
          (fun ω : WeightEnvironment => ω north)) = μ.prod μ
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hDifferenceLaw : ∀ c : ℝ,
      (weightLaw μ) {ω | difference ω = c} = 0 := by
    intro c
    let fiber : Set (ℝ × ℝ) := {p | pairDifference p = c}
    have hFiberMeas : MeasurableSet fiber := by
      exact (measurableSet_eq_fun hPairDifferenceMeas measurable_const)
    have hFiberNull : (μ.prod μ) fiber = 0 := by
      apply Measure.measure_prod_null_of_ae_null hFiberMeas
      exact Filter.Eventually.of_forall fun t => by
        have hSection : Prod.mk t ⁻¹' fiber = ({t - c} : Set ℝ) := by
          ext s
          change t - s = c ↔ s = t - c
          constructor <;> intro h <;> linarith
        change μ (Prod.mk t ⁻¹' fiber) = 0
        rw [hSection]
        exact measure_singleton (t - c)
    calc
      (weightLaw μ) {ω | difference ω = c} =
          (weightLaw μ) (pairWeights ⁻¹' fiber) := by
            congr 1
      _ = ((weightLaw μ).map pairWeights) fiber := by
            rw [Measure.map_apply hPairAmbientMeas (by simpa [fiber] using hFiberMeas)]
      _ = 0 := by rw [hPairLaw]; exact hFiberNull
  have hAvoid (plus : Bool) :
      ∀ᵐ ω ∂weightLaw μ,
        difference ω ≠ -(forwardCorrection D g x (Θ ω) plus ω) := by
    have hCorrectionFuture :
        @Measurable WeightEnvironment ℝ
          (futureSigma (antidiagonalLevel x + 2)) inferInstance
          (fun ω => forwardCorrection D g x (Θ ω) plus ω) :=
      hCorrectionMeasurable x plus Θ hΘ
    have hCorrectionAmbient : @Measurable WeightEnvironment ℝ
        (inferInstance : MeasurableSpace WeightEnvironment) inferInstance
        (fun ω => forwardCorrection D g x (Θ ω) plus ω) :=
      hCorrectionFuture.mono
        (futureSigma_le_ambientSigma (antidiagonalLevel x + 2)) le_rfl
    have hPairCorrection : IndepFun pairWeights
        (fun ω => forwardCorrection D g x (Θ ω) plus ω) (weightLaw μ) := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_right
        (indep_of_indep_of_le_left hPairFuture hPairMeas.comap_le)
        hCorrectionFuture.comap_le
    have hDifferenceCorrection : IndepFun difference
        (fun ω => -(forwardCorrection D g x (Θ ω) plus ω)) (weightLaw μ) := by
      exact IndepFun.comp hPairCorrection
        (by simpa [difference, pairDifference] using hPairDifferenceMeas)
        measurable_neg
    exact ae_ne_of_independent_atomless (weightLaw μ) difference
      (fun ω => -(forwardCorrection D g x (Θ ω) plus ω))
      hDifferenceMeas (measurable_neg.comp hCorrectionAmbient) hDifferenceCorrection
      hDifferenceLaw
  have hEae : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ, ω ∈ E :=
    (mem_ae_iff_prob_eq_one hEMeasurable).2 hEfull
  have hAvoidBoth : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ, ∀ plus : Bool,
      difference ω ≠ -(forwardCorrection D g x (Θ ω) plus ω) := by
    filter_upwards [hAvoid false, hAvoid true] with ω hFalse hTrue
    intro plus
    cases plus with
    | false => exact hFalse
    | true => exact hTrue
  filter_upwards [hEae, hAvoidBoth] with ω hω hAvoidAt
  intro ξ hξ plus hTie
  -- On the correction event the selected branch is additive, so a tie makes
  -- its diagonal increment zero.
  have hProcessEvent : ω ∈ P.event := (hEsubset hω).1
  have hCocycles := P.cocycles_on_event ω hProcessEvent ξ
  have hAdd : isAdditive (branchField P ξ plus ω) := by
    cases plus with
    | false => exact hCocycles.1
    | true => exact hCocycles.2.2.1
  have hTie' : branchField P ξ plus ω x east =
      branchField P ξ plus ω x north := by
    simpa only [HasTie, east, north] using hTie
  have hDiagonal : branchField P ξ plus ω east north = 0 := by
    have hAddTriangle := hAdd x east north
    linarith only [hTie', hAddTriangle]
  -- Reconstruction converts the zero increment into equality with the
  -- independent atomless pair difference, which the future correction avoids.
  have hRepr := hReconstruction ω hω ξ plus x
  rw [hξ] at hRepr
  have hDifferenceEq :
      difference ω = -(forwardCorrection D g x (Θ ω) plus ω) := by
    dsimp [difference, east, north]
    linarith only [hDiagonal, hRepr]
  exact (hAvoidAt plus) hDifferenceEq
end LPP.NoThreeGeodesics
