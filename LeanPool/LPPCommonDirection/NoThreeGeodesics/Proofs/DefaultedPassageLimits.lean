/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.Busemann.Process.ForwardLastPassageMeasurability
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.PassageMeasurable
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Order.Lattice

/-!
# Measurable passage limits with a zero default

A sequence of measurable passage differences has a measurable limit when zero is used outside
its convergence set. The finite differences and their limits are measurable from the appropriate
forward or future weights. This supports Theorem 3.4 and Lemma 7.2 of *Geodesics with a common
direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped Topology

namespace LPP.NoThreeGeodesics

/-- A convergent sequence is assigned its finite limit by `limitOrZero`, the default used for
forward passage differences in Lemma 7.2. -/
theorem limitOrZero_eq_of_tendsto (s : ℕ → ℝ) (r : ℝ)
    (h : Tendsto s atTop (𝓝 r)) : limitOrZero s = r := by
  have hExists : ∃ q : ℝ, Tendsto s atTop (𝓝 q) := ⟨r, h⟩
  unfold limitOrZero
  rw [dite_eq_left hExists]
  exact tendsto_nhds_unique (Classical.choose_spec hExists) h

/-- A sequence without a finite limit receives the specified zero default in `limitOrZero`,
for the measurable representatives used to prove Lemma 7.2. -/
theorem limitOrZero_eq_zero_of_no_finite_limit (s : ℕ → ℝ)
    (h : ¬ ∃ r : ℝ, Tendsto s atTop (𝓝 r)) : limitOrZero s = 0 := by
  unfold limitOrZero
  exact dite_eq_right h

/-- The unique-limit definition agrees with the zero-defaulted limit, including when the finite
limit fails to exist (Theorem 3.4). -/
theorem forwardBusemannVersion_eq_limitOrZero
    (u : Lattice) (ξ : Direction) (x y : Lattice) (ω : WeightEnvironment) :
    forwardBusemannVersion u ξ x y ω =
      limitOrZero (fun n =>
        reachablePassageDifference ω x y (directionalTarget u ξ n)) := by
  classical
  unfold forwardBusemannVersion
  by_cases hUnique : ∃! b : ℝ,
      Tendsto
        (fun n => reachablePassageDifference ω x y (directionalTarget u ξ n))
        atTop (𝓝 b)
  · rw [dite_eq_left hUnique]
    -- On the convergence set both definitions choose the unique real limit.
    exact (limitOrZero_eq_of_tendsto _ _
      (Classical.choose_spec hUnique.exists)).symm
  · rw [dite_eq_right hUnique]
    -- Any finite limit would be unique in ℝ, contradicting this branch.
    have hNoLimit : ¬ ∃ r : ℝ,
        Tendsto
          (fun n => reachablePassageDifference ω x y (directionalTarget u ξ n))
          atTop (𝓝 r) := by
      rintro ⟨r, hr⟩
      exact hUnique ⟨r, hr, fun s hs => (tendsto_nhds_unique hr hs).symm⟩
    exact (limitOrZero_eq_zero_of_no_finite_limit _ hNoLimit).symm

/-- A zero-defaulted finite limit of measurable real functions is measurable, whether or not the
pointwise sequence converges (Lemma 7.2). -/
theorem measurable_limitOrZero {Ω : Type*} [MeasurableSpace Ω]
    (f : ℕ → Ω → ℝ) (hf : ∀ n, Measurable (f n)) :
    Measurable (fun ω => limitOrZero (fun n => f n ω)) := by
  classical
  -- Record the convergence locus, which is measurable for measurable sequences.
  let converges : Set Ω :=
    {ω | ∃ r : ℝ, Tendsto (fun n => f n ω) atTop (𝓝 r)}
  have hConverges : MeasurableSet converges := by
    exact StronglyMeasurable.measurableSet_exists_tendsto
      (fun n => (hf n).stronglyMeasurable)
  have hLimit : Measurable (fun ω => limUnder atTop (fun n => f n ω)) :=
    (StronglyMeasurable.limUnder
      (fun n => (hf n).stronglyMeasurable)).measurable
  -- On the convergence locus use the limit; use zero elsewhere.
  have hEq : (fun ω => limitOrZero (fun n => f n ω)) =
      fun ω => if ω ∈ converges then limUnder atTop (fun n => f n ω) else 0 := by
    funext ω
    by_cases hω : ω ∈ converges
    · rcases hω with ⟨r, hr⟩
      have hmem : ω ∈ converges := ⟨r, hr⟩
      rw [limitOrZero_eq_of_tendsto _ _ hr, hr.limUnder_eq]
      simp [converges, hmem]
    · have hNo : ¬ ∃ r : ℝ, Tendsto (fun n => f n ω) atTop (𝓝 r) := by
        intro h
        exact hω h
      rw [limitOrZero_eq_zero_of_no_finite_limit _ hNo]
      simp [converges, hω]
  rw [hEq]
  exact Measurable.ite hConverges hLimit measurable_const

/-- Passage to a fixed reachable target is measurable from any forward quadrant containing its
start (Theorem 3.4). -/
theorem measurable_forward_passageTo_of_le
    (u a v : Lattice) (hua : u ≤ a) :
    @Measurable WeightEnvironment ℝ (forwardWeightSigma u) inferInstance
      (fun ω => passageTo ω a v) := by
  let : MeasurableSpace WeightEnvironment := forwardWeightSigma u
  -- Passage to a reachable target depends only on weights northeast of its start.
  unfold passageTo
  split_ifs with hav
  · exact measurable_forward_lastPassage_of_le u a hua (natDisplacement a v)
  · exact measurable_const

/-- The weights in a forward quadrant lie in every future sigma field whose cutoff is no higher
than the quadrant's starting level (`eq:kSm`). -/
theorem forwardQuadrantSigma_le_futureSigma_of_cutoff
    (u : Lattice) (m : ℤ) (hm : m ≤ antidiagonalLevel u) :
    forwardWeightSigma u ≤ futureSigma m := by
  let : MeasurableSpace WeightEnvironment := futureSigma m
  have hCoordinate (x : {x : Lattice // u ≤ x}) :
      Measurable[futureSigma m] (fun ω : WeightEnvironment => ω x.val) := by
    have hxLevel : m ≤ antidiagonalLevel x.val := by
      change m ≤ x.val.1 + x.val.2
      change m ≤ u.1 + u.2 at hm
      exact hm.trans (add_le_add x.property.1 x.property.2)
    change Measurable[
      ⨆ z : Lattice, ⨆ _ : m ≤ antidiagonalLevel z,
        MeasurableSpace.comap (fun ω : WeightEnvironment => ω z) inferInstance]
      (fun ω : WeightEnvironment => ω x.val)
    exact Measurable.iSup' x.val
      (Measurable.iSup' hxLevel (comap_measurable _))
  have hQuadrant : Measurable[futureSigma m]
      (fun ω : WeightEnvironment =>
        fun x : {x : Lattice // u ≤ x} => ω x.val) :=
    measurable_pi_iff.mpr hCoordinate
  simpa only [forwardWeightSigma] using hQuadrant.comap_le

/-- Raising the future cutoff can only reduce its sigma field (`eq:kSm`). -/
theorem futureSigma_antitone {m n : ℤ} (hmn : m ≤ n) :
    futureSigma n ≤ futureSigma m := by
  unfold futureSigma
  refine iSup_le fun z => iSup_le fun hz => ?_
  exact le_iSup_of_le z (le_iSup_of_le (hmn.trans hz) le_rfl)

/-- Every future sigma field is included in the ambient environment sigma field (`eq:kSm`). -/
theorem futureSigma_le_ambientSigma (m : ℤ) :
    futureSigma m ≤ (inferInstance : MeasurableSpace WeightEnvironment) := by
  unfold futureSigma
  refine iSup_le fun z => iSup_le fun _ => ?_
  exact le_iSup_of_le z le_rfl

/-- Passage to a reachable target is future measurable when its starting site lies above the
cutoff (Theorem 3.4). -/
theorem measurable_future_passageTo_of_level
    (m : ℤ) (a v : Lattice) (hma : m ≤ antidiagonalLevel a) :
    @Measurable WeightEnvironment ℝ (futureSigma m) inferInstance
      (fun ω => passageTo ω a v) := by
  have hForward := measurable_forward_passageTo_of_le a a v le_rfl
  exact hForward.mono
    (forwardQuadrantSigma_le_futureSigma_of_cutoff a m hma) le_rfl

/-- A finite difference with a common target is forward measurable even when its zero default is
used for an unreachable target (Theorem 3.4). -/
theorem measurable_forward_reachablePassageDifference
    (v : Lattice) :
    IsForwardMeasurable
      (fun x y ω => reachablePassageDifference ω x y v) := by
  intro u x y hux huy
  let : MeasurableSpace WeightEnvironment := forwardWeightSigma u
  -- The common-target difference is a difference of forward passage times.
  change @Measurable WeightEnvironment ℝ (forwardWeightSigma u) inferInstance
    (fun ω => reachablePassageDifference ω x y v)
  unfold reachablePassageDifference
  split_ifs with hreach
  · change Measurable (fun ω => lastPassage ω x (natDisplacement x v) -
      lastPassage ω y (natDisplacement y v))
    exact (measurable_forward_lastPassage_of_le u x hux _).sub
      (measurable_forward_lastPassage_of_le u y huy _)
  · exact measurable_const

/-- A finite-target passage difference is measurable on the full environment space, including
its unreachable-target zero branch (`eq:Api`). -/
theorem measurable_finiteTargetDifference
    (π : ℕ → Lattice) (x y : Lattice) (n : ℕ) :
    Measurable (fun ω : WeightEnvironment =>
      finiteTargetDifference ω π x y n) := by
  classical
  unfold finiteTargetDifference
  split_ifs with hreach
  · exact (measurable_lastPassage x (natDisplacement x (π n))).sub
      (measurable_lastPassage y (natDisplacement y (π n)))
  · exact measurable_const

/-- A version for Theorem 3.4 with a zero default is forward measurable. Its value is zero on
configurations where the deterministic finite differences do not have a finite limit. -/
theorem forwardBusemannVersion_isForwardMeasurable (u : Lattice) (ξ : Direction) :
    IsForwardMeasurable (fun x y ω => forwardBusemannVersion u ξ x y ω) := by
  intro v x y hvx hvy
  let : MeasurableSpace WeightEnvironment := forwardWeightSigma v
  -- Each deterministic finite approximation is measurable from the quadrant.
  have hApprox (n : ℕ) :
      @Measurable WeightEnvironment ℝ (forwardWeightSigma v) inferInstance
        (fun ω => reachablePassageDifference ω x y (directionalTarget u ξ n)) :=
    measurable_forward_reachablePassageDifference
      (directionalTarget u ξ n) v x y hvx hvy
  have hLimit : Measurable (fun ω => limitOrZero
      (fun n => reachablePassageDifference ω x y (directionalTarget u ξ n))) :=
    measurable_limitOrZero
      (fun n ω => reachablePassageDifference ω x y (directionalTarget u ξ n)) hApprox
  -- Replace the unique-limit definition by its measurable defaulted form.
  have hEq : (fun ω => forwardBusemannVersion u ξ x y ω) =
      (fun ω => limitOrZero
        (fun n => reachablePassageDifference ω x y (directionalTarget u ξ n))) := by
    funext ω
    exact forwardBusemannVersion_eq_limitOrZero u ξ x y ω
  change Measurable (fun ω => forwardBusemannVersion u ξ x y ω)
  exact hEq ▸ hLimit

/-- The deterministic-target passage difference is forward measurable, with zero as its
finite-limit failure default (`eq:buslim`, Lemma 7.2). -/
theorem forwardIncrement_isForwardMeasurable (ξ : Direction) :
    IsForwardMeasurable (fun a b ω => forwardIncrement ξ a b ω) := by
  intro u a b hua hub
  let : MeasurableSpace WeightEnvironment := forwardWeightSigma u
  -- Every passage in the deterministic difference starts northeast of u.
  have hApprox (n : ℕ) :
      @Measurable WeightEnvironment ℝ (forwardWeightSigma u) inferInstance
        (fun ω => passageTo ω a (deterministicTarget ξ n) -
          passageTo ω b (deterministicTarget ξ n)) :=
    (measurable_forward_passageTo_of_le u a (deterministicTarget ξ n) hua).sub
      (measurable_forward_passageTo_of_le u b (deterministicTarget ξ n) hub)
  change Measurable (fun ω => limitOrZero
    (fun n => passageTo ω a (deterministicTarget ξ n) -
      passageTo ω b (deterministicTarget ξ n)))
  exact measurable_limitOrZero
    (fun n ω => passageTo ω a (deterministicTarget ξ n) -
      passageTo ω b (deterministicTarget ξ n)) hApprox

end LPP.NoThreeGeodesics
