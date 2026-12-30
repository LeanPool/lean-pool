/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DefaultedPassageLimits
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceDirectedTargets
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FixedDirectionBusemann
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FixedDirectionData
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessMeasurability
import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.SplitWeightMoments
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic

/-!
# Forward versions of fixed-direction Busemann fields

Passage differences to deterministic targets give a version measurable from future weights above
a cutoff below both starting sites. This version agrees with both branches at all lattice pairs,
simultaneously for countably many fixed directions. This supports Theorem 3.4 of *Geodesics with
a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

private theorem orderedPassage_eq_lastPassage (ω : WeightEnvironment)
    (x v : Lattice) (h : x ≤ v) :
    orderedPassage ω ⟨(x, v), h⟩ =
      lastPassage ω x (natDisplacement x v) := rfl

private theorem deterministicTarget_data (g : DifferentiableShape) (ξ : Direction) :
    IsFaceDirectedSequence g ξ (fun n => deterministicTarget ξ n) := by
  let a : ℝ := (ξ.val.1 : ℝ)
  let b : ℝ := (ξ.val.2 : ℝ)
  let X : ℕ → ℝ := fun n => ((deterministicTarget ξ n).1 : ℝ)
  let Y : ℕ → ℝ := fun n => ((deterministicTarget ξ n).2 : ℝ)
  have ha : 0 < a := by
    dsimp [a]
    exact_mod_cast ξ.property.1
  have hb : 0 < b := by
    dsimp [b]
    exact_mod_cast ξ.property.2.1
  have hab : a + b = 1 := by
    dsimp [a, b]
    exact_mod_cast ξ.property.2.2
  have hOneSub : 1 - a = b := by linarith
  have hCoordinates : (a, b) = quadrantInclusion ξ.val := rfl
  -- The floor error vanishes after division by n, giving the first slope.
  have hFloorCast (n : ℕ) :
      ((⌊(n : ℝ) * a⌋ : ℤ) : ℝ) = (⌊(n : ℝ) * a⌋₊ : ℝ) := by
    have h := Int.natCast_floor_eq_floor
      (mul_nonneg (Nat.cast_nonneg n) ha.le)
    exact_mod_cast h.symm
  have hXRatio : Tendsto (fun n => X n / (n : ℝ)) atTop (𝓝 a) := by
    refine Tendsto.congr' (Eventually.of_forall fun n => ?_)
      (LPPDifferentiability.tendsto_nat_floor_mul_div_nat a ha.le)
    dsimp [X, deterministicTarget, a]
    exact congrArg (fun z : ℝ => z / (n : ℝ)) (hFloorCast n).symm
  have hTargetSum (n : ℕ) : X n + Y n = (n : ℝ) := by
    simp only [X, Y, deterministicTarget, Int.cast_sub, Int.cast_natCast]
    ring
  -- Each target has level n and nonnegative coordinates, hence norm n.
  have hFloorNonneg (n : ℕ) : 0 ≤ ⌊(n : ℝ) * a⌋ := by
    apply Int.floor_nonneg.mpr
    exact mul_nonneg (Nat.cast_nonneg n) ha.le
  have hFloorLe (n : ℕ) : ⌊(n : ℝ) * a⌋ ≤ (n : ℤ) := by
    apply Int.floor_le_iff.mpr
    have haLe : a ≤ 1 := by linarith [hb, hab]
    have hReal : (n : ℝ) * a < (n : ℝ) + 1 := by
      have hMul : (n : ℝ) * a ≤ (n : ℝ) := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left haLe (Nat.cast_nonneg n)
      linarith
    exact_mod_cast hReal
  have hTargetNorm (n : ℕ) : latticeNorm (deterministicTarget ξ n) = (n : ℝ) := by
    have hXNonneg : 0 ≤ X n := by
      dsimp [X, deterministicTarget]
      exact_mod_cast hFloorNonneg n
    have hYNonneg : 0 ≤ Y n := by
      dsimp [Y, deterministicTarget]
      have hFloorLeAtN := hFloorLe n
      exact_mod_cast (show (0 : ℤ) ≤ (n : ℤ) - ⌊(n : ℝ) * a⌋ by omega)
    change |X n| + |Y n| = (n : ℝ)
    rw [abs_of_nonneg hXNonneg, abs_of_nonneg hYNonneg]
    exact hTargetSum n
  have hNormTop :
      Tendsto (fun n => latticeNorm (deterministicTarget ξ n)) atTop atTop := by
    have hEq : (fun n => latticeNorm (deterministicTarget ξ n)) =ᶠ[atTop]
        fun n => (n : ℝ) := Eventually.of_forall hTargetNorm
    exact (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).congr' hEq.symm
  -- Normalized targets converge to ξ, which lies in its own exposed face.
  have hNormalizedEq :
      (fun n => normalizedLatticePoint (deterministicTarget ξ n)) =ᶠ[atTop]
        (fun n => (X n / (n : ℝ), 1 - X n / (n : ℝ))) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have hY : Y n = (n : ℝ) - X n := by linarith [hTargetSum n]
    change (X n / latticeNorm (deterministicTarget ξ n),
        Y n / latticeNorm (deterministicTarget ξ n)) = _
    rw [hTargetNorm n]
    ext
    · rfl
    · calc
        Y n / (n : ℝ) = ((n : ℝ) - X n) / (n : ℝ) := by rw [hY]
        _ = (n : ℝ) / (n : ℝ) - X n / (n : ℝ) := by rw [sub_div]
        _ = 1 - X n / (n : ℝ) := by rw [div_self hnReal]
  have hNormalizedLimit :
      Tendsto (fun n => normalizedLatticePoint (deterministicTarget ξ n)) atTop
        (𝓝 (a, b)) := by
    have hProduct : Tendsto (fun n => (X n / (n : ℝ), 1 - X n / (n : ℝ)))
        atTop (𝓝 (a, 1 - a)) :=
      Tendsto.prodMk_nhds hXRatio
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hXRatio)
    have hProduct' : Tendsto
        (fun n => (X n / (n : ℝ), 1 - X n / (n : ℝ))) atTop (𝓝 (a, b)) := by
      simpa only [hOneSub] using hProduct
    exact hProduct'.congr' hNormalizedEq.symm
  have hFaceMember :
      quadrantInclusion ξ.val ∈ quadrantInclusion '' (Subtype.val '' 𝒰[g, ξ]) :=
    ⟨ξ.val, ⟨ξ, rfl, rfl⟩, rfl⟩
  have hDirected : IsFaceDirectedSequence g ξ
      (fun n => deterministicTarget ξ n) := by
    refine ⟨hNormTop, ?_⟩
    intro η hη
    obtain ⟨φ, hφ, hφTop⟩ := MapClusterPt.exists_seq_tendsto hη
    have hLimit :
        Tendsto (fun k => normalizedLatticePoint (deterministicTarget ξ (φ k)))
          atTop (𝓝 (quadrantInclusion ξ.val)) := by
      rw [← hCoordinates]
      exact hNormalizedLimit.comp hφTop
    have hEta : η = quadrantInclusion ξ.val := tendsto_nhds_unique hφ hLimit
    rw [hEta]
    exact hFaceMember
  exact hDirected

/-- A forward increment is measurable in every future sigma field whose cutoff is no higher than
the level of either starting site, by the finite passage approximations in `eq:buslim`. -/
theorem measurable_forwardIncrement_future
    (ξ : Direction) (m : ℤ) (a b : Lattice)
    (hma : m ≤ antidiagonalLevel a) (hmb : m ≤ antidiagonalLevel b) :
    @Measurable WeightEnvironment ℝ (futureSigma m) inferInstance
      (forwardIncrement ξ a b) := by
  let : MeasurableSpace WeightEnvironment := futureSigma m
  have hApprox (n : ℕ) :
      @Measurable WeightEnvironment ℝ (futureSigma m) inferInstance
        (fun ω => passageTo ω a (deterministicTarget ξ n) -
          passageTo ω b (deterministicTarget ξ n)) :=
    (measurable_future_passageTo_of_level m a _ hma).sub
      (measurable_future_passageTo_of_level m b _ hmb)
  change Measurable[futureSigma m]
    (fun ω => limitOrZero (fun n =>
      passageTo ω a (deterministicTarget ξ n) -
        passageTo ω b (deterministicTarget ξ n)))
  exact measurable_limitOrZero
    (fun n ω => passageTo ω a (deterministicTarget ξ n) -
      passageTo ω b (deterministicTarget ξ n)) hApprox

/-- For a fixed direction, the deterministic version in `eq:buslim` is measurable from future
weights at each cutoff no higher than the levels of both starting sites and agrees with both
signs simultaneously. -/
theorem Proof.fixed_direction_forward_version
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) (ξ : Direction) :
    (∀ (m : ℤ) (a b : Lattice),
      m ≤ antidiagonalLevel a → m ≤ antidiagonalLevel b →
      @Measurable WeightEnvironment ℝ (futureSigma m) inferInstance
        (forwardIncrement ξ a b)) ∧
    (∀ᵐ ω ∂weightLaw μ, ∀ a b : Lattice,
      forwardIncrement ξ a b ω = B⁻[P, ξ] ω a b ∧
      forwardIncrement ξ a b ω = B⁺[P, ξ] ω a b) := by
  classical
  -- Every finite approximation uses only weights at or above the cutoff.
  refine ⟨?_, ?_⟩
  · intro m a b hma hmb
    let : MeasurableSpace WeightEnvironment := futureSigma m
    exact measurable_forwardIncrement_future ξ m a b hma hmb
  -- All deterministic-target limits hold on one event; sign agreement identifies both branches.
  · have hFixed := Proof.fixed_direction_busemann μ hμ hneg hpos g hShape P ξ
    obtain ⟨_, _, _, hLimitEvent⟩ := hFixed
    obtain ⟨Ωξ, hΩMeas, _, hΩFull, _, hΩLimits⟩ := hLimitEvent
    have hΩAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ, ω ∈ Ωξ :=
      (mem_ae_iff_prob_eq_one hΩMeas).2 hΩFull
    have hSign := Proof.fixed_direction_sign_agreement P ξ
    have hSignAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ,
        ω ∈ fixedDirectionSignEvent P ξ :=
      (mem_ae_iff_prob_eq_one hSign.1).2 hSign.2.1
    have hDirected := deterministicTarget_data g ξ
    have hMoment := has_absolute_moment_above_two_of_part_moments μ hneg hpos
    have hReach (a b : Lattice) :
        ∀ᶠ n : ℕ in atTop, a ≤ deterministicTarget ξ n ∧ b ≤ deterministicTarget ξ n := by
      obtain ⟨N, hN⟩ := faceDirectedSequence_eventually_reaches
        μ hμ hMoment g hShape ξ (fun n => deterministicTarget ξ n) hDirected (a ⊔ b)
      have haSup : a ≤ a ⊔ b := le_sup_left
      have hbSup : b ≤ a ⊔ b := le_sup_right
      exact eventually_atTop.2 ⟨N, fun n hn =>
        ⟨haSup.trans (hN n hn), hbSup.trans (hN n hn)⟩⟩
    have hPairLimit (a b : Lattice) (ω : WeightEnvironment) (hω : ω ∈ Ωξ) :
        Tendsto
          (fun n => passageTo ω a (deterministicTarget ξ n) -
            passageTo ω b (deterministicTarget ξ n))
          atTop (𝓝 (B⁺[P, ξ] ω a b)) := by
      have hPassage := (hΩLimits ω hω).2.2.2
        (fun n => deterministicTarget ξ n) hDirected a b
      have hApprox :
          (fun n => passageTo ω a (deterministicTarget ξ n) -
            passageTo ω b (deterministicTarget ξ n)) =ᶠ[atTop]
          (fun n => reachablePassageDifference ω a b (deterministicTarget ξ n)) := by
        filter_upwards [hReach a b] with n hn
        simp [passageTo, reachablePassageDifference, orderedPassage_eq_lastPassage, hn]
      exact hPassage.congr' hApprox.symm
    filter_upwards [hΩAE, hSignAE] with ω hω hωSign
    have hSigns : B⁻[P, ξ] ω = B⁺[P, ξ] ω :=
      hSign.2.2.2 ω hωSign
    intro a b
    have hLimit := hPairLimit a b ω hω
    have hForward : forwardIncrement ξ a b ω = B⁺[P, ξ] ω a b := by
      change limitOrZero (fun n =>
        passageTo ω a (deterministicTarget ξ n) -
          passageTo ω b (deterministicTarget ξ n)) = _
      exact limitOrZero_eq_of_tendsto _ _ hLimit
    exact ⟨hForward.trans (congrFun (congrFun hSigns.symm a) b), hForward⟩

/-- The deterministic passage version and both Busemann branches agree at every pair of sites,
as in equation `eq:buslim`. -/
def forwardAgreementEvent
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (ξ : Direction) :
    Set WeightEnvironment :=
  ⋂ a : Lattice, ⋂ b : Lattice,
    {ω | forwardIncrement ξ a b ω = B⁻[P, ξ] ω a b ∧
      forwardIncrement ξ a b ω = B⁺[P, ξ] ω a b}

/-- Simultaneous forward agreement on a countable direction set, as in `eq:buslim`. -/
def forwardAgreementEventOn
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (D : Set Direction) :
    Set WeightEnvironment :=
  ⋂ ξ : {ξ : Direction // ξ ∈ D}, forwardAgreementEvent P ξ.val

/-- Membership records forward agreement for every lattice pair, as in equation `eq:buslim`. -/
theorem mem_forwardAgreementEvent_iff
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (ξ : Direction) (ω : WeightEnvironment) :
    ω ∈ forwardAgreementEvent P ξ ↔
      ∀ a b : Lattice,
        forwardIncrement ξ a b ω = B⁻[P, ξ] ω a b ∧
        forwardIncrement ξ a b ω = B⁺[P, ξ] ω a b := by
  simp [forwardAgreementEvent]

/-- Membership means that the forward limit agrees with both branches at each direction in the
given set (`eq:buslim`). -/
theorem mem_forwardAgreementEventOn_iff
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (D : Set Direction)
    (ω : WeightEnvironment) :
    ω ∈ forwardAgreementEventOn P D ↔
      ∀ ξ ∈ D, ∀ a b : Lattice,
        forwardIncrement ξ a b ω = B⁻[P, ξ] ω a b ∧
        forwardIncrement ξ a b ω = B⁺[P, ξ] ω a b := by
  constructor
  · intro h ξ hξ
    exact (mem_forwardAgreementEvent_iff P ξ ω).mp
      (Set.mem_iInter.mp h ⟨ξ, hξ⟩)
  · intro h
    apply Set.mem_iInter.mpr
    intro ξ
    exact (mem_forwardAgreementEvent_iff P ξ.val ω).mpr (h ξ.val ξ.property)

/-- Every fixed-direction forward increment is measurable on the full environment sigma field,
by placing both starts in a common future (`eq:buslim`). -/
theorem measurable_forwardIncrement_ambient (ξ : Direction) (a b : Lattice) :
    Measurable (forwardIncrement ξ a b) := by
  let m := min (antidiagonalLevel a) (antidiagonalLevel b)
  have hFuture : @Measurable WeightEnvironment ℝ (futureSigma m)
      inferInstance (forwardIncrement ξ a b) :=
    measurable_forwardIncrement_future ξ m a b (min_le_left _ _) (min_le_right _ _)
  exact hFuture.mono (futureSigma_le_ambientSigma m) le_rfl

/-- The event where the forward limit agrees with both Busemann branches is measurable
(`eq:buslim`). -/
theorem forwardAgreementEvent_measurable
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (ξ : Direction) :
    MeasurableSet (forwardAgreementEvent P ξ) := by
  have hPair (a b : Lattice) :
      MeasurableSet {ω : WeightEnvironment |
        forwardIncrement ξ a b ω = B⁻[P, ξ] ω a b ∧
        forwardIncrement ξ a b ω = B⁺[P, ξ] ω a b} := by
    have hForward := measurable_forwardIncrement_ambient ξ a b
    have hMinus : Measurable (fun ω : WeightEnvironment => B⁻[P, ξ] ω a b) := by
      simpa [branchField] using measurable_branchField_fixed P ξ false a b
    have hPlus : Measurable (fun ω : WeightEnvironment => B⁺[P, ξ] ω a b) := by
      simpa [branchField] using measurable_branchField_fixed P ξ true a b
    exact (measurableSet_eq_fun hForward hMinus).inter
      (measurableSet_eq_fun hForward hPlus)
  change MeasurableSet (⋂ a : Lattice, ⋂ b : Lattice,
    {ω | forwardIncrement ξ a b ω = B⁻[P, ξ] ω a b ∧
      forwardIncrement ξ a b ω = B⁺[P, ξ] ω a b})
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => hPair a b

/-- Each fixed direction has full-probability forward agreement at every lattice pair, as in
equation `eq:buslim`. -/
theorem forwardAgreementEvent_full
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) (ξ : Direction) :
    weightLaw μ (forwardAgreementEvent P ξ) = 1 := by
  have hMeas := forwardAgreementEvent_measurable P ξ
  have hAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ,
      ω ∈ forwardAgreementEvent P ξ := by
    filter_upwards
      [(Proof.fixed_direction_forward_version μ hμ hneg hpos g hShape P ξ).2]
      with ω hω
    exact (mem_forwardAgreementEvent_iff P ξ ω).mpr hω
  exact (mem_ae_iff_prob_eq_one hMeas).mp hAE

/-- The countable forward-agreement intersection is measurable, as in `eq:buslim`. -/
theorem forwardAgreementEventOn_measurable
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (D : Set Direction)
    (hDcount : D.Countable) :
    MeasurableSet (forwardAgreementEventOn P D) := by
  let : Countable {ξ : Direction // ξ ∈ D} := hDcount.to_subtype
  exact MeasurableSet.iInter fun ξ => forwardAgreementEvent_measurable P ξ.val

/-- Countably many fixed directions share forward agreement on one full event, as in
`eq:buslim`. -/
theorem forwardAgreementEventOn_full
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) (D : Set Direction)
    (hDcount : D.Countable) :
    weightLaw μ (forwardAgreementEventOn P D) = 1 := by
  let : Countable {ξ : Direction // ξ ∈ D} := hDcount.to_subtype
  have hMeas := forwardAgreementEventOn_measurable P D hDcount
  have hAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ,
      ω ∈ forwardAgreementEventOn P D := by
    have hAll : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ,
        ∀ ξ : {ξ : Direction // ξ ∈ D},
          ω ∈ forwardAgreementEvent P ξ.val := by
      apply ae_all_iff.mpr
      intro ξ
      exact (mem_ae_iff_prob_eq_one (forwardAgreementEvent_measurable P ξ.val)).2
        (forwardAgreementEvent_full μ hμ hneg hpos g hShape P ξ.val)
    filter_upwards [hAll] with ω hω
    exact (mem_forwardAgreementEventOn_iff P D ω).2 fun ξ hξ =>
      (mem_forwardAgreementEvent_iff P ξ ω).mp (hω ⟨ξ, hξ⟩)
  exact (mem_ae_iff_prob_eq_one hMeas).mp hAE

end LPP.NoThreeGeodesics
