/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.MarkedEventExpectation
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.TiltSubdivision
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DirectionTiltProperties
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.MarkedEventStationarity
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Marked events have probability zero

A fine tilt subdivision covers each marked witness by an overlapping two-step interval. The
expectation estimate on these intervals tends to zero, completing the nullity argument in
Proposition 6.3 of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open Filter MeasureTheory Set LPPDifferentiability LPPStatements LPP.Busemann
open scoped BigOperators Topology

namespace LPP.NoThreeGeodesics

/--
Subdivision in `eq:chain-eta` improves the quadratic estimate `eq:expect` to zero probability
for every marked event.
-/
theorem marked_event_probability_zero
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    {hμ : NotAPointMass μ} {hmoment : HasAbsoluteMomentAbove μ 2}
    (Q : GeodesicBusemannProcess μ g hμ hmoment)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (hShape : IsShapeFunction μ g.val)
    (D : Set Direction) (hDcount : D.Countable) (hDdense : Dense D)
    (ζ₁ ζ₂ : Direction) (hζ₁ : ζ₁ ∈ D) (hζ₂ : ζ₂ ∈ D)
    (horder : TiltStrictlyBefore (directionTilt g ζ₁) (directionTilt g ζ₂))
    (δ : ℚ) (hδ : 0 < δ) (z : Lattice) :
    weightLaw μ
      (markedEvent Q.toDirectionIndexedBusemannProcess D ζ₁ ζ₂ δ z) = 0 := by
  classical
  -- In Proposition 6.3, `eq:mark-stat` first reduces every site to the origin.
  suffices hOriginNull : weightLaw μ
      (markedEvent Q.toDirectionIndexedBusemannProcess D ζ₁ ζ₂ δ (0, 0)) = 0 by
    rw [(Proof.marked_event_stationarity Q hShape D hDcount ζ₁ ζ₂ δ z).2]
    exact hOriginNull
  -- Count, expectation and subdivision now prove that origin probability is zero. The two
  -- derivations of the absolute moment give the same process data.
  have hmomentEq : hmoment =
      has_absolute_moment_above_two_of_part_moments μ hneg hpos :=
    Subsingleton.elim _ _
  subst hmoment
  let P := Q.toDirectionIndexedBusemannProcess
  let h₁ := directionTilt g ζ₁
  let h₂ := directionTilt g ζ₂
  let p₀ := weightLaw μ (markedEvent P D ζ₁ ζ₂ δ (0, 0))
  have htilt := Proof.directionTilt_continuous_and_ordered μ hμ hneg hpos g hShape
  have hmono : ∀ ξ ζ : Direction, (ξ.val.1 : ℝ) ≤ (ζ.val.1 : ℝ) →
      (directionTilt g ξ).1 ≤ (directionTilt g ζ).1 ∧
        (directionTilt g ζ).2 ≤ (directionTilt g ξ).2 := htilt.2.1
  have hδReal : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have hinvNonneg : 0 ≤ (δ : ℝ)⁻¹ := (inv_nonneg.mpr hδReal.le)
  let span := tiltDistance h₁ h₂
  let coefficient := (δ : ℝ)⁻¹ * (4 * span)
  have hbound (n : ℕ) : p₀ ≤ ENNReal.ofReal (coefficient * (n + 1 : ℝ)⁻¹) := by
    let ε : ℝ := (n + 1 : ℝ)⁻¹
    have hε : 0 < ε := by dsimp [ε]; positivity
    -- `eq:chain-eta` supplies the fine strict mesh.
    obtain ⟨N, hN, η, hηzero, hηlast, hsteps⟩ :=
      exists_fine_direction_tilt_chain μ hμ hneg hpos g hShape D hDdense
        ζ₁ ζ₂ hζ₁ hζ₂ horder ε hε
    have hmesh (j : ℕ) (hj : j < N) :
        TiltStrictlyBefore (directionTilt g (η j))
            (directionTilt g (η (j + 1))) ∧
          tiltDistance (directionTilt g (η j))
              (directionTilt g (η (j + 1))) ≤ ε := (hsteps j hj).2.2
    have htwoStep := two_step_tilt_spans_sq_le_four hmono η N hN ε hε.le hmesh
    -- Each marked witness belongs to an overlapping two-step window.
    have hcover : markedEvent P D ζ₁ ζ₂ δ (0, 0) ⊆
        ⋃ j ∈ Finset.range (N - 1),
          markedEvent P D (η j) (η (j + 2)) δ (0, 0) := by
      intro ω hω
      rcases hω with ⟨hSign, π, hπ, hnontrivial, ξ, hface, hleft, hright, hJ⟩
      have hleft' : TiltStrictlyBefore (directionTilt g (η 0)) (directionTilt g ξ) := by
        simpa only [hηzero] using hleft
      have hright' : TiltStrictlyBefore (directionTilt g ξ)
          (directionTilt g (η N)) := by
        simpa only [hηlast] using hright
      obtain ⟨j, hjN, hwindowLeft, hwindowRight⟩ :=
        exists_two_step_tilt_window hmono η N hN
          (fun k hk => (hmesh k hk).1) ξ hleft' hright'
      have hjRange : j ∈ Finset.range (N - 1) := by
        simp only [Finset.mem_range]
        omega
      have hwindow : ω ∈ markedEvent P D (η j) (η (j + 2)) δ (0, 0) := by
        exact ⟨hSign, π, hπ, hnontrivial, ξ, hface,
          hwindowLeft, hwindowRight, hJ⟩
      exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hjRange, hwindow⟩⟩
    have hcoverMeasure : p₀ ≤
        ∑ j ∈ Finset.range (N - 1),
          weightLaw μ (markedEvent P D (η j) (η (j + 2)) δ (0, 0)) := by
      calc
        p₀ ≤ weightLaw μ
            (⋃ j ∈ Finset.range (N - 1),
              markedEvent P D (η j) (η (j + 2)) δ (0, 0)) :=
          measure_mono hcover
        _ ≤ ∑ j ∈ Finset.range (N - 1),
            weightLaw μ (markedEvent P D (η j) (η (j + 2)) δ (0, 0)) :=
          measure_biUnion_finset_le _ _
    have hwindowBound (j : ℕ) (hj : j ∈ Finset.range (N - 1)) :
        weightLaw μ (markedEvent P D (η j) (η (j + 2)) δ (0, 0)) ≤
          ENNReal.ofReal
            ((δ : ℝ)⁻¹ * tiltDistance (directionTilt g (η j))
              (directionTilt g (η (j + 2))) ^ 2) := by
      have hjlt : j < N - 1 := Finset.mem_range.mp hj
      have hjN' : j < N := by omega
      have hjNextN : j + 1 < N := by omega
      have hjPairOrder : TiltStrictlyBefore (directionTilt g (η j))
          (directionTilt g (η (j + 2))) := by
        have harc : tiltArclength (directionTilt g (η j)) <
            tiltArclength (directionTilt g (η (j + 2))) :=
          lt_trans
            (tiltArclength_lt_of_strictlyBefore (hmesh j hjN').1)
            (tiltArclength_lt_of_strictlyBefore (hmesh (j + 1) hjNextN).1)
        refine ⟨le_trans (hmesh j hjN').1.1 (hmesh (j + 1) hjNextN).1.1,
          le_trans (hmesh (j + 1) hjNextN).1.2.1 (hmesh j hjN').1.2.1, ?_⟩
        intro heq
        exact (ne_of_lt harc) (congrArg tiltArclength heq)
      have hfirstD : η j ∈ D := (hsteps j hjN').1
      have hlastD : η (j + 2) ∈ D := (hsteps (j + 1) hjNextN).2.1
      exact marked_event_probability_le μ hμ hneg hpos g hShape Q D hDcount hDdense
        (η j) (η (j + 2)) hfirstD hlastD hjPairOrder δ hδ
    have hsumBound :
        (∑ j ∈ Finset.range (N - 1),
          weightLaw μ (markedEvent P D (η j) (η (j + 2)) δ (0, 0))) ≤
          ENNReal.ofReal
            (∑ j ∈ Finset.range (N - 1),
              (δ : ℝ)⁻¹ * tiltDistance (directionTilt g (η j))
                (directionTilt g (η (j + 2))) ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ =>
        mul_nonneg hinvNonneg (sq_nonneg _))]
      exact Finset.sum_le_sum fun j hj => hwindowBound j hj
    have hrealSum :
        (∑ j ∈ Finset.range (N - 1),
          (δ : ℝ)⁻¹ * tiltDistance (directionTilt g (η j))
            (directionTilt g (η (j + 2))) ^ 2) ≤
          (δ : ℝ)⁻¹ * (4 * ε * tiltDistance (directionTilt g (η 0))
            (directionTilt g (η N))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left htwoStep hinvNonneg
    have hendpoint : tiltDistance (directionTilt g (η 0))
        (directionTilt g (η N)) = span := by
      simp only [hηzero, hηlast, span, h₁, h₂]
    have hcoefficient : (δ : ℝ)⁻¹ * (4 * ε *
        tiltDistance (directionTilt g (η 0)) (directionTilt g (η N))) =
        coefficient * ε := by
      rw [hendpoint]
      dsimp [coefficient]
      ring
    calc
      p₀ ≤ ∑ j ∈ Finset.range (N - 1),
          weightLaw μ (markedEvent P D (η j) (η (j + 2)) δ (0, 0)) := hcoverMeasure
      _ ≤ ENNReal.ofReal
          (∑ j ∈ Finset.range (N - 1),
            (δ : ℝ)⁻¹ * tiltDistance (directionTilt g (η j))
              (directionTilt g (η (j + 2))) ^ 2) := hsumBound
      _ ≤ ENNReal.ofReal
          ((δ : ℝ)⁻¹ * (4 * ε * tiltDistance (directionTilt g (η 0))
            (directionTilt g (η N)))) := ENNReal.ofReal_le_ofReal hrealSum
      _ = ENNReal.ofReal (coefficient * (n + 1 : ℝ)⁻¹) := by
        rw [hcoefficient]
  -- The mesh bounds tend to zero, so the probability at the origin is zero.
  have hboundLimit : Tendsto
      (fun n : ℕ => ENNReal.ofReal (coefficient * (n + 1 : ℝ)⁻¹))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
      by
        simpa only [one_div, Nat.cast_add, Nat.cast_one] using
          tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hreal : Tendsto (fun n : ℕ => coefficient * (n + 1 : ℝ)⁻¹)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds.mul hinv)
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
  have hp₀ : p₀ = 0 := by
    apply le_antisymm
    · exact ge_of_tendsto' hboundLimit hbound
    · exact bot_le
  exact hp₀

end LPP.NoThreeGeodesics
