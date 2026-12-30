/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CocycleSpans
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ErgodicEvents
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.MarkedEventMeasurability
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.MarkedEventStationarity
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.MarkedSites
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessMeasurability
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.MarkedBoxCount

/-!
# An expectation bound for marked events

Stationarity identifies the mean normalized marked count with the probability of the event at
the origin. Bounded convergence applied to capped cocycle spans proves the probability estimate
in Proposition 6.3 of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped BigOperators Topology

namespace LPP.NoThreeGeodesics

noncomputable section

/-- Use classical decidability for membership in the marked events. -/
local instance classicalDecidable (p : Prop) : Decidable p := Classical.propDecidable p

private noncomputable def markedBoxIndicator
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (D : Set Direction)
    (ζ₁ ζ₂ : Direction) (δ : ℚ) (p : ℕ × ℕ) : WeightEnvironment → ℝ := by
  classical
  exact (markedEvent P D ζ₁ ζ₂ δ (markedBoxPoint p)).indicator (1 : WeightEnvironment → ℝ)

private noncomputable def cappedCocycleSpan
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (ζ₁ ζ₂ : Direction)
    (δ : ℚ) (m : ℕ) (ω : WeightEnvironment) : ℝ :=
  min 1 ((δ : ℝ)⁻¹ *
    (cocycleSpan (B⁺[P, ζ₁] ω) (B⁺[P, ζ₂] ω) m / (m : ℝ)) ^ 2)

private theorem measurable_cocycleSpan_eval
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g)
    (ζ₁ ζ₂ : Direction) (m : ℕ) :
    Measurable (fun ω : WeightEnvironment =>
      cocycleSpan (B⁺[P, ζ₁] ω) (B⁺[P, ζ₂] ω) m) := by
  have hEast (ζ : Direction) : Measurable (fun ω : WeightEnvironment =>
      P.plus ζ ω (0, 0) ((m : ℤ), 0)) := by
    simpa only [branchField, busemannPlus, ite_true] using
      measurable_branchField_fixed P ζ true (0, 0) ((m : ℤ), 0)
  have hNorth (ζ : Direction) : Measurable (fun ω : WeightEnvironment =>
      P.plus ζ ω (0, 0) (0, (m : ℤ))) := by
    simpa only [branchField, busemannPlus, ite_true] using
      measurable_branchField_fixed P ζ true (0, 0) (0, (m : ℤ))
  exact ((hEast ζ₁).sub (hEast ζ₂)).add ((hNorth ζ₂).sub (hNorth ζ₁))

private theorem measurable_cappedCocycleSpan
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g)
    (ζ₁ ζ₂ : Direction) (δ : ℚ) (m : ℕ) :
    Measurable (cappedCocycleSpan P ζ₁ ζ₂ δ m) := by
  have hspan := measurable_cocycleSpan_eval P ζ₁ ζ₂ m
  have hnormalized : Measurable (fun ω : WeightEnvironment =>
      cocycleSpan (B⁺[P, ζ₁] ω) (B⁺[P, ζ₂] ω) m / (m : ℝ)) :=
    hspan.div_const _
  have hcap : Continuous (fun x : ℝ => min 1 ((δ : ℝ)⁻¹ * x ^ 2)) := by
    fun_prop
  exact hcap.measurable.comp hnormalized

private theorem integrable_cappedCocycleSpan
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g)
    (ζ₁ ζ₂ : Direction) (δ : ℚ) (hδ : 0 < δ) (m : ℕ) :
    Integrable (cappedCocycleSpan P ζ₁ ζ₂ δ m) (weightLaw μ) := by
  have hmeas := measurable_cappedCocycleSpan P ζ₁ ζ₂ δ m
  have hnonneg (ω : WeightEnvironment) :
      0 ≤ cappedCocycleSpan P ζ₁ ζ₂ δ m ω := by
    simp only [cappedCocycleSpan]
    positivity
  have hbound (ω : WeightEnvironment) :
      ‖cappedCocycleSpan P ζ₁ ζ₂ δ m ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg ω)]
    exact min_le_left _ _
  exact (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall hbound)

private theorem markedSites_card_eq_sum_indicator
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (D : Set Direction)
    (ζ₁ ζ₂ : Direction) (δ : ℚ) (ω : WeightEnvironment) (m : ℕ) :
    ((markedSites P D ζ₁ ζ₂ δ ω m).card : ℝ) =
      ∑ p ∈ positiveBoxIndices m, markedBoxIndicator P D ζ₁ ζ₂ δ p ω := by
  -- The index-to-site bijection expresses the marked count as a sum of site indicators.
  rw [markedSites_card_eq_filtered_index_card, Finset.natCast_card_filter]
  simp only [markedBoxIndicator, Set.indicator_apply, Pi.one_apply]

private theorem expected_normalized_marked_count
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    {hμ : NotAPointMass μ} {hmoment : HasAbsoluteMomentAbove μ 2}
    (Q : GeodesicBusemannProcess μ g hμ hmoment) (hShape : IsShapeFunction μ g.val)
    (D : Set Direction) (hDcount : D.Countable)
    (ζ₁ ζ₂ : Direction) (δ : ℚ) (m : ℕ) (hm : 0 < m) :
    ∫ ω, normalizedMarkedCount Q.toDirectionIndexedBusemannProcess D ζ₁ ζ₂ δ m ω
        ∂weightLaw μ =
      (weightLaw μ
        (markedEvent Q.toDirectionIndexedBusemannProcess D ζ₁ ζ₂ δ (0, 0))).toReal := by
  classical
  simp only [normalizedMarkedCount, markedSites_card_eq_sum_indicator]
  let P := Q.toDirectionIndexedBusemannProcess
  let E₀ := markedEvent P D ζ₁ ζ₂ δ (0, 0)
  have hmeas (p : ℕ × ℕ) :
      MeasurableSet (markedEvent P D ζ₁ ζ₂ δ (markedBoxPoint p)) :=
    (Proof.measurable_marked_events Q hShape D hDcount ζ₁ ζ₂ δ
      (markedBoxPoint p)).2.2
  have htermInt (p : ℕ × ℕ) :
      Integrable (markedBoxIndicator P D ζ₁ ζ₂ δ p) (weightLaw μ) := by
    exact (integrable_const (1 : ℝ)).indicator (hmeas p)
  -- Stationarity gives each box term the origin-event probability as its mean.
  have hterm (p : ℕ × ℕ) :
      ∫ ω, markedBoxIndicator P D ζ₁ ζ₂ δ p ω ∂weightLaw μ =
        (weightLaw μ E₀).toReal := by
    calc
      _ = (weightLaw μ).real
          (markedEvent P D ζ₁ ζ₂ δ (markedBoxPoint p)) := by
            simpa only [markedBoxIndicator] using
              (integral_indicator_one (μ := weightLaw μ) (hmeas p))
      _ = (weightLaw μ
          (markedEvent P D ζ₁ ζ₂ δ (markedBoxPoint p))).toReal := rfl
      _ = (weightLaw μ E₀).toReal := congrArg ENNReal.toReal
        (Proof.marked_event_stationarity Q hShape D hDcount ζ₁ ζ₂ δ
          (markedBoxPoint p)).2
  have hboxCard : (positiveBoxIndices m).card = m * m := by
    simp [positiveBoxIndices, Finset.card_product]
  have hm0 : (m : ℝ) ^ 2 ≠ 0 := by
    positivity
  calc
    _ = (∑ p ∈ positiveBoxIndices m,
          ∫ ω, markedBoxIndicator P D ζ₁ ζ₂ δ p ω ∂weightLaw μ) /
          (m : ℝ) ^ 2 := by
        rw [integral_div]
        rw [integral_finsetSum (s := positiveBoxIndices m)
          (hf := fun p hp => htermInt p)]
    _ = (∑ p ∈ positiveBoxIndices m, (weightLaw μ E₀).toReal) /
          (m : ℝ) ^ 2 := by simp_rw [hterm]
    _ = (weightLaw μ E₀).toReal := by
      rw [Finset.sum_const, nsmul_eq_mul, hboxCard, Nat.cast_mul]
      rw [pow_two]
      field_simp [hm0]

private theorem normalized_marked_count_le_cap
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (D : Set Direction)
    (ζ₁ ζ₂ : Direction) (δ : ℚ) (hδ : 0 < δ)
    (ω : WeightEnvironment) (m : ℕ) (hm : 0 < m)
    (hraw : (δ : ℝ) *
      (((Finset.range m).product (Finset.range m)).filter
        (fun p => ω ∈ markedEvent P D ζ₁ ζ₂ δ (markedBoxPoint p))).card ≤
      cocycleSpan (B⁺[P,ζ₁] ω) (B⁺[P,ζ₂] ω) m ^ 2) :
    normalizedMarkedCount P D ζ₁ ζ₂ δ m ω ≤
      cappedCocycleSpan P ζ₁ ζ₂ δ m ω := by
  -- Normalize by box area and cap the deterministic count before integration.
  let S := positiveBoxIndices m
  let C := (S.filter fun p => ω ∈ markedEvent P D ζ₁ ζ₂ δ (markedBoxPoint p)).card
  have htotal : C ≤ m ^ 2 := by
    calc
      C ≤ (positiveBoxIndices m).card := by
        dsimp [C]
        exact Finset.card_le_card (Finset.filter_subset _ _)
      _ = m * m := by simp [positiveBoxIndices, Finset.card_product]
      _ = m ^ 2 := by ring
  have hδpos : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm2pos : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos hmpos
  have hquadratic :
      (C : ℝ) / (m : ℝ) ^ 2 ≤
        (δ : ℝ)⁻¹ *
          (cocycleSpan (B⁺[P, ζ₁] ω) (B⁺[P, ζ₂] ω) m / (m : ℝ)) ^ 2 := by
    have hraw' : (δ : ℝ) * (C : ℝ) ≤
        cocycleSpan (B⁺[P, ζ₁] ω) (B⁺[P, ζ₂] ω) m ^ 2 := by
      simpa [C, S, positiveBoxIndices] using hraw
    have hraw'' : (C : ℝ) ≤
        (δ : ℝ)⁻¹ * cocycleSpan (B⁺[P, ζ₁] ω) (B⁺[P, ζ₂] ω) m ^ 2 := by
      have hdiv : (C : ℝ) ≤
          cocycleSpan (B⁺[P, ζ₁] ω) (B⁺[P, ζ₂] ω) m ^ 2 / (δ : ℝ) :=
        (le_div_iff₀ hδpos).2 (by simpa [mul_comm] using hraw')
      simpa [div_eq_mul_inv, mul_comm] using hdiv
    have hdiv := div_le_div_of_nonneg_right hraw'' (sq_nonneg (m : ℝ))
    convert hdiv using 1; field_simp [hδpos.ne', hmpos.ne']
  have hcap : (C : ℝ) / (m : ℝ) ^ 2 ≤ 1 := by
    apply (div_le_one hm2pos).2
    exact_mod_cast htotal
  simpa only [normalizedMarkedCount, markedSites_card_eq_filtered_index_card,
    cappedCocycleSpan, C, S] using le_min hcap hquadratic

/--
Equation `eq:expect`: stationarity and the capped finite-box estimate give its probability bound
by bounded convergence.
-/
theorem marked_event_probability_le
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2) (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (Q : GeodesicBusemannProcess μ g hμ
      (has_absolute_moment_above_two_of_part_moments μ hneg hpos))
    (D : Set Direction) (hDcount : D.Countable) (hDdense : Dense D)
    (ζ₁ ζ₂ : Direction) (hζ₁ : ζ₁ ∈ D) (hζ₂ : ζ₂ ∈ D)
    (horder : TiltStrictlyBefore (directionTilt g ζ₁) (directionTilt g ζ₂))
    (δ : ℚ) (hδ : 0 < δ) :
    weightLaw μ
        (markedEvent Q.toDirectionIndexedBusemannProcess D ζ₁ ζ₂ δ (0, 0)) ≤
      ENNReal.ofReal
        ((δ : ℝ)⁻¹ * tiltDistance (directionTilt g ζ₁) (directionTilt g ζ₂) ^ 2) := by
  classical
  let P := Q.toDirectionIndexedBusemannProcess
  let ρ := weightLaw μ
  let E₀ := markedEvent P D ζ₁ ζ₂ δ (0, 0)
  let d := tiltDistance (directionTilt g ζ₁) (directionTilt g ζ₂)
  let c := min 1 ((δ : ℝ)⁻¹ * d ^ 2)
  -- Use the sign-equality and Birkhoff full-measure events separately.
  have hEvents := Proof.ergodic_events μ hμ hneg hpos g hShape P D hDcount hDdense
  have hSignAE : ∀ᵐ ω ∂ρ, ω ∈ signEqualityEvent P D := by
    exact (mem_ae_iff_prob_eq_one hEvents.1).2 hEvents.2.1
  have hBirkAE : ∀ᵐ ω ∂ρ, ω ∈ birkhoffEvent P D := by
    exact (mem_ae_iff_prob_eq_one hEvents.2.2.2.1).2 hEvents.2.2.2.2
  let : IsProbabilityMeasure ρ := by
    dsimp [ρ, weightLaw]
    infer_instance
  have hpfinite : ρ E₀ ≠ (⊤ : ENNReal) := measure_ne_top ρ E₀
  have hlimit :
      Tendsto (fun n : ℕ => ∫ ω, cappedCocycleSpan P ζ₁ ζ₂ δ (n + 1) ω ∂ρ)
        atTop (𝓝 c) := by
    have hcap_meas (n : ℕ) :
        AEStronglyMeasurable (cappedCocycleSpan P ζ₁ ζ₂ δ (n + 1)) ρ :=
      (measurable_cappedCocycleSpan P ζ₁ ζ₂ δ (n + 1)).aestronglyMeasurable
    have hcap_bound (n : ℕ) : ∀ᵐ ω ∂ρ,
        ‖cappedCocycleSpan P ζ₁ ζ₂ δ (n + 1) ω‖ ≤ 1 := by
      filter_upwards with ω
      have hnonneg : 0 ≤ cappedCocycleSpan P ζ₁ ζ₂ δ (n + 1) ω := by
        simp only [cappedCocycleSpan]
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact min_le_left _ _
    have hpoint : ∀ᵐ ω ∂ρ,
        Tendsto (fun n : ℕ => cappedCocycleSpan P ζ₁ ζ₂ δ (n + 1) ω)
          atTop (𝓝 c) := by
      filter_upwards [hSignAE, hBirkAE] with ω hsign herg
      have hspan := Proof.cocycle_span_limit P D ω hsign herg ζ₁ ζ₂ hζ₁ hζ₂ horder
      have hindex : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
        tendsto_add_atTop_nat 1
      have hnormalized := hspan.comp hindex
      have hcontinuous : Continuous (fun x : ℝ =>
          min 1 ((δ : ℝ)⁻¹ * x ^ 2)) := by fun_prop
      have hcomp := hcontinuous.continuousAt.tendsto.comp hnormalized
      have hpoint' : Tendsto
          (fun n : ℕ => min 1 ((δ : ℝ)⁻¹ *
            (cocycleSpan (B⁺[P, ζ₁] ω) (B⁺[P, ζ₂] ω) (n + 1) /
              ((n + 1 : ℕ) : ℝ)) ^ 2)) atTop
          (𝓝 (min 1 ((δ : ℝ)⁻¹ * d ^ 2))) := by
        refine Tendsto.congr (fun n => ?_) hcomp
        simp [Function.comp_apply, Nat.cast_add]
      simpa [cappedCocycleSpan, c, d, Nat.cast_add] using hpoint'
    -- Bounded convergence applies to the capped spans, dominated by one.
    have hdc := tendsto_integral_of_dominated_convergence
      (fun _ : WeightEnvironment => (1 : ℝ)) hcap_meas (integrable_const 1)
      hcap_bound hpoint
    have hconst : ∫ _ω : WeightEnvironment, c ∂ρ = c := by
      simp [ρ, weightLaw]
    simpa [ρ, hconst, c] using hdc
  have hprob_le_cap (n : ℕ) :
      (ρ E₀).toReal ≤ ∫ ω, cappedCocycleSpan P ζ₁ ζ₂ δ (n + 1) ω ∂ρ := by
    have hm : 0 < n + 1 := Nat.succ_pos n
    have hcount_int : Integrable
        (normalizedMarkedCount P D ζ₁ ζ₂ δ (n + 1)) ρ := by
      change Integrable (fun ω : WeightEnvironment =>
        ((markedSites P D ζ₁ ζ₂ δ ω (n + 1)).card : ℝ) /
          (((n + 1 : ℕ) : ℝ) ^ 2)) ρ
      simp only [markedSites_card_eq_sum_indicator]
      have hterm (p : ℕ × ℕ) : Integrable (markedBoxIndicator P D ζ₁ ζ₂ δ p) ρ := by
        exact (integrable_const (1 : ℝ)).indicator
          ((Proof.measurable_marked_events Q hShape D hDcount ζ₁ ζ₂ δ
            (markedBoxPoint p)).2.2)
      exact (integrable_finsetSum (positiveBoxIndices (n + 1)) fun p hp =>
        hterm p).div_const _
    have hcap_int := integrable_cappedCocycleSpan P ζ₁ ζ₂ δ hδ (n + 1)
    have hcount_le : ∀ᵐ ω ∂ρ,
        normalizedMarkedCount P D ζ₁ ζ₂ δ (n + 1) ω ≤
          cappedCocycleSpan P ζ₁ ζ₂ δ (n + 1) ω := by
      filter_upwards [hSignAE] with ω hsign
      have hraw := mul_card_marked_le_cocycleSpan_sq μ hμ hneg hpos g Q hShape D ζ₁ ζ₂ horder
        δ ω hsign (n + 1)
      have hraw' : (δ : ℝ) *
          (((Finset.range (n + 1)).product (Finset.range (n + 1))).filter
            (fun p => ω ∈ markedEvent Q.toDirectionIndexedBusemannProcess D ζ₁ ζ₂ δ
              (((p.1 : ℤ) + 1), ((p.2 : ℤ) + 1)))).card ≤
          cocycleSpan (B⁺[Q.toDirectionIndexedBusemannProcess, ζ₁] ω)
            (B⁺[Q.toDirectionIndexedBusemannProcess, ζ₂] ω) (n + 1) ^ 2 := by
        have hsign₁ :
            B⁻[Q.toDirectionIndexedBusemannProcess, ζ₁] ω =
              B⁺[Q.toDirectionIndexedBusemannProcess, ζ₁] ω := by
          simpa only [P] using hsign.2 ζ₁ hζ₁
        rw [← hsign₁]
        exact hraw
      exact normalized_marked_count_le_cap P D ζ₁ ζ₂ δ hδ ω (n + 1) hm hraw'
    have hmono := integral_mono_ae hcount_int hcap_int hcount_le
    rw [expected_normalized_marked_count Q hShape D hDcount ζ₁ ζ₂ δ (n + 1) hm] at hmono
    exact hmono
  have hprob_le_c : (ρ E₀).toReal ≤ c := by
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlimit
      (Eventually.of_forall hprob_le_cap)
  -- Convert the real estimate back to probability, then remove the cap.
  have hprob_le_ofReal : ρ E₀ ≤ ENNReal.ofReal c := by
    have hEq : ENNReal.ofReal ((ρ E₀).toReal) = ρ E₀ :=
      ENNReal.ofReal_toReal hpfinite
    rw [← hEq]
    exact ENNReal.ofReal_le_ofReal hprob_le_c
  have hcap_le : c ≤ (δ : ℝ)⁻¹ * d ^ 2 := min_le_right _ _
  calc
    ρ E₀ ≤ ENNReal.ofReal c := hprob_le_ofReal
    _ ≤ ENNReal.ofReal ((δ : ℝ)⁻¹ * d ^ 2) :=
      ENNReal.ofReal_le_ofReal hcap_le

end

end LPP.NoThreeGeodesics
