/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.HubbleInterfaceReadout.Evolution
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Interval observations of a relaxing offset

An observation at tick `n` and distance `d` has sensitivity `(1-g)^n/d` to the
initial offset. With known gain, all intervals impose lower and upper affine
bounds on one common rate. Comparing each lower bound with each upper bound
eliminates that rate. The remaining bounds give the entire feasible interval
of signed initial offsets, including repeated or vanishing sensitivities.
-/

namespace LeanPool.HubbleInterfaceReadout

public section

/-- A bounded apparent-rate observation made at a specified step and distance. -/
structure ReadoutInterval where
  /-- Number of relaxation steps preceding the observation. -/
  step : Nat
  /-- Distance used to compute the apparent rate. -/
  distance : Rat
  /-- Lower apparent-rate bound. -/
  lower : Rat
  /-- Upper apparent-rate bound. -/
  upper : Rat

/-- The readout bounds hold for the declared gain, common rate, and initial offset. -/
@[expose] def ReadoutInterval.Fits (observation : ReadoutInterval) (gain rate offset : Rat) :
    Prop :=
  observation.lower ≤ apparentAt rate observation.distance gain offset observation.step ∧
    apparentAt rate observation.distance gain offset observation.step ≤ observation.upper

/-- Whether an initial offset fits every observation at a common rate in its supplied interval. -/
@[expose] def FitsAllReadouts {ι : Type*} (observations : ι → ReadoutInterval)
    (gain rateLower rateUpper offset : Rat) : Prop :=
  ∃ rate : Rat, rateLower ≤ rate ∧ rate ≤ rateUpper ∧
    ∀ i, (observations i).Fits gain rate offset

/-- Affine interval data represented as sensitivity, lower bound, and upper bound.
The additional row at `none` is the interval for the common rate. -/
@[expose] def intervalRow {ι : Type*} (observations : ι → ReadoutInterval)
    (gain rateLower rateUpper : Rat) : Option ι → Rat × Rat × Rat
  | none => (0, rateLower, rateUpper)
  | some i => (powR (factor gain) (observations i).step / (observations i).distance,
      (observations i).lower, (observations i).upper)

/-- Offset inequalities `coefficient * offset ≤ bound` obtained by comparing all pairs
of adjusted lower and upper rate bounds. -/
@[expose] def offsetConstraints {ι : Type*} [Fintype ι] (observations : ι → ReadoutInterval)
    (gain rateLower rateUpper : Rat) : Finset (Rat × Rat) :=
  (((Finset.univ : Finset (Option ι)).product Finset.univ).image fun ij =>
    let lower := intervalRow observations gain rateLower rateUpper ij.1
    let upper := intervalRow observations gain rateLower rateUpper ij.2
    (upper.1 - lower.1, upper.2.2 - lower.2.1))

private theorem affineBands_common_rate_iff {ι : Type*} [Finite ι] [Nonempty ι]
    (rows : ι → Rat × Rat × Rat) (offset : Rat) :
    (∃ rate : Rat, ∀ i, (rows i).2.1 ≤ rate + (rows i).1 * offset ∧
      rate + (rows i).1 * offset ≤ (rows i).2.2) ↔
    ∀ i j, ((rows j).1 - (rows i).1) * offset ≤ (rows j).2.2 - (rows i).2.1 := by
  constructor
  · rintro ⟨rate, fits⟩ i j
    nlinarith only [(fits j).2, (fits i).1]
  · intro h
    let := Fintype.ofFinite ι
    let lower : ι → Rat := fun i => (rows i).2.1 - (rows i).1 * offset
    let rate := (Finset.univ : Finset ι).sup' Finset.univ_nonempty lower
    refine ⟨rate, fun i => ⟨?_, ?_⟩⟩
    · exact sub_le_iff_le_add.mp (Finset.le_sup' lower (Finset.mem_univ i))
    · apply le_sub_iff_add_le.mp
      apply Finset.sup'_le
      intro j _
      change (rows j).2.1 - (rows j).1 * offset ≤ (rows i).2.2 - (rows i).1 * offset
      nlinarith only [h j i]

private theorem fitsAllReadouts_iff_constraints {ι : Type*} [Fintype ι]
    (observations : ι → ReadoutInterval) (gain rateLower rateUpper offset : Rat)
    (hd : ∀ i, (observations i).distance ≠ 0) :
    FitsAllReadouts observations gain rateLower rateUpper offset ↔
    ∀ edge ∈ offsetConstraints observations gain rateLower rateUpper,
      edge.1 * offset ≤ edge.2 := by
  let rows := intervalRow observations gain rateLower rateUpper
  have reading (rate : Rat) (i : ι) :
      apparentAt rate (observations i).distance gain offset (observations i).step =
        rate + (rows (some i)).1 * offset := by
    simp only [apparentAt_eq (hd i), rows, intervalRow, mul_div_right_comm]
  have hrates :
      FitsAllReadouts observations gain rateLower rateUpper offset ↔
      ∃ rate : Rat, ∀ i, (rows i).2.1 ≤ rate + (rows i).1 * offset ∧
        rate + (rows i).1 * offset ≤ (rows i).2.2 := by
    constructor
    · rintro ⟨rate, hlo, hhi, hf⟩
      refine ⟨rate, fun i => ?_⟩
      cases i with
      | none => simpa only [rows, intervalRow, zero_mul, add_zero] using And.intro hlo hhi
      | some i => simpa only [ReadoutInterval.Fits, reading, rows, intervalRow] using hf i
    · rintro ⟨rate, hf⟩
      have hrange : rateLower ≤ rate ∧ rate ≤ rateUpper := by
        simpa only [rows, intervalRow, zero_mul, add_zero] using hf none
      exact ⟨rate, hrange.1, hrange.2, fun i => by
        simpa only [ReadoutInterval.Fits, reading, rows, intervalRow] using hf (some i)⟩
  rw [hrates, affineBands_common_rate_iff]
  constructor
  · intro h edge hedge
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hedge
    exact h i j
  · intro h i j
    exact h (((rows j).1 - (rows i).1), (rows j).2.2 - (rows i).2.1)
      (Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩)

/-- Values of the quotients from the selected coefficients, together with the supplied bound. -/
@[expose] def offsetBoundValues (edges : Finset (Rat × Rat)) (bound : Rat) (keep : Rat → Prop)
    [DecidablePred keep] : Finset Rat :=
  insert bound ((edges.filter fun edge => keep edge.1).image fun edge => edge.2 / edge.1)

/-- Tighten the supplied offset lower bound using every negative coefficient. -/
@[expose] def offsetLowerBound (edges : Finset (Rat × Rat)) (lower : Rat) : Rat :=
  (offsetBoundValues edges lower (· < 0)).sup' (by simp [offsetBoundValues]) id

/-- Tighten the supplied offset upper bound using every positive coefficient. -/
@[expose] def offsetUpperBound (edges : Finset (Rat × Rat)) (upper : Rat) : Rat :=
  (offsetBoundValues edges upper (0 < ·)).inf' (by simp [offsetBoundValues]) id

/-- Equal sensitivities must give compatible lower and upper rate bounds independently
of the offset. -/
@[expose] def FlatConstraintsConsistent (edges : Finset (Rat × Rat)) : Prop :=
  ∀ edge ∈ edges, edge.1 = 0 → 0 ≤ edge.2

private theorem offsetLowerBound_le_iff (edges : Finset (Rat × Rat)) (lower offset : Rat) :
    offsetLowerBound edges lower ≤ offset ↔
      lower ≤ offset ∧ ∀ edge ∈ edges, edge.1 < 0 → edge.1 * offset ≤ edge.2 := by
  simp only [offsetLowerBound, Finset.sup'_le_iff, offsetBoundValues, Finset.mem_insert,
    Finset.mem_image, Finset.mem_filter, id_eq]
  constructor
  · intro h
    exact ⟨h lower (Or.inl rfl), fun edge he hn => by
      rw [mul_comm, ← div_le_iff_of_neg hn]
      exact h _ (Or.inr ⟨edge, ⟨he, hn⟩, rfl⟩)⟩
  · rintro ⟨hlo, h⟩ b (rfl | ⟨edge, ⟨he, hn⟩, rfl⟩)
    · exact hlo
    · rw [div_le_iff_of_neg hn, mul_comm]
      exact h edge he hn

private theorem le_offsetUpperBound_iff (edges : Finset (Rat × Rat)) (upper offset : Rat) :
    offset ≤ offsetUpperBound edges upper ↔
      offset ≤ upper ∧ ∀ edge ∈ edges, 0 < edge.1 → edge.1 * offset ≤ edge.2 := by
  simp only [offsetUpperBound, Finset.le_inf'_iff, offsetBoundValues, Finset.mem_insert,
    Finset.mem_image, Finset.mem_filter, id_eq]
  constructor
  · intro h
    exact ⟨h upper (Or.inl rfl), fun edge he hp => by
      rw [mul_comm, ← le_div_iff₀ hp]
      exact h _ (Or.inr ⟨edge, ⟨he, hp⟩, rfl⟩)⟩
  · rintro ⟨hhi, h⟩ b (rfl | ⟨edge, ⟨he, hp⟩, rfl⟩)
    · exact hhi
    · rw [le_div_iff₀ hp, mul_comm]
      exact h edge he hp

/-- Every feasible signed offset, with the common rate restricted to its given interval,
is exactly between the tightened endpoints when the equal-sensitivity comparisons hold. -/
theorem readout_offset_interval_iff {ι : Type*} [Fintype ι] (observations : ι → ReadoutInterval)
    (gain rateLower rateUpper offsetLower offsetUpper offset : Rat)
    (hd : ∀ i, (observations i).distance ≠ 0) :
    (offsetLower ≤ offset ∧ offset ≤ offsetUpper ∧
      FitsAllReadouts observations gain rateLower rateUpper offset) ↔
    FlatConstraintsConsistent (offsetConstraints observations gain rateLower rateUpper) ∧
      offsetLowerBound (offsetConstraints observations gain rateLower rateUpper) offsetLower ≤
        offset ∧
      offset ≤ offsetUpperBound (offsetConstraints observations gain rateLower rateUpper)
        offsetUpper := by
  rw [fitsAllReadouts_iff_constraints observations gain rateLower rateUpper offset hd,
    offsetLowerBound_le_iff, le_offsetUpperBound_iff, FlatConstraintsConsistent]
  constructor
  · rintro ⟨hlo, hhi, hf⟩
    refine ⟨?_, ⟨hlo, fun e he _ => hf e he⟩, hhi, fun e he _ => hf e he⟩
    intro edge he hz
    simpa only [hz, zero_mul] using hf edge he
  · rintro ⟨hz, ⟨hlo, hneg⟩, hhi, hpos⟩
    refine ⟨hlo, hhi, fun edge he => ?_⟩
    rcases lt_trichotomy edge.1 0 with hn | hzero | hp
    · exact hneg _ he hn
    · simpa only [hzero, zero_mul] using hz edge he hzero
    · exact hpos _ he hp

/-- Bounded signed parameters fit the observations exactly when the tightened offset
interval is nonempty and all equal-sensitivity comparisons hold. -/
theorem readout_joint_feasibility_iff {ι : Type*} [Fintype ι] (observations : ι → ReadoutInterval)
    (gain rateLower rateUpper offsetLower offsetUpper : Rat)
    (hd : ∀ i, (observations i).distance ≠ 0) :
    (∃ offset : Rat, offsetLower ≤ offset ∧ offset ≤ offsetUpper ∧
      FitsAllReadouts observations gain rateLower rateUpper offset) ↔
    FlatConstraintsConsistent (offsetConstraints observations gain rateLower rateUpper) ∧
      offsetLowerBound (offsetConstraints observations gain rateLower rateUpper) offsetLower ≤
        offsetUpperBound (offsetConstraints observations gain rateLower rateUpper) offsetUpper := by
  let edges := offsetConstraints observations gain rateLower rateUpper
  constructor
  · rintro ⟨u, hu⟩
    have h := (readout_offset_interval_iff observations gain rateLower rateUpper
      offsetLower offsetUpper u hd).mp hu
    exact ⟨h.1, h.2.1.trans h.2.2⟩
  · rintro ⟨hflat, horder⟩
    exact ⟨offsetLowerBound edges offsetLower,
      (readout_offset_interval_iff observations gain rateLower rateUpper offsetLower offsetUpper
        (offsetLowerBound edges offsetLower) hd).mpr ⟨hflat, le_rfl, horder⟩⟩

/-- The initial offset is uniquely identified exactly when the compatible tightened
interval consists of one point. The common rate may still range over an interval. -/
theorem readout_offset_identifiable_iff {ι : Type*} [Fintype ι] (observations : ι → ReadoutInterval)
    (gain rateLower rateUpper offsetLower offsetUpper : Rat)
    (hd : ∀ i, (observations i).distance ≠ 0) :
    (∃! offset : Rat, offsetLower ≤ offset ∧ offset ≤ offsetUpper ∧
      FitsAllReadouts observations gain rateLower rateUpper offset) ↔
    FlatConstraintsConsistent (offsetConstraints observations gain rateLower rateUpper) ∧
      offsetLowerBound (offsetConstraints observations gain rateLower rateUpper) offsetLower =
        offsetUpperBound (offsetConstraints observations gain rateLower rateUpper) offsetUpper := by
  let edges := offsetConstraints observations gain rateLower rateUpper
  let lower := offsetLowerBound edges offsetLower
  let upper := offsetUpperBound edges offsetUpper
  have criteria := fun u =>
    readout_offset_interval_iff observations gain rateLower rateUpper offsetLower offsetUpper u hd
  constructor
  · rintro ⟨u, hu, unique⟩
    have ⟨hflat, hlu, huu⟩ := (criteria u).mp hu
    have hlo := unique lower ((criteria lower).mpr ⟨hflat, le_rfl, hlu.trans huu⟩)
    have hhi := unique upper ((criteria upper).mpr ⟨hflat, hlu.trans huu, le_rfl⟩)
    exact ⟨hflat, hlo.trans hhi.symm⟩
  · rintro ⟨hflat, h⟩
    refine ⟨lower, (criteria lower).mpr ⟨hflat, le_rfl, h.le⟩, fun u hu => ?_⟩
    have ⟨_, hlu, huu⟩ := (criteria u).mp hu
    exact (huu.trans h.ge).antisymm hlu

end

end LeanPool.HubbleInterfaceReadout
