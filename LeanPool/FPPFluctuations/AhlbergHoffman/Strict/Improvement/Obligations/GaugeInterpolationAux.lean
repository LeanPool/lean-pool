/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Defect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Cuts
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.IntegerPrimitive

/-!
# Interpolation identities inside one marked period: helper lemmas

Additivity of the raw occurrence cost and of the forward excess over consecutive occurrence
intervals,
the first cut of a level lying before every occurrence of a larger nominal level, and the two
identities
`found:eq-short` and `found:eq-interpolation-error` for a copy in the form used by
`gauge_interpolation`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.GaugeInterpolationAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- The raw cost of an occurrence interval is the increment of the interpolated integer primitive of
the
occurrence weights. -/
theorem fractionalOccurrenceCost_eq_sub (ω : Config) (p : ParametrizedWalk) {a b : ℝ} (hab : a ≤ b)
:
    fractionalOccurrenceCost ω p a b =
      Roads.interpolateSequence
          (Roads.integerPrimitive fun k =>
            (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ)) b -
        Roads.interpolateSequence
          (Roads.integerPrimitive fun k =>
            (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ)) a := by
  have he (k : ℤ) :
      Roads.integerPrimitive
          (fun k => (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ)) (k + 1) -
        Roads.integerPrimitive
          (fun k => (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ)) k =
        (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ) := by
    rw [Roads.integerPrimitive_add_one]
    ring
  unfold fractionalOccurrenceCost
  simpa only [he] using Roads.sum_occurrenceOverlap_sub
    (Roads.integerPrimitive fun k => (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ)) hab

/-- Additivity of the raw occurrence cost over consecutive intervals. -/
theorem fractionalOccurrenceCost_add (ω : Config) (p : ParametrizedWalk) {a b c : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) :
    fractionalOccurrenceCost ω p a b + fractionalOccurrenceCost ω p b c =
      fractionalOccurrenceCost ω p a c := by
  rw [fractionalOccurrenceCost_eq_sub ω p hab, fractionalOccurrenceCost_eq_sub ω p hbc,
    fractionalOccurrenceCost_eq_sub ω p (hab.trans hbc)]
  ring

/-- Additivity of the forward excess over consecutive occurrence intervals. -/
theorem forwardExcess_add (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    forwardExcess h n ω p a b + forwardExcess h n ω p b c = forwardExcess h n ω p a c := by
  have := fractionalOccurrenceCost_add ω p hab hbc
  unfold forwardExcess
  simp only [map_sub]
  linarith only [this]

/-- The first cut of the level `i` lies at or before every occurrence whose nominal level is at
least `i`;
in particular before every occurrence in the marked period `i`. -/
theorem copyCut_le_of_floor_eq (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) {i : ℤ}
    {u : ℝ} (hu : ⌊(copyWalk π c x).val.2 u⌋ = i) : copyCut π c x i ≤ u := by
  unfold copyCut
  rw [Roads.cutParameter_le_iff]
  have := Int.floor_le ((copyWalk π c x).val.2 u)
  rwa [hu] at this

/-- The interpolated gauge in the marked period `i`. -/
theorem gaugeAt_eq (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) {i : ℤ} {u : ℝ}
    (hu : ⌊(copyWalk π c x).val.2 u⌋ = i) :
    gaugeAt π c x u = markedGauge π c x i +
      forwardExcess f.h n x.1 (copyWalk π c x) (copyCut π c x i) u -
        ((copyWalk π c x).val.2 u - i) * periodSlope π c x i := by
  unfold gaugeAt
  simp only [hu]

/-- `found:eq-short` for two occurrences in the marked period `i`, in increasing order. -/
theorem correctedCost_of_le (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) {i : ℤ}
    {u u' : ℝ} (huu : u ≤ u') (hu : ⌊(copyWalk π c x).val.2 u⌋ = i)
    (hu' : ⌊(copyWalk π c x).val.2 u'⌋ = i) :
    correctedCost π c x u u' =
      ((copyWalk π c x).val.2 u' - (copyWalk π c x).val.2 u) * periodSlope π c x i := by
  have hs := copyCut_le_of_floor_eq π c x hu
  have hadd := forwardExcess_add f.h n x.1 (copyWalk π c x) hs huu
  unfold correctedCost signedExcess
  simp only [huu, ↓reduceIte]
  rw [gaugeAt_eq π c x hu, gaugeAt_eq π c x hu']
  linarith only [hadd]

/-- Reversing the two occurrences changes the sign of the corrected cost. -/
theorem correctedCost_swap_of_lt (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) {u u' : ℝ}
    (h : u' < u) : correctedCost π c x u u' = -correctedCost π c x u' u := by
  unfold correctedCost signedExcess
  simp only [not_le.mpr h, h.le, ↓reduceIte]
  ring

/-- `found:eq-short` for two occurrences in the marked period `i`, in either order. -/
theorem correctedCost_eq (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) {i : ℤ}
    {u u' : ℝ} (hu : ⌊(copyWalk π c x).val.2 u⌋ = i) (hu' : ⌊(copyWalk π c x).val.2 u'⌋ = i) :
    correctedCost π c x u u' =
      ((copyWalk π c x).val.2 u' - (copyWalk π c x).val.2 u) * periodSlope π c x i := by
  rcases le_or_gt u u' with h | h
  · exact correctedCost_of_le π c x h hu hu'
  · rw [correctedCost_swap_of_lt π c x h, correctedCost_of_le π c x h.le hu' hu]
    ring

/-- `found:eq-interpolation-error` for an occurrence in the marked period `i`. -/
theorem gauge_error_eq (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) {i : ℤ} {u : ℝ}
    (hu : ⌊(copyWalk π c x).val.2 u⌋ = i) :
    gaugeAt π c x u - (occurrencePotential f.h n x.1 (copyWalk π c x) u).toReal -
          (markedGauge π c x i -
            (occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x i)).toReal) =
        occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i) u -
          ((copyWalk π c x).val.2 u - i) * periodSlope π c x i := by
  unfold occurrenceDefect
  rw [gaugeAt_eq π c x hu]
  ring

end AhlbergHoffman.Strict.Improvement.GaugeInterpolationAux
