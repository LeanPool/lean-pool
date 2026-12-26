/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links

/-!
# Deterministic helpers for `pieceCost_telescope`

The link cost `L_{j,k}(γ)` of a crossing splits as a start term at the first wall, the excess of the
crossing, and an end
term at the second wall (`linkCost_eq`). The end term and the start term of one wall at one
occurrence cancel
(`endTerm_add_startTerm`), by the antisymmetry of the signed excess (`signedExcess_add_swap`).
Summing, the center arms of
the intermediate walls cancel (`sum_telescope`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.PieceCostTelescopeAux

open AhlbergHoffman.Strict.Improvement

/-- The forward excess of an empty interval vanishes. -/
theorem forwardExcess_self (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk) (a : ℝ)
  :
    forwardExcess h n ω p a a = 0 := by
  have h0 : fractionalOccurrenceCost ω p a a = 0 := by
    unfold fractionalOccurrenceCost
    refine Finset.sum_eq_zero fun k _ => ?_
    have : Roads.occurrenceOverlap a a k = 0 := by
      unfold Roads.occurrenceOverlap
      rw [max_eq_left]
      have h1 : min a ((k : ℝ) + 1) ≤ a := min_le_left _ _
      have h2 : a ≤ max a (k : ℝ) := le_max_left _ _
      linarith only [h1, h2]
    rw [this, zero_mul]
  simp [forwardExcess, h0]

/-- The signed excess is antisymmetric. -/
theorem signedExcess_add_swap (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk) (a b
  : ℝ) :
    signedExcess h n ω p a b + signedExcess h n ω p b a = 0 := by
  unfold signedExcess
  by_cases hab : a ≤ b
  · by_cases hba : b ≤ a
    · have : a = b := le_antisymm hab hba
      subst this
      simp [forwardExcess_self]
    · simp [hab, hba]
  · have hba : b ≤ a := (not_le.1 hab).le
    simp [hab, hba]

/-- The coercion of a finite real sum to `EReal` is the sum of the coercions. -/
theorem coe_finset_sum {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    ((∑ i ∈ s, u i : ℝ) : EReal) = ∑ i ∈ s, (u i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, ih]

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The start term of the link at wall `W_j`: the signed excess from the row center to the
occurrence `a`, plus the
gauge at the row center. -/
noncomputable def startTerm (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (x : World π.U (Bool × ℤ)) (a :
ℤ) : ℝ :=
  signedExcess f.h n x.1 (copyWalk π (gridRoad g n φ (true, j)) x) (wallCenter π φ j k x) (a : ℝ) +
    gaugeAt π (gridRoad g n φ (true, j)) x (wallCenter π φ j k x)

/-- The end term of the link at wall `W_j`: the signed excess from the occurrence `a'` to the row
center, minus the
gauge at the row center. -/
noncomputable def endTerm (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (x : World π.U (Bool × ℤ)) (a' : ℤ)
: ℝ :=
  signedExcess f.h n x.1 (copyWalk π (gridRoad g n φ (true, j)) x) (a' : ℝ) (wallCenter π φ j k x) -
    gaugeAt π (gridRoad g n φ (true, j)) x (wallCenter π φ j k x)

/-- The link cost is the start term at `W_j`, the excess of the crossing and the end term at
`W_{j+1}`.
-/
theorem linkCost_eq (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (x : World π.U (Bool × ℤ)) (a a' : ℤ)
    (γ : grid.Walk ((copyWalk π (gridRoad g n φ (true, j)) x).val.1 a)
      ((copyWalk π (gridRoad g n φ (true, j + 1)) x).val.1 a')) :
    linkCost π φ j k x a a' γ =
      startTerm π φ j k x a + walkExcess f.h n x.1 γ + endTerm π φ (j + 1) k x a' := by
  unfold linkCost correctedCost startTerm endTerm
  ring

/-- The corrected cost between a row center and an occurrence is the start term minus the gauge at
the occurrence.
-/
theorem correctedCost_center_left (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (x : World π.U (Bool × ℤ))
(a : ℤ) :
    correctedCost π (gridRoad g n φ (true, j)) x (wallCenter π φ j k x) (a : ℝ) =
      startTerm π φ j k x a - gaugeAt π (gridRoad g n φ (true, j)) x (a : ℝ) := by
  unfold correctedCost startTerm
  ring

/-- The corrected cost between an occurrence and a row center is the end term plus the gauge at the
occurrence.
-/
theorem correctedCost_center_right (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (x : World π.U (Bool × ℤ))
    (a' : ℤ) :
    correctedCost π (gridRoad g n φ (true, j)) x (a' : ℝ) (wallCenter π φ j k x) =
      endTerm π φ j k x a' + gaugeAt π (gridRoad g n φ (true, j)) x (a' : ℝ) := by
  unfold correctedCost endTerm
  ring

/-- The end term and the start term of one wall at one occurrence cancel. -/
theorem endTerm_add_startTerm (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (x : World π.U (Bool × ℤ)) (a :
ℤ) :
    endTerm π φ j k x a + startTerm π φ j k x a = 0 := by
  unfold endTerm startTerm
  have := signedExcess_add_swap f.h n x.1 (copyWalk π (gridRoad g n φ (true, j)) x)
    (a : ℝ) (wallCenter π φ j k x)
  linarith only [this]

/-- Telescoping: if every end term cancels the following start term, the sum of the start and end
terms of `q + 1`
links is the first start term plus the last end term. -/
theorem sum_telescope (D E : ℕ → ℝ) (q : ℕ) (hE : ∀ ν, ν < q → E ν + D (ν + 1) = 0) :
    ∑ ν ∈ Finset.range (q + 1), (D ν + E ν) = D 0 + E q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih (fun ν hν => hE ν (by omega))]
    have := hE q (by omega)
    linarith only [this]

end AhlbergHoffman.Strict.Improvement.PieceCostTelescopeAux
