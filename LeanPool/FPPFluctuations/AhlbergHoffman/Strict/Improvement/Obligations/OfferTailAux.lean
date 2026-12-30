/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CompletionWorldLawAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferIndependenceAuxMeasure
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferTailAuxBasic

/-!
# Helpers for `offerTail`: the bound at a fixed pair

Source: Part V, Section 9.3.

For a fixed pair `π`, block `m` and cut pair number `c`, the decomposition `U = ∑_j X_j^*/β + e` of
`offerDecomposition`
(`offerDecomposition`) and the phase-zero links of `oneCap` and `phasesLocality` give the
phase-averaged tail bound:

* `card_columns_le`: the number of columns `k - l` of the cut pair is at most `36 L`;
* `offer_tail_fixed`: measurability of `U` at each phase and
  `q_s⁻¹ ∑_a P(U_a > T) ≤ (2 C_e + 2 (36 L)² (C_X + 1)) / T`, from the error bound `C_e`, the grid
  law of the links
  (`completionWorld_law`), the law of the link at phase `a` as the phase-zero law at a shifted row
  (`phasesLocality` (a)) and
  the capped means of the phase-zero links (`oneCap` (2)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.OfferTailAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The number of columns `k - l` of a cut pair is at most `36 L`. -/
theorem card_columns_le (L : ℕ) (m : ℤ) (c : Fin 4) :
    ((Finset.Ico ((pairEnds L m c).1 + 1) ((pairEnds L m c).2 - 1)).card : ℝ) ≤ 36 * (L : ℝ) := by
  have h1 : (c.val % 2 : ℕ) ≤ 1 := by omega
  have h2 : ((c.val / 2 : ℕ) : ℤ) ≥ 0 := by positivity
  have h3 : ((c.val % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast h1
  have hL : (0 : ℤ) ≤ (L : ℤ) := by positivity
  have h4 : (L : ℤ) * ((c.val % 2 : ℕ) : ℤ) ≤ (L : ℤ) * 1 := mul_le_mul_of_nonneg_left h3 hL
  have h5 : 0 ≤ (L : ℤ) * ((c.val / 2 : ℕ) : ℤ) := mul_nonneg hL h2
  have hle : ((pairEnds L m c).2 - 1) - ((pairEnds L m c).1 + 1) ≤ 36 * (L : ℤ) := by
    unfold pairEnds blockLength blockShift
    simp only
    nlinarith
  rw [Int.card_Ico]
  have : (((pairEnds L m c).2 - 1 - ((pairEnds L m c).1 + 1)).toNat : ℤ) ≤ 36 * (L : ℤ) := by
    rw [Int.toNat_eq_max]
    exact max_le hle (by positivity)
  have h6 : (((pairEnds L m c).2 - 1 - ((pairEnds L m c).1 + 1)).toNat : ℝ) ≤ 36 * (L : ℝ) := by
    exact_mod_cast this
  exact h6

/-- The world law is a probability measure. -/
theorem worldLaw_isProb (U : PrivateField) (Λ : Type) :
    letI := worldMeasurableSpace U Λ
    IsProbabilityMeasure (worldLaw P U Λ) := by
  let := U.sampleMeasurable
  let : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
  unfold worldLaw
  infer_instance

/-- The phase-averaged tail of `U(t, u')` at a fixed pair, from the decomposition and the phase-zero
links.
-/
theorem offer_tail_fixed {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (π : RoadPair P g n) (L : ℕ) (hL : 1 ≤ L) (q_s : ℕ) (hq : 0 < q_s) (m : ℤ) (c : Fin 4)
    (T C_e C_X : ℝ) (hT : 0 < T) (hCe : 0 ≤ C_e) :
    letI := worldMeasurableSpace π.U BlockLabel
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    (∀ (φ : ℝ) (j k : ℤ), Measurable (link π φ j k)) →
    (∀ a j k : ℤ, 0 ≤ a → a < (q_s : ℤ) →
      (worldLaw P π.U (Bool × ℤ)).map (link π ((a : ℝ) * rowSpacing g) j k) =
        (worldLaw P π.U (Bool × ℤ)).map (link π 0 0 ((k - 8000 * j - a) % (q_s : ℤ)))) →
    (∀ h : ℕ, h < q_s →
      Integrable (fun x => min (max ((link π 0 0 (h : ℤ) x).toReal / π.value) 0) T)
        (worldLaw P π.U (Bool × ℤ))) →
    (1 / (q_s : ℝ)) * ∑ h ∈ Finset.range q_s,
        ∫ x, min (max ((link π 0 0 (h : ℤ) x).toReal / π.value) 0) T ∂(worldLaw P π.U (Bool × ℤ)) ≤
      C_X + 1 →
    (∀ a : ℕ, a < q_s →
      ∫⁻ x, ENNReal.ofReal
          |offerCost π L ((a : ℝ) * rowSpacing g) m c x -
            (∑ j ∈ Finset.Ico ((pairEnds L m c).1 + 1) ((pairEnds L m c).2 - 1),
              (link π ((a : ℝ) * rowSpacing g) j (offerRowIndex (pairEnds L m c).1 j)
                (completionWorld π L (.offer m c) x)).toReal) / π.value|
        ∂(worldLaw P π.U BlockLabel) ≤ ENNReal.ofReal C_e) →
    (∀ a : ℕ, a < q_s → Measurable (offerCost π L ((a : ℝ) * rowSpacing g) m c)) ∧
      (q_s : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.range q_s,
          worldLaw P π.U BlockLabel {x | T < offerCost π L ((a : ℝ) * rowSpacing g) m c x} ≤
        ENNReal.ofReal ((2 * C_e + 2 * (36 * (L : ℝ)) ^ 2 * (C_X + 1)) / T) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  intro hlinkm hlinklaw hint havg hdec
  have _ : IsProbabilityMeasure (worldLaw P π.U BlockLabel) := worldLaw_isProb π.U BlockLabel
  have _ : IsProbabilityMeasure (worldLaw P π.U (Bool × ℤ)) := worldLaw_isProb π.U (Bool × ℤ)
  have hUm : ∀ a : ℕ, Measurable (offerCost π L ((a : ℝ) * rowSpacing g) m c) := fun a =>
    OfferIndependenceAux.measurable_offerCost hPF π L _ m c
  refine ⟨fun a _ => hUm a, ?_⟩
  have hΦ := CompletionWorldLawAux.completion_law hPF π L (.offer m c)
  have hYm : ∀ (φ : ℝ) (j k : ℤ),
      Measurable (fun w => (link π φ j k w).toReal / π.value) := fun φ j k =>
    (measurable_ereal_toReal.comp (hlinkm φ j k)).div_const _
  have hLpos : (1 : ℝ) ≤ 36 * (L : ℝ) := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  refine phase_average_tail_le (worldLaw P π.U BlockLabel) (worldLaw P π.U (Bool × ℤ))
    (completionWorld π L (.offer m c)) hΦ q_s hq
    (Finset.Ico ((pairEnds L m c).1 + 1) ((pairEnds L m c).2 - 1)) (36 * (L : ℝ)) hLpos
    (card_columns_le L m c)
    (fun a => offerCost π L ((a : ℝ) * rowSpacing g) m c)
    (fun a j w => (link π ((a : ℝ) * rowSpacing g) j (offerRowIndex (pairEnds L m c).1 j) w).toReal
      / π.value)
    (fun h w => (link π 0 0 h w).toReal / π.value)
    (fun j => offerRowIndex (pairEnds L m c).1 j - 8000 * j) T C_e C_X hT hCe
    (fun a _ => hUm a) (fun a _ j => hYm _ _ _) (fun h _ _ => hYm _ _ _) ?_ ?_ ?_ ?_
  · intro a ha
    have := hdec a ha
    simpa only [← Finset.sum_div] using this
  · intro a ha j _
    have h1 := hlinklaw (a : ℤ) j (offerRowIndex (pairEnds L m c).1 j) (by positivity) (by
      exact_mod_cast ha)
    simp only [Int.cast_natCast] at h1
    have e1 := Measure.map_map (μ := worldLaw P π.U (Bool × ℤ))
      (measurable_ereal_toReal.div_const π.value) (hlinkm ((a : ℝ) * rowSpacing g) j (offerRowIndex
        (pairEnds L m c).1 j))
    have e2 := Measure.map_map (μ := worldLaw P π.U (Bool × ℤ))
      (measurable_ereal_toReal.div_const π.value)
      (hlinkm 0 0 ((offerRowIndex (pairEnds L m c).1 j - 8000 * j - (a : ℤ)) % (q_s : ℤ)))
    have e3 := congrArg (Measure.map (fun x : EReal => x.toReal / π.value)) h1
    rw [e1, e2] at e3
    exact e3
  · intro h h0 hq0
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    exact hint k (by exact_mod_cast hq0)
  · exact havg

end AhlbergHoffman.Strict.Improvement.OfferTailAux
