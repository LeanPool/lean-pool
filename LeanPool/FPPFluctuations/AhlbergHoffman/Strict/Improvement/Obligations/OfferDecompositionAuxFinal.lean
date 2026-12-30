/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferDecompositionAuxMain
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CompletionWorldLaw
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CostBounds
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingVertexSpec
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLtTop
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkMeasurableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkNegPartMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LongRoadOfferAgree
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryNodeSpec

/-!
# Helpers for `offerDecomposition`: the assembly

Source: Part V, Section 9.3. The constants are chosen as follows: `δ₀` is the least of the
neighborhoods of
`costBounds`, `longRoad_offer_agree` and `link_negPart_mean`; `L₀` is at least the one of
`longRoad_offer_agree`
and `10`; for `L ≥ L₀` the family of roads `winSet` of an offer has at most `36 L + 2` members,
windows of length at
most `36 L + 2` and nominal points within `36 L + 2` of `t A`, which fixes the constants of
`costBounds`; `C` is its
constant at `s = 8000 / q_s`, and `C_b = (36 L + 4) (2 C)`. The scale `(N, q)` collects those of the
dependencies (the
node facts come from `crossingVertex_spec`, the transitive dependency `crossingVertex_spec` of
`primaryNode_spec`, whose statement carries the
positions of the nodes).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.OfferDecompositionAux

/-- The four candidate cut pairs have `t + 2 ≤ u'` and `u' - t ≤ 36 L`. -/
theorem pairEnds_bounds (L : ℕ) (hL : 1 ≤ L) (m : ℤ) (c : Fin 4) :
    (pairEnds L m c).1 + 2 ≤ (pairEnds L m c).2 ∧ (pairEnds L m c).2 - (pairEnds L m c).1 ≤
      36 * L := by
  have h1 : (c.val / 2 : ℕ) = 0 ∨ (c.val / 2 : ℕ) = 1 := by have := c.isLt; omega
  have h2 : (c.val % 2 : ℕ) = 0 ∨ (c.val % 2 : ℕ) = 1 := by omega
  have hmul : (m + 1) * (24 * (L : ℤ)) = m * (24 * (L : ℤ)) + 24 * L := by ring
  unfold pairEnds blockLength blockShift
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp only [h1, h2] <;> push_cast <;>
    constructor <;> omega

/-- Almost surely a link is not `⊥`, if the mean of its negative part is finite. -/
theorem ae_link_ne_bot {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace
  μ}
    {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (C : ℝ)
    (h : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∫⁻ y, (-(link π φ j k y)).toENNReal ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal C) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)), link π φ j k y ≠ ⊥ := by
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  have hm : Measurable fun y => (-(link π φ j k y)).toENNReal :=
    measurable_ereal_toENNReal.comp (measurable_neg.comp (LinkMeasurableAux.measurable_link π φ j
      k))
  have hlt := ae_lt_top hm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  filter_upwards [hlt] with y hy hbot
  rw [hbot] at hy
  simp at hy

/-- The offer decomposition: the statement of `offerDecomposition`. -/
theorem offerDecomposition_main
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < 1 / 10 →
      ∃ C_b : ℝ, 0 ≤ C_b ∧ ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) →
      NearFaceEndpoints δ₀ g →
      ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ a : ℕ, a < q_s →
        ∀ (m : ℤ) (c : Fin 4),
          letI := worldMeasurableSpace π.U BlockLabel
          ∫⁻ x, ENNReal.ofReal
              |offerCost π L ((a : ℝ) * rowSpacing g) m c x -
                (∑ j ∈ Finset.Ico ((pairEnds L m c).1 + 1) ((pairEnds L m c).2 - 1),
                  (link π ((a : ℝ) * rowSpacing g) j (offerRowIndex (pairEnds L m c).1 j)
                    (completionWorld π L (.offer m c) x)).toReal) / π.value|
            ∂(worldLaw P π.U BlockLabel) ≤ ENNReal.ofReal C_b := by
  obtain ⟨δ₁, hδ₁, hcb⟩ := costBounds P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₂, hδ₂, L₂, hagr⟩ := longRoad_offer_agree P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₃, hδ₃, hneg⟩ := link_negPart_mean P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), max 10 L₂, le_max_left _ _, ?_⟩
  intro L hL q_s hq hq'
  have hL10 : 10 ≤ L := (le_max_left _ _).trans hL
  have hL2 : L₂ ≤ L := (le_max_right _ _).trans hL
  obtain ⟨R, hR, hCB⟩ := hcb (36 * L + 2) (36 * (L : ℝ) + 2) (36 * (L : ℝ) + 2)
  obtain ⟨C, hC0, hCB⟩ := hCB ((8000 : ℚ) / q_s)
  obtain ⟨Cn, hCn0, hnegC⟩ := hneg q_s hq
  refine ⟨((36 * L + 4 : ℕ) : ℝ) * (2 * C), by positivity, ?_⟩
  intro g hgs hnear
  have hgs' : g.s = (8000 : ℚ) / q_s := by
    have : ((g.s : ℚ) : ℝ) = (((8000 : ℚ) / q_s : ℚ) : ℝ) := by rw [hgs]; push_cast; rfl
    exact_mod_cast this
  have hn1 : NearFaceEndpoints δ₁ g := hnear.mono (min_le_left _ _)
  have hn2 : NearFaceEndpoints δ₂ g := hnear.mono ((min_le_right _ _).trans (min_le_left _ _))
  have hn3 : NearFaceEndpoints δ₃ g := hnear.mono ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Ncb, hNcb⟩ := hCB g hgs' hn1
  obtain ⟨Nag, hNag⟩ := hagr L hL2 g hn2
  obtain ⟨Nlt, hNlt⟩ := link_lt_top P F hPF p hp hMoment hAtom μ hμ f g
  obtain ⟨Nneg, qneg, hNneg⟩ := hnegC g hgs hn3
  obtain ⟨Ncv, hNcv⟩ := crossingVertex_spec P F hPF p hp hMoment hAtom μ hμ f g
  have hq0 : q_s ≠ 0 := by
    rintro rfl
    simp at hq
  obtain ⟨qex, hqex⟩ := PrimaryNodeSpecAux.exists_scale g hq0 hgs
  refine ⟨max Ncb (max Nag (max Nlt (max Nneg Ncv))), qneg * qex, ?_⟩
  intro n hn hqn π a ha m c
  have hn1' : Ncb ≤ n := (le_max_left _ _).trans hn
  have hn2' : Nag ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn3' : Nlt ≤ n := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _
    _)).trans hn
  have hn4' : Nneg ≤ n :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _
      _)).trans hn
  have hn5' : Ncv ≤ n :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _
      _)).trans hn
  have hqn1 : (qneg : ℕ) ∣ (n : ℕ) := (Dvd.intro _ rfl).trans hqn
  have hqn2 : (qex : ℕ) ∣ (n : ℕ) := (Dvd.intro_left _ rfl).trans hqn
  -- the phase
  set φ : ℝ := (a : ℝ) * rowSpacing g with hφ
  have hσ : rowSpacing g = 1 / (q_s : ℝ) := PrimaryNodeSpecAux.rowSpacing_eq hq0 hgs
  have hqpos : (0 : ℝ) < q_s := by exact_mod_cast Nat.pos_of_ne_zero hq0
  have hφ0 : 0 ≤ φ := by rw [hφ, hσ]; positivity
  have hφ1 : φ ≤ 1 := by
    rw [hφ, hσ, mul_one_div, div_le_one hqpos]
    exact_mod_cast ha.le
  have hex : ∀ (j : ℤ) (i : Fin 2), ∃ z : ℤ,
      ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) i = z := fun j i => hqex n hqn2 j a i
  have hβ : 0 < π.value := LinkNegPartMeanAux.value_pos P F hPF p hp hMoment hAtom μ hμ f π
  obtain ⟨hu0, hu⟩ := pairEnds_bounds L (by omega) m c
  generalize hpe : pairEnds L m c = tu at hu0 hu ⊢
  obtain ⟨t, u⟩ := tu
  dsimp only at hu0 hu ⊢
  have hcard : (winSet g n φ t u).card ≤ 36 * L + 2 := by
    have := card_winSet_le (g := g) (n := n) φ t u
    omega
  have hwin := winSet_bounds φ hφ0 hφ1 hex L (by omega) t u (by omega) hu
  obtain ⟨U, hUm, -, hUint, hUae⟩ := hNcb n hn1' π (winSet g n φ t u) ((t : ℝ) • directionA g)
    (winLo t (10 * L)) (winHi u (10 * L)) hcard hwin
  have hmpP := completionWorld_law P F hPF p hp hMoment hAtom μ hμ f g n π L .primary
  have hmpO := completionWorld_law P F hPF p hp hMoment hAtom μ hμ f g n π L (.offer m c)
  refine decomp_integral π φ hφ0 hφ1 L hL10 m c t u hpe hu0 hu hβ C hC0.le hmpP hmpO
    (fun j => goodNode_ae π φ j (hex j) (hNcv n hn5' π)) ?_
    (fun j => hNlt n hn3' π φ j (offerRowIndex t j))
    (fun j => ae_link_ne_bot π φ j (offerRowIndex t j) (Cn * π.value)
      (hNneg n hn4' hqn1 π a ha j (offerRowIndex t j))) U hUm ?_ hUint
  · filter_upwards [hNag n hn2' π m c] with x hx
    rw [hpe] at hx
    exact ⟨hx t (by simp), hx u (by simp)⟩
  · exact hUae.mono fun y hy => hy

end AhlbergHoffman.Strict.Improvement.OfferDecompositionAux
