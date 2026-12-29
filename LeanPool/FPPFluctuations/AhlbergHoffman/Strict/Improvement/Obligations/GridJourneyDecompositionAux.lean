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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingVertexSpec
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CoveringDefectPathwise
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CommonVertexOfPointAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridJourneyDecompositionAuxBasic

/-!
# The grid journey decomposition (helper for `gridJourney_decomposition`)

Source: Part V, Section 7.1, `found:lem-network` (Part V, Section 4.1), `eq:fb-defect` (Part V,
(3.2)). The three canonical
crossings of the grid journey exist almost surely and carry clock values within `6r` of the integers
`i, i', j, j'`
(`crossingVertex_spec`), the covering windows are read off the clock values, and the defects of the
two legs are
nonnegative on the full event of `coveringDefect_pathwise`; the identity is the definition of the
defect.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.GridJourneyDecompositionAux

/-- An almost sure property of the physical configuration holds almost surely in the world. -/
theorem ae_fst (P : Measure Config) [IsProbabilityMeasure P] (U : PrivateField) (Λ : Type)
    {Q : Config → Prop} (hQ : ∀ᵐ ω ∂P, Q ω) :
    letI := worldMeasurableSpace U Λ
    ∀ᵐ x ∂(worldLaw P U Λ), Q x.1 := by
  let := worldMeasurableSpace U Λ
  let := U.sampleMeasurable
  have : ∀ j, IsProbabilityMeasure (U.law j) := U.probability
  have hmp : MeasurePreserving Prod.fst (worldLaw P U Λ) P := by
    unfold worldLaw
    exact measurePreserving_fst
  exact hmp.quasiMeasurePreserving.ae hQ

/-- Almost surely the grid journey excess is the sum of two nonnegative leg defects and a potential
difference
(Part V, Section 7.1). -/
theorem main
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) :
    ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n, ∀ i j i' j' : ℤ,
      i ≤ i' → j ≤ j' →
      letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
        ∃ (r D₁ D₂ : ℝ) (a₁ a₂ b₂ b₃ : ℤ),
          gridJourneyExcess π i j i' j' x = some r ∧ 0 ≤ D₁ ∧ 0 ≤ D₂ ∧
          D₁ = occurrenceDefect f.h n x.1 (copyWalk π (gridRoad g n 0 (false, j)) x) (a₁ : ℝ) (a₂ :
          ℝ) ∧
          D₂ = occurrenceDefect f.h n x.1 (copyWalk π (gridRoad g n 0 (true, i')) x) (b₂ : ℝ) (b₃ :
          ℝ) ∧
          copyCut π (gridRoad g n 0 (false, j)) x ((i : ℝ) - 1) ≤ (a₁ : ℝ) ∧ a₁ ≤ a₂ ∧
          (a₂ : ℝ) ≤ copyCut π (gridRoad g n 0 (false, j)) x ((i' : ℝ) + 1) ∧
          copyCut π (gridRoad g n 0 (true, i')) x ((j : ℝ) - 1) ≤ (b₂ : ℝ) ∧ b₂ ≤ b₃ ∧
          (b₃ : ℝ) ≤ copyCut π (gridRoad g n 0 (true, i')) x ((j' : ℝ) + 1) ∧
          r = D₁ + D₂ +
            (((gridCrossingVertex π i' j' x).map fun v => (potential f.h n x.1 v).toReal).getD 0 -
              ((gridCrossingVertex π i j x).map fun v => (potential f.h n x.1 v).toReal).getD 0) :=
              by
  obtain ⟨q, hq⟩ := exists_denominator g
  obtain ⟨N, hN⟩ := crossingVertex_spec P F hPF p hp hMoment hAtom μ hμ f g
  refine ⟨q, N, fun n hqn hNn π i j i' j' hii hjj => ?_⟩
  have hd : IntegralScale g n := hq n hqn
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have h1 := hN n hNn π (gridRoad g n 0 (false, j)) (gridRoad g n 0 (true, i))
    ((i : ℝ) • directionA g + (j : ℝ) • directionB g) (isB_A j) (isB_B i)
    ⟨i, nominal_A hd i j⟩ ⟨j, nominal_B hd i j⟩
  have h2 := hN n hNn π (gridRoad g n 0 (false, j)) (gridRoad g n 0 (true, i'))
    ((i' : ℝ) • directionA g + (j : ℝ) • directionB g) (isB_A j) (isB_B i')
    ⟨i', nominal_A hd i' j⟩ ⟨j, nominal_B hd i' j⟩
  have h3 := hN n hNn π (gridRoad g n 0 (false, j')) (gridRoad g n 0 (true, i'))
    ((i' : ℝ) • directionA g + (j' : ℝ) • directionB g) (isB_A j') (isB_B i')
    ⟨i', nominal_A hd i' j'⟩ ⟨j', nominal_B hd i' j'⟩
  have h4 := ae_fst P π.U (Bool × ℤ)
    (coveringDefect_pathwise P F hPF p hp hMoment hAtom μ hμ f n)
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hD
  obtain ⟨a₁, c₁, e1, v1, tA1, tB1⟩ := hx1
  obtain ⟨a₂, b₂, e2, v2, tA2, tB2⟩ := hx2
  obtain ⟨a₃, b₃, e3, v3, tA3, tB3⟩ := hx3
  rw [param_A hd i j] at tA1
  rw [param_A hd i' j] at tA2
  rw [param_B hd i' j] at tB2
  rw [param_B hd i' j'] at tB3
  have hr : 12 * ((g.s : ℝ) / 1000) < 1 := by
    have := s_lt' g
    have := s_pos' g
    linarith
  -- the order of the occurrences along the two legs
  have ha12 : a₁ ≤ a₂ := by
    rcases hii.eq_or_lt with h | h
    · subst h
      have := e1.symm.trans e2
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      exact this.1.le
    · have hh : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
      exact le_of_clock_gap _ tA1 tA2 (by linarith)
  have hb23 : b₂ ≤ b₃ := by
    rcases hjj.eq_or_lt with h | h
    · subst h
      have := e2.symm.trans e3
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      exact this.2.le
    · have hh : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h
      exact le_of_clock_gap _ tB2 tB3 (by linarith)
  -- the covering windows
  have hc1 : copyCut π (gridRoad g n 0 (false, j)) x ((i : ℝ) - 1) ≤ (a₁ : ℝ) :=
    (Roads.cutParameter_le_iff _ _ _).2 (by linarith [(abs_le.1 tA1).1])
  have hc2 : (a₂ : ℝ) ≤ copyCut π (gridRoad g n 0 (false, j)) x ((i' : ℝ) + 1) :=
    le_cutParameter_of_clock_lt _ _ _ (by linarith [(abs_le.1 tA2).2])
  have hc3 : copyCut π (gridRoad g n 0 (true, i')) x ((j : ℝ) - 1) ≤ (b₂ : ℝ) :=
    (Roads.cutParameter_le_iff _ _ _).2 (by linarith [(abs_le.1 tB2).1])
  have hc4 : (b₃ : ℝ) ≤ copyCut π (gridRoad g n 0 (true, i')) x ((j' : ℝ) + 1) :=
    le_cutParameter_of_clock_lt _ _ _ (by linarith [(abs_le.1 tB3).2])
  -- the nonnegativity of the two leg defects
  have hD1 : 0 ≤ occurrenceDefect f.h n x.1 (copyWalk π (gridRoad g n 0 (false, j)) x) (a₁ : ℝ) (a₂
  : ℝ) :=
    (hD (copyWalk π (gridRoad g n 0 (false, j)) x) (i - 1) (i' + 1) a₁ a₂
      (by push_cast; exact hc1) (by exact_mod_cast ha12) (by push_cast; exact hc2)).1
  have hD2 : 0 ≤ occurrenceDefect f.h n x.1 (copyWalk π (gridRoad g n 0 (true, i')) x) (b₂ : ℝ) (b₃
  : ℝ) :=
    (hD (copyWalk π (gridRoad g n 0 (true, i')) x) (j - 1) (j' + 1) b₂ b₃
      (by push_cast; exact hc3) (by exact_mod_cast hb23) (by push_cast; exact hc4)).1
  -- the journey and its corners
  have hgj : gridJourneyExcess π i j i' j' x =
      some (forwardExcess f.h n x.1 (copyWalk π (gridRoad g n 0 (false, j)) x) a₁ a₂ +
        forwardExcess f.h n x.1 (copyWalk π (gridRoad g n 0 (true, i')) x) b₂ b₃) := by
    simp only [gridJourneyExcess, e1, e2, e3]
  have hcorner : gridCrossingVertex π i j x =
      some ((copyWalk π (gridRoad g n 0 (false, j)) x).val.1 a₁) := by
    simp [gridCrossingVertex, e1]
  have hcorner' : gridCrossingVertex π i' j' x =
      some ((copyWalk π (gridRoad g n 0 (true, i')) x).val.1 b₃) := by
    simp [gridCrossingVertex, e3, v3]
  refine ⟨_, _, _, a₁, a₂, b₂, b₃, hgj, hD1, hD2, rfl, rfl, hc1, ha12, hc2, hc3, hb23, hc4, ?_⟩
  rw [hcorner, hcorner']
  simp only [Option.map_some, Option.getD_some, occurrenceDefect, occurrencePotential_intCast, v2]
  ring

end AhlbergHoffman.Strict.Improvement.GridJourneyDecompositionAux
