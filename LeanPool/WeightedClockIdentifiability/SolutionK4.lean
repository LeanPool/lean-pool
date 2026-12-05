/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.InterfaceK4
public import LeanPool.WeightedClockIdentifiability.GenericWeightedConnected43

/-! SolutionK4 for the selected C109 scope. -/

@[expose] public section
noncomputable section

open scoped BigOperators


namespace C109VenueK4

private def acceptedModel {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (t : ControlledK4 n E) (m : PositiveRates E) :
    CXS6106n.Partial43Observations.PhysicalCell n E where
  src := t.src
  dst := t.dst
  f := m.forward
  r := m.reverse
  θ := m.gain
  cell := t.cell
  w := t.w
  fpos := m.forward_pos
  rpos := m.reverse_pos
  θpos := m.gain_pos
  connected := t.connected
  cell_injective := t.cell_injective
  w_injective := t.w_injective
  tails := t.tails
  heads := t.heads

private theorem positiveLocus_eq_factor_locus {E I : Type*} [Fintype I]
    (F : I → MvPolynomial (E × Bool) ℝ) :
    positiveLocus (∏ i, F i) = CXS6106n.PositiveGenericSet.positiveGoodSet F := by
  ext x
  change ((∀ p, 0 < x p) ∧ MvPolynomial.eval x (∏ i, F i) ≠ 0) ↔
    ((∀ p, 0 < x p) ∧ ∀ i, MvPolynomial.eval x (F i) ≠ 0)
  rw [MvPolynomial.eval_prod]
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies]

end C109VenueK4

namespace C109VenueK4

universe u v

variable {n : ℕ} {E : Type u} [Fintype E] [DecidableEq E]

/-- The locus depends only on the reference topology and works for every gain
and every compatible positive connected competitor. -/
theorem ordinary_generic_identification (t : ControlledK4 n E) :
    ∃ P : MvPolynomial (E × Bool) ℝ,
      P ≠ 0 ∧ IsOpen (positiveLocus P) ∧ (positiveLocus P).Nonempty ∧
      positiveOrthant E ⊆ closure (positiveLocus P) ∧
      ∀ (m : PositiveRates E), rateCoordinates m ∈ positiveLocus P →
        ∀ {n' : ℕ} {E' : Type v} [Fintype E'] [DecidableEq E']
          (t' : ControlledK4 n' E') (m' : PositiveRates E'),
          matches43 t t' (ordinaryReading t m) (ordinaryReading t' m') →
          normalizedRates t' m' = normalizedRates t m ∧
            cycleExponential t' m' = cycleExponential t m ∧
              cycleAffinity t' m' = cycleAffinity t m := by
  let F := CXS6106n.Connected43GuardExpressions.factors t.src t.dst t.cell
  have hL : positiveLocus (∏ i, F i) =
      CXS6106n.Connected43GuardExpressions.goodSet t.src t.dst t.cell := by
    rw [positiveLocus_eq_factor_locus,
      CXS6106n.Connected43GuardExpressions.goodSet_eq_polynomial_locus]
  obtain ⟨hne, hopen, hnonempty, hdense⟩ :=
    CXS6106n.GenericConnected43.connected_generic_locus t.src t.dst t.cell t.w
      t.connected t.cell_injective t.w_injective t.tails t.heads
  refine ⟨∏ i, F i, hne, ?_, ?_, ?_, ?_⟩
  · rw [hL]
    exact hopen
  · rw [hL]
    exact hnonempty
  · rw [hL]
    exact hdense
  · intro m hm n' E' instFintype instDecidableEq t' m' hobs
    rw [hL] at hm
    exact CXS6106n.GenericConnected43.generic43_identifies_original_affinity
      (acceptedModel t m) (acceptedModel t' m') hm hobs

/-- The reference weights are fixed throughout acquisition. A competitor can
have its own fixed positive weights, gain, topology and number of states. -/
theorem weighted_generic_identification (t : ControlledK4 n E)
    (W : Fin (n + 1) → ℝ) (hW : ∀ i, 0 < W i) :
    ∃ P : MvPolynomial (E × Bool) ℝ,
      P ≠ 0 ∧ IsOpen (positiveLocus P) ∧ (positiveLocus P).Nonempty ∧
      positiveOrthant E ⊆ closure (positiveLocus P) ∧
      ∀ (m : PositiveRates E), rateCoordinates m ∈ positiveLocus P →
        ∀ {n' : ℕ} {E' : Type v} [Fintype E'] [DecidableEq E']
          (t' : ControlledK4 n' E') (m' : PositiveRates E')
          (W' : Fin (n' + 1) → ℝ), (∀ i, 0 < W' i) →
          matches43 t t' (weightedReading t m W) (weightedReading t' m' W') →
          normalizedRates t' m' = normalizedRates t m ∧
            cycleExponential t' m' = cycleExponential t m ∧
              cycleAffinity t' m' = cycleAffinity t m := by
  let F := CXS6106n.GenericWeightedConnected43.weightedFactors t.src t.dst t.cell W
  have hL : positiveLocus (∏ i, F i) =
      CXS6106n.GenericWeightedConnected43.weightedGoodSet t.src t.dst t.cell W :=
    positiveLocus_eq_factor_locus F
  obtain ⟨hne, hopen, hnonempty, hdense⟩ :=
    CXS6106n.GenericWeightedConnected43.connected_generic_locus t.src t.dst t.cell t.w
      t.connected t.cell_injective t.w_injective t.tails t.heads W hW
  refine ⟨∏ i, F i, hne, ?_, ?_, ?_, ?_⟩
  · rw [hL]
    exact hopen
  · rw [hL]
    exact hnonempty
  · rw [hL]
    exact hdense
  · intro m hm n' E' instFintype instDecidableEq t' m' W' hW' hobs
    rw [hL] at hm
    exact CXS6106n.GenericWeightedConnected43.generic43_identifies_original_affinity
      (acceptedModel t m) (acceptedModel t' m') W W' hW hW' hm hobs

end C109VenueK4
