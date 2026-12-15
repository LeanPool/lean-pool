/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
import LeanPool.FPPFluctuations.Lattice.CorContact.Lag
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! Cross-family ties at any pair of strip vertices occur on a null set of lags. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem cor_move_measurable_arrival (k N : ℤ) (S : Finset ℤ) (G : ℤ → ℝ)
    {lag : ℝ × Config 1 → ℝ} (hlag : Measurable lag) (x : Vertex 1) :
    Measurable (fun z : ℝ × Config 1 => corArrival k N (↑S) G (lag z) z.2 x) :=
  Measurable.iInf fun i : (↑S : Set ℤ) =>
    (measurable_const.add hlag).coe_real_ereal.add
      ((measurable_corTimeIn (corStripEdges k 0 N) (corVtx k 0 i) x).coe_ereal_ennreal.comp
        measurable_snd)

private theorem cor_move_arrival_coe_toReal {k N : ℤ} (hk : |k| ≤ 1) (hN : 2 ≤ N)
    (ω : Config 1) {S : Finset ℤ} (hS : S.Nonempty) (G : ℤ → ℝ)
    {x : Vertex 1} (hx : corInStrip k 0 N x) :
    ((corArrival k N (↑S) G 0 ω x).toReal : EReal) = corArrival k N (↑S) G 0 ω x := by
  refine EReal.coe_toReal (corArrival_lt_top_of_inStrip hk hN ω hS G 0 hx).ne ?_
  obtain ⟨i, _, he⟩ := exists_corArrival_eq_offer k N ω hS G 0 x
  rw [he]
  exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, (EReal.bot_lt_coe_ennreal _).ne'⟩

theorem ae_ae_cor_no_cross_ties (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (k N : ℤ) (hk : |k| ≤ 1) (hN : 2 ≤ N)
    (S T : Finset ℤ) (hS : S.Nonempty) (hT : T.Nonempty) (G H : ℤ → ℝ) :
    ∀ᵐ c ∂(volume : Measure ℝ), ∀ᵐ ω ∂P, ∀ x y : Vertex 1,
      corInStrip k 0 N x → corInStrip k 0 N y →
      corArrival k N (↑S) G 0 ω x ≠ corArrival k N (↑T) H c ω y := by
  have hp (x y : Vertex 1) :
      ∀ᵐ c ∂(volume : Measure ℝ), ∀ᵐ ω ∂P, corInStrip k 0 N x → corInStrip k 0 N y →
        corArrival k N (↑S) G 0 ω x ≠ corArrival k N (↑T) H c ω y := by
    by_cases hx : corInStrip k 0 N x
    · by_cases hy : corInStrip k 0 N y
      · have hm : MeasurableSet {z : ℝ × Config 1 |
            corArrival k N (↑S) G 0 z.2 x ≠ corArrival k N (↑T) H z.1 z.2 y} :=
          (measurableSet_eq_fun
            (cor_move_measurable_arrival k N S G measurable_const x)
            (cor_move_measurable_arrival k N T H measurable_fst y)).compl
        have h : ∀ᵐ c ∂(volume : Measure ℝ), ∀ᵐ ω ∂P,
            corArrival k N (↑S) G 0 ω x ≠ corArrival k N (↑T) H c ω y := by
          apply (Measure.ae_ae_comm (μ := volume) (ν := P) hm).2
          filter_upwards with ω
          let d := (corArrival k N (↑S) G 0 ω x).toReal - (corArrival k N (↑T) H 0 ω y).toReal
          filter_upwards [(volume : Measure ℝ).ae_ne d] with c hc
          intro he
          rw [corArrival_add_lag k N (↑T) H c ω y, ← cor_move_arrival_coe_toReal hk hN ω hS G hx,
            ← cor_move_arrival_coe_toReal hk hN ω hT H hy, ← EReal.coe_add,
            EReal.coe_eq_coe_iff] at he
          apply hc
          dsimp [d]
          linarith only [he]
        filter_upwards [h] with c hc
        filter_upwards [hc] with ω hω _ _
        exact hω
      · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ h => (hy h).elim
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ h => (hx h).elim
  have hc := ae_all_iff.mpr (fun x => ae_all_iff.mpr (hp x))
  filter_upwards [hc] with c hc
  exact ae_all_iff.mpr fun x => ae_all_iff.mpr (hc x)

end FPPLattice
