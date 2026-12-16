/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorContact.Costs
import LeanPool.FPPFluctuations.Lattice.CorContact.Measurable
import LeanPool.FPPFluctuations.Lattice.CorContact.Coercivity
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import Mathlib.MeasureTheory.Measure.Prod

/-! The measurable contact kernel and the exceptional lags of a fixed field. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

theorem measurable_corContact_kernel (P : Measure (Config 1)) [SFinite P]
    (k N : ℤ) (S T : Finset ℤ) (G H f : ℤ → ℝ) :
    Measurable (fun z : ℝ × ℝ =>
      ∑' p : Vertex 1, P {ω | corContact k N S T G H f z.1 z.2 ω p}) := by
  refine Measurable.tsum fun p => ?_
  have hM : MeasurableSet {v : (ℝ × ℝ) × Config 1 |
    corContact k N S T G H f v.1.1 v.1.2 v.2 p} :=
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
      (measurableSet_corContact k N S T G H f p)
  exact measurable_measure_prodMk_left (ν := P) hM

theorem corArrival_add_lag (k N : ℤ) (I : Set ℤ) (G : ℤ → ℝ)
    (c : ℝ) (ω : Config 1) (x : Vertex 1) :
    corArrival k N I G c ω x = corArrival k N I G 0 ω x + (c : EReal) := by
  have he (i : I) : ((G i + c : ℝ) : EReal) + (corTime k 0 N ω (corVtx k 0 i) x : EReal) =
      ((G i + 0 : ℝ) : EReal) + (corTime k 0 N ω (corVtx k 0 i) x : EReal) + (c : EReal) := by
    rw [add_zero, EReal.coe_add]
    ac_rfl
  unfold corArrival
  simp_rw [he]
  refine le_antisymm ?_ (le_iInf fun i => add_le_add_left (iInf_le _ i) _)
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot c))
    (Or.inl (EReal.coe_ne_top c))).mp
  refine le_iInf fun i => ?_
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot c))
    (Or.inl (EReal.coe_ne_top c))).mpr
  exact iInf_le _ i

theorem corArrival_lt_top_of_inStrip {k N : ℤ} (hk : |k| ≤ 1) (hN : 2 ≤ N)
    (ω : Config 1) {I : Finset ℤ} (hI : I.Nonempty) (G : ℤ → ℝ) (c : ℝ)
    {x : Vertex 1} (hx : corInStrip k 0 N x) : corArrival k N (↑I) G c ω x < ⊤ := by
  obtain ⟨i, hi⟩ := hI
  refine (corArrival_le_offer k N ω G c hi x).trans_lt
    (EReal.add_lt_top (EReal.coe_ne_top _) (EReal.coe_ennreal_eq_top_iff.not.mpr ?_))
  exact (corTime_lt_top hk (by simpa using hN) ω (cor_contact_inStrip_left (by omega) i) hx).ne

private theorem corArrival_ne_bot_of_nonempty (k N : ℤ) (ω : Config 1) {I : Finset ℤ}
    (hI : I.Nonempty) (G : ℤ → ℝ) (c : ℝ) (x : Vertex 1) :
    corArrival k N (↑I) G c ω x ≠ ⊥ := by
  obtain ⟨i, _, he⟩ := exists_corArrival_eq_offer k N ω hI G c x
  rw [he]
  exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, (EReal.bot_lt_coe_ennreal _).ne'⟩

theorem corContact_countable_tie_lags {k N : ℤ} (hk : |k| ≤ 1) (hN : 2 ≤ N)
    (ω : Config 1) {S T : Finset ℤ} (hS : S.Nonempty) (hT : T.Nonempty)
    (G H f : ℤ → ℝ) {u v : ℝ}
    (hu : corFamilyBest k N (↑S) G f 0 ω = (u : EReal))
    (hv : corFamilyBest k N (↑T) H f 0 ω = (v : EReal)) :
    {c : ℝ | (∃ x : Vertex 1, corInStrip k 0 N x ∧
        corArrival k N (↑S) G 0 ω x = corArrival k N (↑T) H c ω x) ∨
      corFamilyBest k N (↑S) G f 0 ω = corFamilyBest k N (↑T) H f c ω}.Countable := by
  let d (x : Vertex 1) :=
    (corArrival k N (↑S) G 0 ω x).toReal - (corArrival k N (↑T) H 0 ω x).toReal
  refine Set.Countable.mono ?_ (Set.Countable.union (countable_range d) (countable_singleton (u -
    v)))
  intro c hc
  change (∃ x : Vertex 1, corInStrip k 0 N x ∧
      corArrival k N (↑S) G 0 ω x = corArrival k N (↑T) H c ω x) ∨
    corFamilyBest k N (↑S) G f 0 ω = corFamilyBest k N (↑T) H f c ω at hc
  rcases hc with ⟨x, hx, he⟩ | he
  · have h₁ := EReal.coe_toReal
      (corArrival_lt_top_of_inStrip hk hN ω hS G 0 hx).ne
      (corArrival_ne_bot_of_nonempty k N ω hS G 0 x)
    have h₂ := EReal.coe_toReal
      (corArrival_lt_top_of_inStrip hk hN ω hT H 0 hx).ne
      (corArrival_ne_bot_of_nonempty k N ω hT H 0 x)
    rw [corArrival_add_lag k N (↑T) H c ω x, ← h₁, ← h₂, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      at he
    exact Or.inl ⟨x, by dsimp [d]; linarith only [he]⟩
  · rw [corFamilyBest_add_lag k N ω T H f c, hu, hv, ← EReal.coe_add,
      EReal.coe_eq_coe_iff] at he
    exact Or.inr (mem_singleton_iff.mpr (by linarith only [he]))

end FPPLattice
