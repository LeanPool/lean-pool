/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScCell.Chain
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Chaining over an intrinsic cap

Use the planar scale-cell geometry and its fixed physical cutoff. The chain
estimate takes a link budget so it can be applied to the intrinsic pair tail.
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory Set
open CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal BigOperators

/-- Place a lattice displacement relative to `o` in the chosen forward or backward direction. -/
@[expose] def intCapsPlace (o : Vertex 1) (back : Bool) (p : Vertex 1) : Vertex 1 :=
  if back then o - p else o + p

/-- Passage time between the placed endpoints minus the linear prediction. -/
@[expose] noncomputable def intCapsCost (μ : PtNorm 1) (t b : ℝ) (o : Vertex 1)
    (back : Bool) (ω : Config 1) (p q : Vertex 1) : ℝ :=
  (passageTime ω (intCapsPlace o back p) (intCapsPlace o back q) : ℝ) -
    scLinear μ t b (q - p)

theorem intCaps_place_zero (o : Vertex 1) (back : Bool) :
    intCapsPlace o back 0 = o := by cases back <;> simp [intCapsPlace]

private theorem intCaps_cost_triangle (μ : PtNorm 1) (t b : ℝ) (o : Vertex 1)
    (back : Bool) (ω : Config 1) (p q r : Vertex 1) :
    intCapsCost μ t b o back ω p r ≤
      intCapsCost μ t b o back ω p q + intCapsCost μ t b o back ω q r := by
  have h : (passageTime ω (intCapsPlace o back p) (intCapsPlace o back r) : ℝ) ≤
      (passageTime ω (intCapsPlace o back p) (intCapsPlace o back q) : ℝ) +
        (passageTime ω (intCapsPlace o back q) (intCapsPlace o back r) : ℝ) := by
    exact_mod_cast passageTime_triangle ω (intCapsPlace o back p) (intCapsPlace o back q)
      (intCapsPlace o back r)
  simp only [intCapsCost, scCell_linear_sub]
  linarith only [h]

theorem intCaps_passage_eq (o : Vertex 1) (back : Bool) (ω : Config 1) (p q : Vertex 1) :
    let l := if back then intCapsPlace o back q else intCapsPlace o back p
    passageTime ω (intCapsPlace o back p) (intCapsPlace o back q) =
      passageTime ω l (l + (q - p)) := by
  cases back
  · have h : o + p + (q - p) = o + q := by abel
    simp only [intCapsPlace, Bool.false_eq_true, ite_false, h]
  · have h : o - q + (q - p) = o - p := by abel
    simpa only [intCapsPlace, ite_true, h] using passageTime_symm ω (o - p) (o - q)

/-- Length, transverse tolerance and rounding requirements for a link in the cap chain. -/
@[expose] def intCapsEdgeFits (n t w θ δ : ℝ) (d : Vertex 1) (y : ℝ) : Prop :=
  n * δ / 4 ≤ (d.1 : ℝ) ∧ (d.1 : ℝ) ≤ 2 * n * δ ∧
    |y| ≤ θ * δ ∧ |(d.2 0 : ℝ) - t * d.1 - w * y| ≤ 3 ∧ |(d.2 0 : ℝ)| ≤ 3 * d.1

theorem intCaps_connector_cover {P : Measure (Config 1)} {μ : PtNorm 1}
    {n w v t b a θ T : ℝ} (o : Vertex 1) (back : Bool)
    (hn : 0 < n) (hw : 0 < w) (hwn : w ≤ n) (ht : |t| ≤ 2)
    (ha : 0 < a) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 8) (haN : 32 ≤ n * a)
    (H : ℕ → ℝ)
    (hbudget : ∀ J : ℕ, (∑ j ∈ Finset.range (J + 1), H j) ≤ T)
    (htrial : ∀ (j : ℕ) (p q : Vertex 1) (y : ℝ), 32 ≤ n * scCellScale a j →
      intCapsEdgeFits n t w θ (scCellScale a j) (q - p) y →
      P {ω | H j < intCapsCost μ t b o back ω p q} ≤
        ENNReal.ofReal (Real.exp (-(v + scCellTrialRate * (j + 1))))) :
    P {ω | ∃ q : Vertex 1, |scCoordR n q - a| ≤ θ * a ∧ |scCoordY t w q| ≤ θ * a ∧
        T < intCapsCost μ t b o back ω 0 q} ≤ ENNReal.ofReal (Real.exp (-v)) := by
  classical
  obtain ⟨J, hJ, hJ', hdepth⟩ := scCell_stop haN
  let Z (j : ℕ) (p : Fin j → ScCellBranch) := scCellRound n t w (scCellNode a θ j p)
  let src (j : ℕ) (i : ScCellTrial j) := Z j (Fin.init i.1)
  let dst (j : ℕ) (i : ScCellTrial j) :=
    if j < J then Z (j + 1) i.1 else src j i + scCellOffset i.2
  let Y (j : ℕ) (i : ScCellTrial j) :=
    if j < J then (scCellNode a θ (j + 1) i.1).2 - (scCellNode a θ j (Fin.init i.1)).2
    else scCoordY t w (dst j i) - (scCellNode a θ j (Fin.init i.1)).2
  let B (j : ℕ) (i : ScCellTrial j) : Set (Config 1) :=
    if j ≤ J ∧ intCapsEdgeFits n t w θ (scCellScale a j) (dst j i - src j i) (Y j i)
    then {ω | H j < intCapsCost μ t b o back ω (src j i) (dst j i)}
    else ∅
  have hB (j : ℕ) (i : ScCellTrial j) :
      P (B j i) ≤ ENNReal.ofReal (Real.exp (-(v + scCellTrialRate * (j + 1)))) := by
    unfold B
    split
    · rename_i h
      exact htrial j (src j i) (dst j i) (Y j i) (hdepth j h.1) h.2
    · rw [measure_empty]
      exact bot_le
  have hsub : {ω | ∃ q : Vertex 1, |scCoordR n q - a| ≤ θ * a ∧ |scCoordY t w q| ≤ θ * a ∧
      T < intCapsCost μ t b o back ω 0 q} ⊆
        ⋃ j, ⋃ i, B j i := by
    rintro ω ⟨q, hq₁, hq₂, hbad⟩
    by_contra hout
    have hgood (j : ℕ) (i : ScCellTrial j) (hj : j ≤ J)
        (hi : intCapsEdgeFits n t w θ (scCellScale a j) (dst j i - src j i) (Y j i)) :
        intCapsCost μ t b o back ω (src j i) (dst j i) ≤ H j := by
      apply le_of_not_gt
      intro h
      apply hout
      have htest : j ≤ J ∧ intCapsEdgeFits n t w θ (scCellScale a j) (dst j i - src j i) (Y j i) :=
        ⟨hj, hi⟩
      exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨i, by
        simpa only [B, ite_eq_left htest, mem_ofPred_eq] using h⟩⟩
    have hchain (j : ℕ) (hj : j ≤ J) (p : Fin j → ScCellBranch) :
        intCapsCost μ t b o back ω 0 (Z j p) ≤ ∑ l ∈ Finset.range j, H l := by
      induction j with
      | zero =>
        rw [show Z 0 p = 0 from scCell_round_node_zero n t w a θ p]
        simp [intCapsCost, passageTime_self, scCell_linear_zero]
      | succ j ih =>
        let e : ScCellOffset := (0, 0)
        let i : ScCellTrial j := (p, e)
        have hj' : j < J := by omega
        have hfit : intCapsEdgeFits n t w θ (scCellScale a j) (dst j i - src j i) (Y j i) := by
          simpa only [dst, Y, ite_eq_left hj', src, i, Z, intCapsEdgeFits] using
            scCell_rounded_edge hn ht hw hwn ha hθ hθ₁ j (hdepth j hj'.le) p
        have he := hgood j i hj'.le hfit
        simp only [dst, ite_eq_left hj', src, i] at he
        rw [Finset.sum_range_succ]
        exact (intCaps_cost_triangle μ t b o back ω 0 (Z j (Fin.init p)) (Z (j + 1) p)).trans
          (add_le_add (ih hj'.le (Fin.init p)) he)
    have hq₁' : |(scCoordR n q, scCoordY t w q).1 - (a, (0 : ℝ)).1| ≤ 2 * θ * a / 2 := by
      dsimp only
      linarith only [hq₁]
    have hq₂' : |(scCoordR n q, scCoordY t w q).2 - (a, (0 : ℝ)).2| ≤ 2 * θ * a / 2 := by
      dsimp only
      rw [sub_zero]
      linarith only [hq₂]
    obtain ⟨p, hp₁, hp₂⟩ := scCellCenter_cover ha (show 0 ≤ 2 * θ by positivity)
      (a, 0) (scCoordR n q, scCoordY t w q) hq₁' hq₂' J
    have hp₁' : |scCoordR n q - (scCellCenter a (2 * θ) (a, 0) J p).1| ≤ θ * scCellScale a J := by
      linarith only [hp₁]
    have hp₂' : |scCoordY t w q - (scCellCenter a (2 * θ) (a, 0) J p).2| ≤ θ * scCellScale a J := by
      linarith only [hp₂]
    obtain ⟨hs, hs', hy, hr, hk, hl₁, hl₂⟩ :=
      scCell_terminal_edge hn ht hw hwn ha hθ₁ J hJ hJ' p q hp₁' hp₂'
    obtain ⟨e, he⟩ := scCell_offset_exists (q - Z J p) hl₁ hl₂
    let i : ScCellTrial J := (Fin.snoc p (false, false), e)
    have hsrc : src J i = Z J p := by simp only [src, i, Fin.init_snoc]
    have hdst : dst J i = q := by
      simp only [dst, lt_irrefl, ite_false, hsrc, i, he]
      abel
    have hfit : intCapsEdgeFits n t w θ (scCellScale a J) (dst J i - src J i) (Y J i) := by
      simpa only [Y, lt_irrefl, ite_false, hdst, hsrc, i, Fin.init_snoc, intCapsEdgeFits] using
        And.intro hs (And.intro hs' (And.intro hy (And.intro hr hk)))
    have hh := hgood J i le_rfl hfit
    rw [hsrc, hdst] at hh
    have hl := (intCaps_cost_triangle μ t b o back ω 0 (Z J p) q).trans
      (add_le_add (hchain J le_rfl p) hh)
    rw [← Finset.sum_range_succ] at hl
    exact hbad.not_ge (hl.trans (hbudget J))
  exact (measure_mono hsub).trans (scCell_measure_trials P B v hB)

end FPPLattice
