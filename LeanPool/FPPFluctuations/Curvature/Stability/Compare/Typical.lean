/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Witness
public import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Grid
import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Geometry
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.WalksAPI
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Tactic.Linarith

/-! The atypical event in pl:2737–2742 and the count of usable local substitutions. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph MeasureTheory Set
open scoped NNReal ENNReal BigOperators

/-- The parts whose first-hit displacement and reduced cost meet the typical bounds. -/
noncomputable def compareTypicalParts (μ : PtNorm 1) (t B : ℝ) (s m : ℕ) (cut : ℕ → ℤ)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) (ω : Config 1) : Finset ℕ :=
  (Finset.range m).filter fun j =>
    |lineOffset t 0 (π.getVert (firstHitIndex π (cut (j + 1))) -
        π.getVert (firstHitIndex π (cut j)))| ≤ B * scaleW μ (s / m : ℕ) t ∧
    -(B * scaleR μ (s / m : ℕ) t) ≤
      segmentCost ω π (firstHitIndex π (cut j)) (firstHitIndex π (cut (j + 1))) -
        tangentLine μ t (deriv (slopeCost μ) t)
          (π.getVert (firstHitIndex π (cut (j + 1))) - π.getVert (firstHitIndex π (cut j)))

/-- The bad event tested by k:typ, restricted to paths with edges in the chosen set. -/
def compareAtypicalEvent (μ : PtNorm 1) (t h B : ℝ) (s m : ℕ) (a : ℤ)
    (cut : ℕ → ℤ) (G : Set (Edge 1)) : Set (Config 1) :=
  {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), π.IsPath ∧
    IsStripWalk a (a + s) π ∧ (∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ G) ∧
    x.1 = a ∧ y.1 = a + s ∧
    |lineOffset t h x| ≤ (m : ℝ) ^ ((1 : ℝ) / 4) * scaleW μ s t ∧
    reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ (m : ℝ) ^ ((1 : ℝ) / 4) * scaleR μ s t ∧
    2 * (compareTypicalParts μ t B s m cut π ω).card < m}

private theorem compare_segmentCost_measurable {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) (i j : ℕ) :
    Measurable (fun ω : Config 1 => segmentCost ω π i j) := by
  unfold segmentCost
  generalize (π.darts.drop i).take (j - i) = darts
  induction darts with
  | nil => exact measurable_const
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (measurable_pi_apply (⟨d.edge, d.edge_mem⟩ : Edge 1)).coe_nnreal_real.add ih

private theorem compare_typicalParts_card_measurable (μ : PtNorm 1) (t B : ℝ) (s m : ℕ)
    (cut : ℕ → ℤ) {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) :
    Measurable (fun ω => (compareTypicalParts μ t B s m cut π ω).card) := by
  let I := Finset.range m
  let E (j : ℕ) : Set (Config 1) := {ω |
    |lineOffset t 0 (π.getVert (firstHitIndex π (cut (j + 1))) -
        π.getVert (firstHitIndex π (cut j)))| ≤ B * scaleW μ (s / m : ℕ) t ∧
    -(B * scaleR μ (s / m : ℕ) t) ≤
      segmentCost ω π (firstHitIndex π (cut j)) (firstHitIndex π (cut (j + 1))) -
        tangentLine μ t (deriv (slopeCost μ) t)
          (π.getVert (firstHitIndex π (cut (j + 1))) - π.getVert (firstHitIndex π (cut j)))}
  have hE (j : ℕ) : MeasurableSet (E j) :=
    (MeasurableSet.const _).inter (measurableSet_le measurable_const
      ((compare_segmentCost_measurable π _ _).sub_const _))
  have heq : (fun ω => (compareTypicalParts μ t B s m cut π ω).card) =
      fun ω => ∑ j ∈ I, (E j).indicator (fun _ => (1 : ℕ)) ω := by
    funext ω
    change (I.filter fun j => ω ∈ E j).card = _
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : ω ∈ E j <;> simp [hj]
  rw [heq]
  exact Finset.measurable_fun_sum I fun j _ => measurable_const.indicator (hE j)

theorem compare_atypical_measurable (μ : PtNorm 1) (t h B : ℝ) (s m : ℕ) (a : ℤ)
    (cut : ℕ → ℤ) (G : Set (Edge 1)) :
    MeasurableSet (compareAtypicalEvent μ t h B s m a cut G) := by
  unfold compareAtypicalEvent
  simp only [ofPred_exists]
  refine MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun π =>
    ?_
  simp only [← and_assoc]
  have hconst : MeasurableSet {ω : Config 1 | π.IsPath ∧ IsStripWalk a (a + s) π ∧
      (∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ G) ∧ x.1 = a ∧ y.1 = a + s ∧
      |lineOffset t h x| ≤ (m : ℝ) ^ ((1 : ℝ) / 4) * scaleW μ s t} := MeasurableSet.const _
  simp only [← and_assoc] at hconst
  have hc := measurableSet_le ((Infra.FPP.measurable_walkCost_real π).sub_const
    (tangentLine μ t (deriv (slopeCost μ) t) (y - x)))
    (measurable_const (a := (m : ℝ) ^ ((1 : ℝ) / 4) * scaleR μ s t))
  have hn := measurableSet_lt ((measurable_const (a := (2 : ℕ))).mul
    (compare_typicalParts_card_measurable μ t B s m cut π)) (measurable_const (a := m))
  exact (hconst.inter hc).inter hn

open scoped Classical in
theorem compare_count_parts {ι : Type} {src tgt : ι → Vertex 1}
    (wk : (k : ι) → (latticeGraph 1).Walk (src k) (tgt k))
    (avail : ι → Config 1 → Prop) (val : ι → Config 1 → ℝ) (U Z : Config 1 → ℝ)
    (μ : PtNorm 1) (t h R B L d : ℝ) (a : ℤ) (s m : ℕ) (cut : ℕ → ℤ)
    (hcut₀ : cut 0 = a) (hcutₘ : cut m = a + s) (hcut : ∀ j < m, cut j < cut (j + 1))
    (hs : 0 < s) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hW : 0 < scaleW μ (s / m : ℕ) t) (hγ : R ≤ (m : ℝ) ^ ((1 : ℝ) / 4))
    (hQ : 0 ≤ scaleR μ s t)
    (hTW : (L + 1) * scaleW μ (s / m : ℕ) t ≤ R * scaleW μ s t)
    {ω : Config 1}
    (hω : ω ∈ compareWitnessEvent wk avail val U Z μ t h R d a s)
    (hgood : ω ∉ compareAtypicalEvent μ t h B s m a cut (bandBox t h a s (2 * R * scaleW μ s t))) :
    (m : ℝ) / 2 ≤ (((compareGrid m (R * scaleW μ s t) (scaleW μ (s / m : ℕ) t) L).filter
      fun i : ℕ × ℤ => ω ∈ comparePartEvent wk avail val U Z μ t
        (h + (i.2 : ℝ) * scaleW μ (s / m : ℕ) t)
        B d (s / m) (cut i.1) (cut (i.1 + 1))).card : ℝ) := by
  obtain ⟨hn, k, hk, hv, x, y, p, π, r, hwk, hcross, hwidth, hcost⟩ := hω
  let W := scaleW μ (s / m : ℕ) t
  let T := R * scaleW μ s t
  let good := compareTypicalParts μ t B s m cut π ω
  let I := compareGrid m T W L
  let A (i : ℕ × ℤ) := comparePartEvent wk avail val U Z μ t
    (h + (i.2 : ℝ) * W) B d (s / m) (cut i.1) (cut (i.1 + 1))
  have hstrip := compare_bandCrossing_isStripWalk hs hcross
  have hedges : ∀ dd ∈ π.darts, (⟨dd.edge, dd.edge_mem⟩ : Edge 1) ∈ bandBox t h a s (2 * T) :=
    compare_walk_darts_mem_bandBox hstrip fun z hz => (hwidth z hz).trans (by
      have hh := abs_nonneg (lineOffset t h z)
      have ht' := hh.trans (hwidth z hz)
      dsimp only [T]
      linarith only [ht'])
  have hcount : m ≤ 2 * good.card := by
    apply le_of_not_gt
    intro hlt
    apply hgood
    exact ⟨x, y, π, hcross.1, hstrip, (by simpa only [T, mul_assoc] using hedges),
      hcross.2.1, hcross.2.2.1,
      (hwidth _ π.start_mem_support).trans
        (mul_le_mul_of_nonneg_right hγ (by unfold scaleW; positivity)),
      hcost.trans (mul_le_mul_of_nonneg_right hγ hQ), hlt⟩
  let u (j : ℕ) := π.getVert (firstHitIndex π (cut j))
  have hcovers (j : ℕ) (hj : j ∈ good) :
      ∃ k' : ℤ, (j, k') ∈ I ∧ ω ∈ A (j, k') := by
    have hj' := Finset.mem_filter.mp hj
    have hjm := Finset.mem_range.mp hj'.1
    have hdisp : |lineOffset t 0 (u (j + 1) - u j)| ≤ B * W := hj'.2.1
    obtain ⟨k', hki, hdist⟩ := compare_grid_covers hjm hW hL hTW (hwidth _ (π.getVert_mem_support
      _))
    have hx' : |lineOffset t (h + (k' : ℝ) * W) (u j)| ≤ W := by
      rwa [← compare_lineOffset_sub_center, add_sub_cancel_left]
    have hy' : |lineOffset t (h + (k' : ℝ) * W) (u (j + 1))| ≤ (B + 2) * W := by
      have hd' : |lineOffset t (h + (k' : ℝ) * W) (u (j + 1)) -
          lineOffset t (h + (k' : ℝ) * W) (u j)| ≤ B * W := by
        rwa [compare_lineOffset_sub_vertex]
      have hsum := (abs_add_le (lineOffset t (h + (k' : ℝ) * W) (u (j + 1)) -
        lineOffset t (h + (k' : ℝ) * W) (u j)) (lineOffset t (h + (k' : ℝ) * W) (u j))).trans
        (add_le_add hd' hx')
      rw [sub_add_cancel] at hsum
      linarith only [hsum, hW]
    have hmono : Monotone (fun k : Fin (m + 1) => cut k) :=
      (Fin.strictMono_iff_lt_succ.mpr fun k => hcut k k.isLt).monotone
    have hleft : x.1 ≤ cut j := by
      rw [hcross.2.1, ← hcut₀]
      exact hmono (Fin.zero_le (⟨j, by omega⟩ : Fin (m + 1)))
    have hright : cut (j + 1) ≤ y.1 := by
      rw [hcross.2.2.1, ← hcutₘ]
      exact hmono (Fin.le_last (⟨j + 1, by omega⟩ : Fin (m + 1)))
    refine ⟨k', hki, ?_⟩
    exact compare_partEvent_of_firstHit wk avail val U Z μ t _ B d _ k p π r hn hk hv hwk
      hleft (hcut j hjm) hright (hx'.trans (by nlinarith only [hW, hB])) hy' hj'.2.2
  choose k' hk' using fun j : good => hcovers j j.property
  have hcard : good.card ≤ (I.filter (fun i => ω ∈ A i)).card := by
    rw [← Finset.card_attach (s := good)]
    apply Finset.card_le_card_of_injOn (fun j : good => (j.val, k' j))
    · exact fun j _ => Finset.mem_filter.mpr (hk' j)
    · exact fun j _ j' _ he => Subtype.ext (congrArg Prod.fst he)
  have hc : (m : ℝ) ≤ (2 : ℝ) * good.card := by exact_mod_cast hcount
  have hc' : (good.card : ℝ) ≤ ((I.filter (fun i => ω ∈ A i)).card : ℝ) := by exact_mod_cast hcard
  linarith only [hc, hc']

end FPPCurvature
