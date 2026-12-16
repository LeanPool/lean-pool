/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorMove.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Explore.CopyCoupling
import LeanPool.FPPFluctuations.Lattice.CorChart.Geodesic
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.CorContact.Costs
import LeanPool.FPPFluctuations.Lattice.Exploration.Rule
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Predictable exploration in an integer corridor chart. Each requested destination
receives the old weight of its earliest requester (lattice.tex, Proposition `shift`). -/

public section

open MeasureTheory ProbabilityTheory Filter Set SimpleGraph
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP FPPFluctuations

attribute [local instance] explorationEdges_infinite

private theorem cor_exploration_strip_infinite {k N : ℤ} (hN : 2 ≤ N) :
    (corStripEdges k 0 N).Infinite := by
  let e (j : ℤ) : Edge 1 := ⟨s(corVtx k 0 j, corVtx k 1 j), by
    change (latticeGraph 1).Adj (corVtx k 0 j) (corVtx k 1 j)
    apply cor_adj_iff.mpr
    left
    simp only [corVtx_fst, corVtx_height, and_true]
    rw [show 1 - k * j - (0 - k * j) = 1 by ring, abs_one]⟩
  apply Set.infinite_of_injective_forall_mem (f := e)
  · intro j i h
    have hs : s(corVtx k 0 j, corVtx k 1 j) = s(corVtx k 0 i, corVtx k 1 i) :=
      congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hs with ⟨hj, _⟩ | ⟨hj, _⟩
    · simpa only [corVtx_height] using congrArg (fun z : Vertex 1 => z.2 0) hj
    · have hcol := congrArg (corColumn k) hj
      simp only [corColumn_corVtx] at hcol
      omega
  · intro j
    refine ⟨fun x hx => ?_, ?_⟩
    · change x ∈ s(corVtx k 0 j, corVtx k 1 j) at hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
        simp only [corInStrip, corColumn_corVtx] <;> omega
    · rintro ⟨l, _, hl⟩
      have h₀ := hl _ (Sym2.mem_mk_left (corVtx k 0 j) (corVtx k 1 j))
      have h₁ := hl _ (Sym2.mem_mk_right (corVtx k 0 j) (corVtx k 1 j))
      simp only [corColumn_corVtx] at h₀ h₁
      omega

private theorem cor_exploration_known_or_prefix {A D : Set (Edge 1)} (ω : Config 1)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) (hp : corWalkIn A p) :
    corWalkIn D p ∨
      ∃ (x : Vertex 1) (e : Edge 1), e ∈ A ∧ e ∉ D ∧ x ∈ (e : Sym2 (Vertex 1)) ∧
        ∃ q : (latticeGraph 1).Walk u x, corWalkIn A q ∧ corWalkIn D q ∧
          walkCost ω q ≤ walkCost ω p := by
  induction p with
  | nil => exact Or.inl (corWalkIn.nil _ _)
  | @cons u w v h p ih =>
    let d : (latticeGraph 1).Dart := ⟨(u, w), h⟩
    let e : Edge 1 := ⟨d.edge, d.edge_mem⟩
    have hc : (p.cons h).darts = d :: p.darts := rfl
    have he := hp d (hc ▸ List.mem_cons_self)
    have htail : corWalkIn A p := fun d' hd => hp d' (hc ▸ List.mem_cons_of_mem _ hd)
    by_cases hd : e ∈ D
    · rcases ih htail with hknown | ⟨x, e', he', hf, hx, q, hq, hqr, hcost⟩
      · refine Or.inl fun d' hd' => ?_
        rw [hc, List.mem_cons] at hd'
        rcases hd' with rfl | hd'
        · exact hd
        · exact hknown _ hd'
      · refine Or.inr ⟨x, e', he', hf, hx, q.cons h, ?_, ?_, ?_⟩
        · intro d' hd'
          rw [Walk.darts_cons, List.mem_cons] at hd'
          rcases hd' with rfl | hd'
          · exact he
          · exact hq _ hd'
        · intro d' hd'
          rw [Walk.darts_cons, List.mem_cons] at hd'
          rcases hd' with rfl | hd'
          · exact hd
          · exact hqr _ hd'
        · simpa only [walkCost_cons, add_le_add_iff_left] using hcost
    · exact Or.inr ⟨u, e, he, hd, Sym2.mem_mk_left _ _, .nil,
        corWalkIn.nil _ _, corWalkIn.nil _ _, zero_le⟩

/-- Score a family at an edge using only walks through the already-read set. -/
private noncomputable def chartFrontierTime (k N : ℤ) (D : Set (Edge 1)) (ω : Config 1)
    (I : Finset ℤ) (g : ℤ → ℝ) (c : ℝ) (e : Edge 1) : EReal :=
  ⨅ (_ : e ∈ corStripEdges k 0 N) (x : Vertex 1) (_ : x ∈ (e : Sym2 (Vertex 1)))
    (i : ℤ) (_ : i ∈ I) (p : (latticeGraph 1).Walk (corVtx k 0 i) x)
    (_ : corWalkIn (corStripEdges k 0 N) p ∧ corWalkIn D p),
      (((g i + c) + (walkCost ω p : ℝ) : ℝ) : EReal)

private theorem chartFrontierTime_le_walk {k N : ℤ} {D : Set (Edge 1)} (ω : Config 1)
    {I : Finset ℤ} (g : ℤ → ℝ) (c : ℝ) {e : Edge 1} (he : e ∈ corStripEdges k 0 N)
    {i : ℤ} {x : Vertex 1} (hi : i ∈ I) (hx : x ∈ (e : Sym2 (Vertex 1)))
    (p : (latticeGraph 1).Walk (corVtx k 0 i) x)
    (hp : corWalkIn (corStripEdges k 0 N) p) (hD : corWalkIn D p) :
    chartFrontierTime k N D ω I g c e ≤ (((g i + c) + (walkCost ω p : ℝ) : ℝ) : EReal) :=
  (iInf_le _ he).trans ((iInf₂_le x hx).trans ((iInf₂_le i hi).trans (iInf₂_le p ⟨hp, hD⟩)))

private theorem le_chartFrontierTime {k N : ℤ} {D : Set (Edge 1)} (ω : Config 1)
    {I : Finset ℤ} (g : ℤ → ℝ) (c : ℝ) {e : Edge 1} {t : EReal}
    (ht : e ∈ corStripEdges k 0 N → ∀ x ∈ (e : Sym2 (Vertex 1)),
      t ≤ corArrival k N (↑I) g c ω x) :
    t ≤ chartFrontierTime k N D ω I g c e := by
  refine le_iInf fun he => le_iInf₂ fun x hx => le_iInf₂ fun i hi => le_iInf₂ fun p hp => ?_
  rw [EReal.coe_add, ← EReal.coe_nnreal_eq_coe_real]
  exact (ht he x hx).trans ((corArrival_le_offer k N ω g c hi x).trans
    (add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (corTimeIn_le_walkCost ω hp.1)) _))

private theorem chartFrontierTime_congr {k N : ℤ} {D : Set (Edge 1)} {ω ξ : Config 1}
    (hω : ∀ e ∈ D, ω e = ξ e) (I : Finset ℤ) (g : ℤ → ℝ) (c : ℝ) (e : Edge 1) :
    chartFrontierTime k N D ω I g c e = chartFrontierTime k N D ξ I g c e := by
  unfold chartFrontierTime
  refine iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ =>
    iInf_congr fun _ => iInf_congr fun p => iInf_congr fun hp => ?_
  rw [walkCost_congr _ p (fun e' he' => ?_)]
  obtain ⟨d, hd, hde⟩ := List.mem_map.mp he'
  have hh : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e' := Subtype.ext hde
  exact hω e' (hh ▸ hp.2 d hd)

private theorem measurable_chartFrontierTime (k N : ℤ) (D : Set (Edge 1))
    (I : Finset ℤ) (g : ℤ → ℝ) (c : ℝ) (e : Edge 1) :
    Measurable fun ω => chartFrontierTime k N D ω I g c e := by
  unfold chartFrontierTime
  exact Measurable.iInf fun _ => Measurable.iInf fun _ => Measurable.iInf fun _ =>
    Measurable.iInf fun i => Measurable.iInf fun _ => Measurable.iInf fun p =>
    Measurable.iInf fun _ =>
      (measurable_const.add (measurable_walkCost p).coe_nnreal_real :
        Measurable fun ω => (g i + c) + (walkCost ω p : ℝ)).coe_real_ereal

private theorem measurable_chartExplorationFill {n : ℕ} (prev : Fin n → Edge 1) :
    Measurable (latticeExplorationFill prev) := by
  classical
  apply measurable_pi_iff.mpr
  intro e
  let I := Finset.univ.filter fun j => prev j = e
  change Measurable (fun v : Fin n → ℝ≥0 => if h : I.Nonempty then v (I.min' h) else 0)
  by_cases h : I.Nonempty
  · simpa only [dite_eq_left h] using (measurable_pi_apply (I.min' h) :
      Measurable fun v : Fin n → ℝ≥0 => v (I.min' h))
  · simpa only [dite_eq_right h] using (measurable_const : Measurable fun _ : Fin n → ℝ≥0 =>
    (0 : ℝ≥0))

section Exploration

variable (k N : ℤ) (S T : Finset ℤ) (G H : ℤ → ℝ) (c : ℝ)

private noncomputable def chartFrontier (D : Set (Edge 1)) (ω : Config 1) (e : Edge 1) :
    Bool → EReal
  | true => chartFrontierTime k N D ω S G 0 e
  | false => chartFrontierTime k N D ω T H c e

private noncomputable def chartScores : Shift.ExplorationScores (Edge 1) ℝ≥0 :=
  fun _ prev v p => explorationScoreOfTime
    (chartFrontier k N S T G H c (range prev) (latticeExplorationFill prev v) p.1 p.2)

private noncomputable def chartStep : (n : ℕ) → (Fin n → ℝ≥0) → Edge 1 × Bool :=
  Shift.explorationStep latticeExplorationRank latticeExplorationRank_injective (chartScores k N S
    T G H c)

private theorem measurableSet_chartStep (n : ℕ) (p : Edge 1 × Bool) :
    MeasurableSet {v | chartStep k N S T G H c n v = p} := by
  apply Shift.explorationStep_measurableSet
  rintro n prev ⟨e, l⟩
  cases l
  · exact measurable_explorationScoreOfTime.comp
      ((measurable_chartFrontierTime k N (range prev) T H c e).comp
        (measurable_chartExplorationFill prev))
  · exact measurable_explorationScoreOfTime.comp
      ((measurable_chartFrontierTime k N (range prev) S G 0 e).comp
        (measurable_chartExplorationFill prev))

private noncomputable def chartSelection (σ : ℤ) (n : ℕ) (v : Fin n → ℝ≥0) : Edge 1 × Edge 1 :=
  let p := chartStep k N S T G H c n v
  (p.1, corShiftDest k σ p.2 p.1)

private theorem measurableSet_chartSelection (σ : ℤ) (n : ℕ) (p : Edge 1 × Edge 1) :
    MeasurableSet {v | chartSelection k N S T G H c σ n v = p} := by
  have he : {v | chartSelection k N S T G H c σ n v = p} =
      ⋃ q : Edge 1 × Bool, {v | chartStep k N S T G H c n v = q} ∩
        {v | (q.1, corShiftDest k σ q.2 q.1) = p} := by
    ext v
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, hq, hp⟩ => by simpa only [chartSelection, hq] using hp⟩
  rw [he]
  exact MeasurableSet.iUnion fun q =>
    (measurableSet_chartStep k N S T G H c n q).inter (MeasurableSet.const _)

private theorem chartSelection_fresh (σ : ℤ) (n : ℕ) (v : Fin n → ℝ≥0) (j : Fin n) :
    (chartSelection k N S T G H c σ n v).1 ≠
      (chartSelection k N S T G H c σ j (fun i => v (Fin.castLE (le_of_lt j.isLt) i))).1 := by
  intro h
  exact Shift.explorationStep_fresh latticeExplorationRank latticeExplorationRank_injective
    (chartScores k N S T G H c) n v ⟨j, h.symm⟩

private noncomputable def chartFamilyArrival (ω : Config 1) (x : Vertex 1) : Bool → EReal
  | true => corArrival k N (↑S) G 0 ω x
  | false => corArrival k N (↑T) H c ω x

local notation "arrival" => corArrivalMin k N (S : Set ℤ) (T : Set ℤ) G H c
local notation "family" => chartFamilyArrival k N S T G H c
local notation "frontier" => chartFrontier k N S T G H c

private theorem chartArrival_le_family (ω : Config 1) (x : Vertex 1) (l : Bool) :
    arrival ω x ≤ family ω x l := by
  cases l
  · exact min_le_right _ _
  · exact min_le_left _ _

private theorem le_chartFrontier (D : Set (Edge 1)) (ω : Config 1) (e : Edge 1) (l : Bool)
    {t : EReal} (ht : e ∈ corStripEdges k 0 N → ∀ x ∈ (e : Sym2 (Vertex 1)),
      t ≤ family ω x l) :
    t ≤ frontier D ω e l := by
  cases l
  · exact le_chartFrontierTime ω H c ht
  · exact le_chartFrontierTime ω G 0 ht

private theorem chartFrontier_congr {D : Set (Edge 1)} {ω ξ : Config 1}
    (hω : ∀ e ∈ D, ω e = ξ e) (e : Edge 1) (l : Bool) :
    frontier D ω e l = frontier D ξ e l := by
  cases l
  · exact chartFrontierTime_congr hω T H c e
  · exact chartFrontierTime_congr hω S G 0 e

private def chartUnreadVertices (D : Set (Edge 1)) : Set (Vertex 1) :=
  {x | ∃ e ∈ corStripEdges k 0 N, e ∉ D ∧ x ∈ (e : Sym2 (Vertex 1))}

private theorem chart_exists_frontier_le_arrival (ω : Config 1)
    (hgeo : ∀ u v : Vertex 1, corTime k 0 N ω u v < ⊤ →
      ∃ p : (latticeGraph 1).Walk u v, corWalkIn (corStripEdges k 0 N) p ∧
        (walkCost ω p : ℝ≥0∞) = corTime k 0 N ω u v)
    (D : Set (Edge 1)) {x : Vertex 1} (hx : x ∈ chartUnreadVertices k N D)
    {l : Bool} (hl : family ω x l = arrival ω x) (htop : arrival ω x < ⊤) :
    ∃ (e : Edge 1), e ∉ D ∧ frontier D ω e l ≤ arrival ω x := by
  obtain ⟨e, he, heD, hx⟩ := hx
  have hcase (I : Finset ℤ) (g : ℤ → ℝ) (b : ℝ)
      (heq : corArrival k N (↑I) g b ω x = arrival ω x) :
      ∃ f ∉ D, chartFrontierTime k N D ω I g b f ≤ arrival ω x := by
    obtain ⟨i, hi, hlt, hcost⟩ :=
      exists_corArrival_eq_offer_of_lt_top k N ω (I := I) g b x (heq ▸ htop)
    obtain ⟨p, hp, hpCost⟩ := hgeo _ _ hlt
    rw [← hpCost, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add] at hcost
    rcases cor_exploration_known_or_prefix ω p hp with hD | ⟨y, f, hf, hfD, hy, q, hq, hknown, hle⟩
    · exact ⟨e, heD, (chartFrontierTime_le_walk ω g b he hi hx p hp hD).trans_eq
        (hcost.symm.trans heq)⟩
    · refine ⟨f, hfD, (chartFrontierTime_le_walk ω g b hf hi hy q hq hknown).trans ?_⟩
      rw [← heq, hcost, EReal.coe_le_coe_iff]
      exact add_le_add_right (NNReal.coe_le_coe.mpr hle) _
  cases l
  · exact hcase T H c hl
  · exact hcase S G 0 hl

private theorem chart_family_ball_finite {k N : ℤ} (ω : Config 1)
    (hball : ∀ (u : Vertex 1) (s : ℝ), {v | (passageTime ω u v : ℝ) ≤ s}.Finite)
    (hgeo : ∀ u v : Vertex 1, corTime k 0 N ω u v < ⊤ →
      ∃ p : (latticeGraph 1).Walk u v, corWalkIn (corStripEdges k 0 N) p ∧
        (walkCost ω p : ℝ≥0∞) = corTime k 0 N ω u v)
    (I : Finset ℤ) (g : ℤ → ℝ) (b t : ℝ) :
    {x | corArrival k N (↑I) g b ω x ≤ (t : EReal)}.Finite := by
  refine (I.finite_toSet.biUnion fun i _ => hball (corVtx k 0 i) (t - (g i + b))).subset ?_
  intro x hx
  have hle : corArrival k N (↑I) g b ω x ≤ (t : EReal) := hx
  obtain ⟨i, hi, hlt, hcost⟩ :=
    exists_corArrival_eq_offer_of_lt_top k N ω (I := I) g b x (hle.trans_lt (EReal.coe_lt_top _))
  obtain ⟨p, _, hp⟩ := hgeo _ _ hlt
  rw [hcost, ← hp, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  have hpass : (passageTime ω (corVtx k 0 i) x : ℝ) ≤ (walkCost ω p : ℝ) :=
    NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω p)
  exact mem_biUnion hi (by
    change (passageTime ω (corVtx k 0 i) x : ℝ) ≤ t - (g i + b)
    linarith only [hle, hpass])

/-- The first unread edge of a minimizing walk gives a tentative score at most the
least true arrival among unread endpoints. The reverse bound holds for every score. -/
private theorem chart_frontier_minimum (hN : 2 ≤ N) (ω : Config 1)
    (hgeo : ∀ u v : Vertex 1, corTime k 0 N ω u v < ⊤ →
      ∃ p : (latticeGraph 1).Walk u v, corWalkIn (corStripEdges k 0 N) p ∧
        (walkCost ω p : ℝ≥0∞) = corTime k 0 N ω u v)
    (htie : ∀ x y : Vertex 1, corInStrip k 0 N x → corInStrip k 0 N y →
      family ω x true ≠ family ω y false)
    (hball : ∀ t : ℝ, {x | arrival ω x ≤ (t : EReal)}.Finite)
    {D : Set (Edge 1)} (hD : D.Finite) :
    ∃ t : EReal, (∃ (f : Edge 1) (l : Bool), f ∉ D ∧ frontier D ω f l = t) ∧
      (∀ (f : Edge 1) (l : Bool), f ∉ D → t ≤ frontier D ω f l) ∧
      (∀ y ∈ chartUnreadVertices k N D, t ≤ arrival ω y) ∧
      ∀ (f : Edge 1) (l : Bool), f ∉ D → frontier D ω f l ≤ t →
        f ∈ corStripEdges k 0 N ∧ corFirstFamilyEdge k N S T G H c ω f = l ∧
        ∃ y ∈ (f : Sym2 (Vertex 1)), arrival ω y = t := by
  classical
  have htop (x : Vertex 1) (hx : x ∈ chartUnreadVertices k N D) : arrival ω x < ⊤ := by
    obtain ⟨e, he, _, hx⟩ := hx
    rcases lt_or_gt_of_ne (htie x x (he.1 x hx) (he.1 x hx)) with h | h
    · exact (min_le_left _ _).trans_lt (h.trans_le le_top)
    · exact (min_le_right _ _).trans_lt (h.trans_le le_top)
  obtain ⟨e, he, heD⟩ := (cor_exploration_strip_infinite (k := k) hN).exists_notMem_finite hD
  obtain ⟨x, hx⟩ : ∃ x : Vertex 1, x ∈ (e : Sym2 (Vertex 1)) :=
    (e : Sym2 (Vertex 1)).inductionOn fun u v => ⟨u, Sym2.mem_mk_left u v⟩
  have hxD : x ∈ chartUnreadVertices k N D := ⟨e, he, heD, hx⟩
  let r := (arrival ω x).toReal
  have hxle : arrival ω x ≤ (r : EReal) := EReal.le_coe_toReal (htop x hxD).ne
  obtain ⟨z, hz, hzmin⟩ := Set.exists_min_image _ (arrival ω)
    ((hball r).subset (fun _ hy => hy.2) :
      {y ∈ chartUnreadVertices k N D | arrival ω y ≤ (r : EReal)}.Finite) ⟨x, hxD, hxle⟩
  let t := arrival ω z
  have hmin (y : Vertex 1) (hy : y ∈ chartUnreadVertices k N D) : t ≤ arrival ω y := by
    by_cases h : arrival ω y ≤ (r : EReal)
    · exact hzmin y ⟨hy, h⟩
    · exact hz.2.trans (le_of_not_ge h)
  have hlower (f : Edge 1) (l : Bool) (hfD : f ∉ D) : t ≤ frontier D ω f l :=
    le_chartFrontier k N S T G H c D ω f l fun hf y hy =>
      (hmin y ⟨f, hf, hfD, hy⟩).trans (chartArrival_le_family k N S T G H c ω y l)
  have hl : ∃ l, family ω z l = t := by
    rcases le_total (family ω z true) (family ω z false) with h | h
    · exact ⟨true, (min_eq_left h).symm⟩
    · exact ⟨false, (min_eq_right h).symm⟩
  obtain ⟨l, hl⟩ := hl
  obtain ⟨f, hfD, hf⟩ :=
    chart_exists_frontier_le_arrival k N S T G H c ω hgeo D hz.1 hl (htop z hz.1)
  refine ⟨t, ⟨f, l, hfD, le_antisymm hf (hlower f l hfD)⟩, hlower, hmin, ?_⟩
  intro g j hgD hscore
  have hg : g ∈ corStripEdges k 0 N := by
    by_contra hn
    have h := le_chartFrontier k N S T G H c D ω g j (t := ⊤) fun hg => (hn hg).elim
    exact (htop z hz.1).not_ge (h.trans hscore)
  let A := fun y => family ω y j
  have hpair : ∀ s : Sym2 (Vertex 1), ∃ y ∈ s, ∀ w ∈ s, A y ≤ A w := by
    intro s
    induction s using Sym2.inductionOn with
    | _ u v =>
      rcases le_total (A u) (A v) with h | h
      · exact ⟨u, Sym2.mem_mk_left _ _, fun w hw =>
          (Sym2.mem_iff.mp hw).elim (fun h' => h' ▸ le_rfl) (fun h' => h' ▸ h)⟩
      · exact ⟨v, Sym2.mem_mk_right _ _, fun w hw =>
          (Sym2.mem_iff.mp hw).elim (fun h' => h' ▸ h) (fun h' => h' ▸ le_rfl)⟩
  obtain ⟨y, hy, hymin⟩ := hpair g
  have hw : A y ≤ t :=
    (le_chartFrontier k N S T G H c D ω g j (fun _ => hymin)).trans hscore
  have hyge := hmin y ⟨g, hg, hgD, hy⟩
  have hyEq := le_antisymm ((chartArrival_le_family k N S T G H c ω y j).trans hw) hyge
  have hjEq := le_antisymm hw (hyge.trans (chartArrival_le_family k N S T G H c ω y j))
  refine ⟨hg, ?_, y, hy, hyEq⟩
  unfold corFirstFamilyEdge
  cases j
  · apply decide_eq_false
    rintro ⟨w, hw, hwA, hwmin⟩
    have ht' : arrival ω w = t := le_antisymm
      ((hwmin y hy).trans hyEq.le) (hmin w ⟨g, hg, hgD, hw⟩)
    have hAw : family ω w true = t := (min_eq_left hwA.le).symm.trans ht'
    exact htie w y (hg.1 w hw) (hg.1 y hy) (hAw.trans hjEq.symm)
  · apply decide_eq_true
    have hB := hyge.trans (chartArrival_le_family k N S T G H c ω y false)
    refine ⟨y, hy, lt_of_le_of_ne (hjEq.trans_le hB) (htie y y (hg.1 y hy) (hg.1 y hy)), ?_⟩
    intro w hw
    exact hyEq.le.trans (hmin w ⟨g, hg, hgD, hw⟩)

private theorem chart_step_realized (hN : 2 ≤ N) (ω : Config 1)
    (hgeo : ∀ u v : Vertex 1, corTime k 0 N ω u v < ⊤ →
      ∃ p : (latticeGraph 1).Walk u v, corWalkIn (corStripEdges k 0 N) p ∧
        (walkCost ω p : ℝ≥0∞) = corTime k 0 N ω u v)
    (htie : ∀ x y : Vertex 1, corInStrip k 0 N x → corInStrip k 0 N y →
      family ω x true ≠ family ω y false)
    (hball : ∀ t : ℝ, {x | arrival ω x ≤ (t : EReal)}.Finite)
    (R : Explore.ReadingRule (Edge 1) ℝ≥0)
    (hR : ∀ n v, R.next n v = (chartStep k N S T G H c n v).1) (n : ℕ) :
    let p := chartStep k N S T G H c n (Explore.readPrefix R ω n)
    p.1 ∈ corStripEdges k 0 N ∧ corFirstFamilyEdge k N S T G H c ω p.1 = p.2 ∧
      ∃ y ∈ (p.1 : Sym2 (Vertex 1)),
        ∀ x ∈ chartUnreadVertices k N (range fun j : Fin n => Explore.readIndex R ω j),
          arrival ω y ≤ arrival ω x := by
  let v := Explore.readPrefix R ω n
  let scores := chartScores k N S T G H c
  let prev :=
    Shift.explorationPrev latticeExplorationRank latticeExplorationRank_injective scores n v
  have heq : prev = fun j : Fin n => Explore.readIndex R ω j := by
    funext j
    exact (hR j (Explore.readPrefix R ω j)).symm
  have hv : v = fun j => ω (prev j) := by
    rw [heq]
    exact Shift.exploration_readPrefix_eq R ω n
  have hfill (e : Edge 1) (he : e ∈ range prev) : latticeExplorationFill prev v e = ω e := by
    rw [hv]
    exact latticeExplorationFill_eq prev ω he
  let score := scores n prev v
  have hscore (f : Edge 1) (l : Bool) :
      score (f, l) = explorationScoreOfTime (frontier (range prev) ω f l) := by
    change explorationScoreOfTime (frontier (range prev) (latticeExplorationFill prev v) f l) = _
    rw [chartFrontier_congr k N S T G H c hfill]
  obtain ⟨t, ⟨f, l, hf, he⟩, hmin, hle, hcorrect⟩ :=
    chart_frontier_minimum k N S T G H c hN ω hgeo htie hball (finite_range prev)
  let p := chartStep k N S T G H c n v
  have hpick :
      Shift.explorationIsPick latticeExplorationRank (fun q => q.1 ∉ range prev) score p := by
    unfold p chartStep
    rw [Shift.explorationStep_eq]
    exact Shift.explorationPick_spec latticeExplorationRank latticeExplorationRank_injective
      (fun q => q.1 ∉ range prev) (Shift.exploration_exists_fresh prev) score
  have hex : ∃ q : Edge 1 × Bool, q.1 ∉ range prev ∧
      ∀ q', q'.1 ∉ range prev → score q ≤ score q' := by
    refine ⟨(f, l), hf, ?_⟩
    rintro ⟨g, j⟩ hg
    rw [hscore f l, hscore g j, he]
    exact explorationScoreOfTime_strictMono.monotone (hmin g j hg)
  have hbest : score p ≤ score (f, l) := by
    rcases hpick.2 with hm | hn
    · exact hm.1 _ hf
    · exact (hn.1 hex).elim
  have hbest' : frontier (range prev) ω p.1 p.2 ≤ t := by
    cases hp : p with
    | mk g j =>
      rw [hp, hscore g j, hscore f l, he] at hbest
      exact explorationScoreOfTime_strictMono.le_iff_le.mp hbest
  obtain ⟨hp, hl, y, hy, hyt⟩ := hcorrect p.1 p.2 hpick.1 hbest'
  refine ⟨hp, hl, y, hy, fun x hx => ?_⟩
  rw [hyt]
  exact hle x (heq ▸ hx)

private theorem chart_exploration_exhausts (ω : Config 1)
    (hball : ∀ t : ℝ, {x | arrival ω x ≤ (t : EReal)}.Finite)
    (R : Explore.ReadingRule (Edge 1) ℝ≥0)
    (hrun : ∀ n, ∃ y ∈ (Explore.readIndex R ω n).val,
      ∀ x ∈ chartUnreadVertices k N (range fun j : Fin n => Explore.readIndex R ω j),
        arrival ω y ≤ arrival ω x)
    {e : Edge 1} (he : e ∈ corStripEdges k 0 N)
    (htie : ∀ x : Vertex 1, corInStrip k 0 N x → family ω x true ≠ family ω x false) :
    ∃ n, Explore.readIndex R ω n = e := by
  by_contra! h
  obtain ⟨x, hx⟩ : ∃ x : Vertex 1, x ∈ (e : Sym2 (Vertex 1)) :=
    (e : Sym2 (Vertex 1)).inductionOn fun u v => ⟨u, Sym2.mem_mk_left u v⟩
  have htop : arrival ω x < ⊤ := by
    rcases lt_or_gt_of_ne (htie x (he.1 x hx)) with hlt | hlt
    · exact (min_le_left _ _).trans_lt (hlt.trans_le le_top)
    · exact (min_le_right _ _).trans_lt (hlt.trans_le le_top)
  let t := (arrival ω x).toReal
  let V := {y | arrival ω y ≤ (t : EReal)}
  have hsub : range (Explore.readIndex R ω) ⊆ {f | ∃ y ∈ V, y ∈ (f : Sym2 (Vertex 1))} := by
    rintro f ⟨n, rfl⟩
    obtain ⟨y, hy, hle⟩ := hrun n
    have he' : e ∉ range (fun j : Fin n => Explore.readIndex R ω j) :=
      fun ⟨j, hj⟩ => h j hj
    exact ⟨y, (hle x ⟨e, he, he', hx⟩).trans (EReal.le_coe_toReal htop.ne), hy⟩
  have hinj : Function.Injective (Explore.readIndex R ω) := by
    intro n m hnm
    rcases lt_trichotomy n m with hlt | hEq | hgt
    · exact (Explore.readIndex_ne_of_lt R ω hlt hnm.symm).elim
    · exact hEq
    · exact (Explore.readIndex_ne_of_lt R ω hgt hnm).elim
  exact (Set.infinite_range_of_injective hinj) ((exploration_finite_incident_edges (hball t)).subset
  hsub)

end Exploration

/-- Every requested destination takes the old weight of the first edge requesting it. -/
theorem exists_cor_shift_donor_coupling (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
    [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (k N σ : ℤ) (_hk : |k| ≤ 1) (hN : 2 ≤ N) (_hσ : |σ| = 1)
    (S T : Finset ℤ) (G H : ℤ → ℝ) (c : ℝ) :
    ∃ Q : Measure (Config 1 × Config 1),
      Measure.map Prod.fst Q = P ∧ Measure.map Prod.snd Q = P ∧
      ∀ᵐ ω ∂Q,
        (∀ x y : Vertex 1, corInStrip k 0 N x → corInStrip k 0 N y →
          corArrival k N (↑S) G 0 ω.1 x ≠ corArrival k N (↑T) H c ω.1 y) →
        ∀ e ∈ corStripEdges k 0 N, ∃ e' ∈ corStripEdges k 0 N,
          let dst := fun d => corShiftDest k σ (corFirstFamilyEdge k N S T G H c ω.1 d) d
          dst e' = dst e ∧ ω.2 (dst e) = ω.1 e' := by
  classical
  let sel := chartSelection k N S T G H c σ
  have hm := measurableSet_chartSelection k N S T G H c σ
  have hf := chartSelection_fresh k N S T G H c σ
  let R := Explore.oldRule sel hm hf
  have hR (n : ℕ) (v : Fin n → ℝ≥0) :
      R.next n v = (chartStep k N S T G H c n v).1 := rfl
  obtain ⟨Q, hfst, hsnd, hcopy⟩ := Explore.exists_copy_coupling F sel hm hf
  rw [← IsIIDWeights.eq_infinitePi hP] at hfst hsnd
  refine ⟨Q, hfst, hsnd, ?_⟩
  have hgood := ae_cor_cost_ball_finite_and_timeIn_attained F
    hzero P hP
  rw [← hfst] at hgood
  filter_upwards [hcopy, ae_of_ae_map measurable_fst.aemeasurable hgood] with q hq hω htie e he
  have hgeo (u v : Vertex 1) (ht : corTime k 0 N q.1 u v < ⊤) :
      ∃ p : (latticeGraph 1).Walk u v, corWalkIn (corStripEdges k 0 N) p ∧
        (walkCost q.1 p : ℝ≥0∞) = corTime k 0 N q.1 u v := by
    obtain ⟨p, _, hp, hcost⟩ := hω.2 (corStripEdges k 0 N) u v ht
    exact ⟨p, hp, hcost⟩
  have hball (t : ℝ) : {x | corArrivalMin k N (↑S) (↑T) G H c q.1 x ≤ (t : EReal)}.Finite := by
    rw [show {x | corArrivalMin k N (↑S) (↑T) G H c q.1 x ≤ (t : EReal)} =
        {x | corArrival k N (↑S) G 0 q.1 x ≤ (t : EReal)} ∪
          {x | corArrival k N (↑T) H c q.1 x ≤ (t : EReal)} by
      ext x
      change min (corArrival k N (↑S) G 0 q.1 x) (corArrival k N (↑T) H c q.1 x) ≤
        (t : EReal) ↔ _
      exact min_le_iff]
    exact (chart_family_ball_finite q.1 hω.1 hgeo S G 0 t).union
      (chart_family_ball_finite q.1 hω.1 hgeo T H c t)
  have hrun (n : ℕ) := chart_step_realized k N S T G H c hN q.1 hgeo htie hball R hR n
  let src := Explore.readIndex R q.1
  let dst (d : Edge 1) := corShiftDest k σ (corFirstFamilyEdge k N S T G H c q.1 d) d
  let req (n : ℕ) := (sel n (Explore.readPrefix R q.1 n)).2
  have hdest (n : ℕ) : req n = dst (src n) := by
    change corShiftDest k σ (chartStep k N S T G H c n (Explore.readPrefix R q.1 n)).2 (src n) = _
    have hl : corFirstFamilyEdge k N S T G H c q.1 (src n) =
        (chartStep k N S T G H c n (Explore.readPrefix R q.1 n)).2 := (hrun n).2.1
    rw [← hl]
  obtain ⟨n, hn⟩ := chart_exploration_exhausts k N S T G H c q.1 hball R
    (fun j => (hrun j).2.2) he (fun x hx => htie x x hx hx)
  -- The copy theorem gives equality at the first request for this destination.
  have hrequest : ∃ j, req j = req n := ⟨n, rfl⟩
  let j := Nat.find hrequest
  have hj : req j = req n := Nat.find_spec hrequest
  have hfirst (l : ℕ) (hl : l < j) : req l ≠ req j :=
    fun h => Nat.find_min hrequest hl (h.trans hj)
  have hweight : q.2 (req j) = q.1 (src j) := hq j hfirst
  have htarget : req n = dst e := (hdest n).trans (congrArg dst hn)
  refine ⟨src j, (hrun j).1, (hdest j).symm.trans (hj.trans htarget), ?_⟩
  exact (congrArg q.2 (hj.trans htarget).symm).trans hweight

end FPPLattice
