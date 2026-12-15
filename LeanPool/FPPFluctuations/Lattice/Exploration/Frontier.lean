/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Exploration.Offers
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
A frontier consists of the still-unread strip edges. Its score for an edge and a source family
uses only strip walks made of already-read edges. The first unread dart of any strip walk
gives a frontier candidate with no larger cost.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

/-- All edges of a walk have already been read. -/
def ExplorationKnown (D : Set (Edge 1)) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) : Prop :=
  ∀ d ∈ p.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ D

theorem exploration_known_or_prefix {a b : ℤ} {D : Set (Edge 1)} (ω : Config 1)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) (hp : IsStripWalk a b p) :
    ExplorationKnown D p ∨
      ∃ (x : Vertex 1) (e : Edge 1), e ∈ stripEdgeSet a b ∧ e ∉ D ∧ x ∈ (e : Sym2 (Vertex 1)) ∧
        ∃ q : (latticeGraph 1).Walk u x, IsStripWalk a b q ∧ ExplorationKnown D q ∧
          walkCost ω q ≤ walkCost ω p := by
  induction p with
  | nil => exact Or.inl (fun _ hd => (List.not_mem_nil hd).elim)
  | @cons u w v h p ih =>
    let d : (latticeGraph 1).Dart := ⟨(u, w), h⟩
    let e : Edge 1 := ⟨d.edge, d.edge_mem⟩
    have hc : (p.cons h).darts = d :: p.darts := rfl
    have he := hp d (hc ▸ List.mem_cons_self)
    have htail : IsStripWalk a b p := fun d' hd => hp d' (hc ▸ List.mem_cons_of_mem _ hd)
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
        fun _ h' => (List.not_mem_nil h').elim, fun _ h' => (List.not_mem_nil h').elim, zero_le⟩

/-- The best offer from one family at either endpoint, using only already-read strip edges.
Edges outside the strip have infinite score. -/
noncomputable def explorationFrontierTime (a b : ℤ) (D : Set (Edge 1)) (ω : Config 1)
    (S : Finset (Vertex 1)) (o : Vertex 1 → ℝ) (e : Edge 1) : EReal :=
  ⨅ (_ : e ∈ stripEdgeSet a b) (x : Vertex 1) (_ : x ∈ (e : Sym2 (Vertex 1)))
    (s : Vertex 1) (_ : s ∈ S) (p : (latticeGraph 1).Walk s x)
    (_ : IsStripWalk a b p ∧ ExplorationKnown D p),
      ((o s + (walkCost ω p : ℝ) : ℝ) : EReal)

theorem explorationFrontierTime_le_walk {a b : ℤ} {D : Set (Edge 1)} (ω : Config 1)
    {S : Finset (Vertex 1)} (o : Vertex 1 → ℝ) {e : Edge 1} (he : e ∈ stripEdgeSet a b)
    {s x : Vertex 1} (hs : s ∈ S) (hx : x ∈ (e : Sym2 (Vertex 1)))
    (p : (latticeGraph 1).Walk s x) (hp : IsStripWalk a b p) (hD : ExplorationKnown D p) :
    explorationFrontierTime a b D ω S o e ≤ ((o s + (walkCost ω p : ℝ) : ℝ) : EReal) := by
  unfold explorationFrontierTime
  exact (iInf_le _ he).trans ((iInf₂_le x hx).trans ((iInf₂_le s hs).trans (iInf₂_le p ⟨hp, hD⟩)))

theorem explorationFrontierTime_congr {a b : ℤ} {D : Set (Edge 1)} {ω ω' : Config 1}
    (hω : ∀ e ∈ D, ω e = ω' e) (S : Finset (Vertex 1)) (o : Vertex 1 → ℝ) (e : Edge 1) :
    explorationFrontierTime a b D ω S o e = explorationFrontierTime a b D ω' S o e := by
  unfold explorationFrontierTime
  apply iInf_congr
  intro he
  apply iInf_congr
  intro x
  apply iInf_congr
  intro hx
  apply iInf_congr
  intro s
  apply iInf_congr
  intro hs
  apply iInf_congr
  intro p
  apply iInf_congr
  intro hp
  rw [walkCost_congr _ p (fun e' he' => ?_)]
  obtain ⟨d, hd, hde⟩ := List.mem_map.mp he'
  have hh : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e' := Subtype.ext hde
  exact hω e' (hh ▸ hp.2 d hd)

theorem measurable_explorationFrontierTime (a b : ℤ) (D : Set (Edge 1))
    (S : Finset (Vertex 1)) (o : Vertex 1 → ℝ) (e : Edge 1) :
    Measurable fun ω => explorationFrontierTime a b D ω S o e := by
  unfold explorationFrontierTime
  exact Measurable.iInf fun _ => Measurable.iInf fun _ => Measurable.iInf fun _ =>
    Measurable.iInf fun s => Measurable.iInf fun _ => Measurable.iInf fun p =>
    Measurable.iInf fun _ =>
      (measurable_const.add (measurable_walkCost p).coe_nnreal_real :
        Measurable fun ω => o s + (walkCost ω p : ℝ)).coe_real_ereal

/-- An order-preserving real representation of extended arrival times for exploration scores. -/
noncomputable def explorationScoreOfTime (t : EReal) : ℝ :=
  if t = ⊤ then Real.pi / 2 else if t = ⊥ then -(Real.pi / 2) else Real.arctan t.toReal

theorem explorationScoreOfTime_strictMono : StrictMono explorationScoreOfTime := by
  intro x y h
  induction x using EReal.rec <;> induction y using EReal.rec
  all_goals try exact (lt_irrefl _ h).elim
  all_goals try exact (not_lt_of_ge le_top h).elim
  all_goals try exact (not_lt_of_ge bot_le h).elim
  · simpa [explorationScoreOfTime] using Real.neg_pi_div_two_lt_arctan _
  · simpa [explorationScoreOfTime] using Real.neg_pi_div_two_lt_arctan 0 |>.trans
      (Real.arctan_lt_pi_div_two 0)
  · simpa only [explorationScoreOfTime, EReal.coe_ne_top, EReal.coe_ne_bot, ite_false,
      EReal.toReal_coe] using Real.arctan_strictMono (EReal.coe_lt_coe_iff.mp h)
  · simpa [explorationScoreOfTime] using Real.arctan_lt_pi_div_two _

theorem measurable_explorationScoreOfTime : Measurable explorationScoreOfTime := by
  unfold explorationScoreOfTime
  exact Measurable.ite (measurableSet_singleton _) measurable_const
    (Measurable.ite (measurableSet_singleton _) measurable_const
      (Real.continuous_arctan.measurable.comp measurable_ereal_toReal))

end FPPLattice
