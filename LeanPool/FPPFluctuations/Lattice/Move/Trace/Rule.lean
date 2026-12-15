/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Exploration.Defs
public import LeanPool.FPPFluctuations.Explore.Defs
import LeanPool.FPPFluctuations.Lattice.Exploration.Rule
import LeanPool.FPPFluctuations.Lattice.Move.Trace.Crossing
import LeanPool.FPPFluctuations.Lattice.Move.Trace.Known

/-! The strip trace applies the measurable minimum selection to the strip edge subtype. Its
histories supply the frontier weights, and its realized reads exhaust the strip. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance FPPFluctuations

variable {a b : ℤ}

private theorem stripTrace_infinite (hab : a + 2 ≤ b) : Infinite (stripEdgeSet a b) :=
  Set.infinite_coe_iff.mpr (stripEdgeSet_infinite hab)

private noncomputable def stripTrace_rank (p : stripEdgeSet a b × Bool) : ℕ :=
  latticeExplorationRank (p.1.val, p.2)

private theorem stripTrace_rank_injective : Function.Injective (stripTrace_rank (a := a) (b :=
  b)) := by
  intro p q h
  have he : (p.1.val, p.2) = (q.1.val, q.2) := latticeExplorationRank_injective h
  exact Prod.ext (Subtype.ext (congrArg (Prod.fst : Edge 1 × Bool → Edge 1) he))
    (congrArg (Prod.snd : Edge 1 × Bool → Bool) he)

private noncomputable def stripTrace_scores
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ) :
    Shift.ExplorationScores (stripEdgeSet a b) ℝ≥0 :=
  fun _ prev v p =>
    latticeExplorationScores a b S o _ (fun j => (prev j).val) v (p.1.val, p.2)

private theorem stripTrace_measurable_fill {k : ℕ} (prev : Fin k → Edge 1) :
    Measurable (latticeExplorationFill prev) := by
  classical
  refine measurable_pi_iff.mpr fun e => ?_
  let I := Finset.univ.filter fun j => prev j = e
  change Measurable (fun v : Fin k → ℝ≥0 => if h : I.Nonempty then v (I.min' h) else 0)
  by_cases h : I.Nonempty
  · simpa only [dite_eq_left h] using (measurable_pi_apply (I.min' h) :
      Measurable fun v : Fin k → ℝ≥0 => v (I.min' h))
  · simpa only [dite_eq_right h] using (measurable_const (a := (0 : ℝ≥0)))

private noncomputable def stripTrace_step (hab : a + 2 ≤ b)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ) :
    (k : ℕ) → (Fin k → ℝ≥0) → stripEdgeSet a b × Bool :=
  letI := stripTrace_infinite hab
  Shift.explorationStep stripTrace_rank stripTrace_rank_injective (stripTrace_scores S o)

private theorem stripTrace_measurableSet_step (hab : a + 2 ≤ b)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ) (k : ℕ)
    (p : stripEdgeSet a b × Bool) :
    MeasurableSet {v | stripTrace_step hab S o k v = p} := by
  let := stripTrace_infinite hab
  apply Shift.explorationStep_measurableSet
  intro _ prev q
  exact measurable_explorationScoreOfTime.comp
    ((measurable_explorationFrontierTime a b (range fun j => (prev j).val)
      (S q.2) (o q.2) q.1.val).comp (stripTrace_measurable_fill fun j => (prev j).val))

/-- The trace reads only strip edges and always chooses a fresh one. -/
noncomputable def stripTraceRule (hab : a + 2 ≤ b)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ) :
    Explore.ReadingRule (stripEdgeSet a b) ℝ≥0 where
  next k v := (stripTrace_step hab S o k v).1
  measurableSet_next k e := by
    have he : {v | (stripTrace_step hab S o k v).1 = e} =
        ⋃ l : Bool, {v | stripTrace_step hab S o k v = (e, l)} := by
      ext v
      simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun h => ⟨_, Prod.ext h rfl⟩, fun ⟨_, h⟩ => congrArg Prod.fst h⟩
    rw [he]
    exact MeasurableSet.iUnion fun l => stripTrace_measurableSet_step hab S o k (e, l)
  fresh k v j := by
    let := stripTrace_infinite hab
    intro h
    exact Shift.explorationStep_fresh stripTrace_rank stripTrace_rank_injective
      (stripTrace_scores S o) k v ⟨j, h.symm⟩

/-- The tentative winning family is a function of the weights read before this step. -/
noncomputable def stripTraceLabel (hab : a + 2 ≤ b)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ)
    (k : ℕ) (v : Fin k → ℝ≥0) : Bool :=
  (stripTrace_step hab S o k v).2

theorem measurable_stripTraceLabel (hab : a + 2 ≤ b)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ) (k : ℕ) :
    Measurable (stripTraceLabel hab S o k) :=
  Explore.measurable_countable_choice (stripTrace_step hab S o k)
    (fun p _ => p.2) (stripTrace_measurableSet_step hab S o k) (fun _ => measurable_const)

private theorem stripTrace_val_mem_range {k : ℕ} (prev : Fin k → stripEdgeSet a b)
    (e : stripEdgeSet a b) :
    e.val ∈ range (fun j => (prev j).val) ↔ e ∈ range prev :=
  ⟨fun ⟨j, hj⟩ => ⟨j, Subtype.ext hj⟩, fun ⟨j, hj⟩ => ⟨j, congrArg Subtype.val hj⟩⟩

private theorem stripTrace_scores_has_min (hab : a + 2 ≤ b) {k : ℕ}
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ)
    (prev : Fin k → stripEdgeSet a b) (v : Fin k → ℝ≥0) :
    ∃ p : stripEdgeSet a b × Bool, p.1 ∉ range prev ∧
      ∀ q : stripEdgeSet a b × Bool, q.1 ∉ range prev →
        stripTrace_scores S o k prev v p ≤ stripTrace_scores S o k prev v q := by
  obtain ⟨p, hp, hmin⟩ := stripTrace_exists_min_score hab (finite_range fun j => (prev j).val)
    (latticeExplorationFill (fun j => (prev j).val) v) S o
  refine ⟨p, fun h => hp ((stripTrace_val_mem_range prev p.1).mpr h), fun q hq => ?_⟩
  exact explorationScoreOfTime_strictMono.monotone
    (hmin q (fun h => hq ((stripTrace_val_mem_range prev q.1).mp h)))

private theorem stripTrace_step_realized (hab : a + 2 ≤ b) (ω : Config 1)
    (hgeo : ∀ u v : Vertex 1, InStrip a b u → InStrip a b v →
      ∃ p : (latticeGraph 1).Walk u v, IsStripWalk a b p ∧ p.IsPath ∧
        (walkCost ω p : ℝ≥0∞) = stripTime a b ω u v)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ)
    (hNonempty : ∀ l, (S l).Nonempty) (hS : ∀ l s, s ∈ S l → InStrip a b s)
    (hball : ∀ (l : Bool) (t : ℝ),
      {x | InStrip a b x ∧ offerTime a b ω (S l) (o l) x ≤ (t : EReal)}.Finite)
    (k : ℕ) :
    let R := stripTraceRule hab S o
    let W := stripRestrict a b ω
    let e := (Explore.readIndex R W k).val
    (∃ y ∈ (e : Sym2 (Vertex 1)), ∀ z ∈ explorationUnreadVertices a b
        (range fun j : Fin k => (Explore.readIndex R W j).val),
      explorationArrival a b ω S o y ≤ explorationArrival a b ω S o z) ∧
    (OfferNoTies a b ω (S true) (o true) (S false) (o false) →
      edgeLabel a b ω (S true) (o true) (S false) (o false) e =
        stripTraceLabel hab S o k (Explore.readPrefix R W k)) := by
  let := stripTrace_infinite hab
  let R := stripTraceRule hab S o
  let W := stripRestrict a b ω
  let v := Explore.readPrefix R W k
  let prev : Fin k → stripEdgeSet a b := Shift.explorationPrev stripTrace_rank
    stripTrace_rank_injective (stripTrace_scores S o) k v
  let D := range fun j => (prev j).val
  let score := stripTrace_scores S o k prev v
  let p := stripTrace_step hab S o k v
  have hprev : prev = fun j : Fin k => Explore.readIndex R W j := rfl
  have hv : v = fun j => ω (prev j).val := by
    rw [hprev]
    exact Shift.exploration_readPrefix_eq R W k
  have hfill (e : Edge 1) (he : e ∈ D) :
      latticeExplorationFill (fun j => (prev j).val) v e = ω e := by
    rw [hv]
    exact latticeExplorationFill_eq (fun j => (prev j).val) ω he
  have hscore (q : stripEdgeSet a b × Bool) :
      score q = explorationScoreOfTime (explorationFrontierTime a b D ω (S q.2) (o q.2) q.1.val) :=
        by
    change explorationScoreOfTime
      (explorationFrontierTime a b D (latticeExplorationFill (fun j => (prev j).val) v)
        (S q.2) (o q.2) q.1.val) = _
    rw [explorationFrontierTime_congr hfill]
  have hpick : Shift.explorationIsPick stripTrace_rank (fun q => q.1 ∉ range prev) score p := by
    unfold p stripTrace_step
    rw [Shift.explorationStep_eq]
    exact Shift.explorationPick_spec stripTrace_rank stripTrace_rank_injective
      (fun q => q.1 ∉ range prev) (Shift.exploration_exists_fresh prev) score
  obtain ⟨t, ⟨e, l, heD, he⟩, hmin⟩ :=
    stripTrace_frontier_minimum hab ω hgeo S o hNonempty hS hball (finite_range fun j =>
      (prev j).val)
  have hpMin : score p ≤ score (e, l) := by
    rcases hpick.2 with hm | hn
    · exact hm.1 _ (fun h => heD ((stripTrace_val_mem_range prev e).mpr h))
    · exact (hn.1 (stripTrace_scores_has_min hab S o prev v)).elim
  rw [hscore, hscore, he] at hpMin
  have hpD : p.1.val ∉ D := fun h => hpick.1 ((stripTrace_val_mem_range prev p.1).mp h)
  have h := (hmin p.1 p.2 hpD).2 (explorationScoreOfTime_strictMono.le_iff_le.mp hpMin)
  change (∃ y ∈ (p.1.val : Sym2 (Vertex 1)), ∀ z ∈ explorationUnreadVertices a b
    (range fun j : Fin k => (Explore.readIndex R W j).val),
      explorationArrival a b ω S o y ≤ explorationArrival a b ω S o z) ∧
    (OfferNoTies a b ω (S true) (o true) (S false) (o false) →
      edgeLabel a b ω (S true) (o true) (S false) (o false) p.1.val = p.2)
  simpa only [D, hprev] using h

/-- The realized trace is exhaustive even for tied offers. Its labels agree with the true edge
labels when there are no cross-family ties. -/
theorem stripTrace_realized (hab : a + 2 ≤ b) (ω : Config 1)
    (hgeo : ∀ u v : Vertex 1, InStrip a b u → InStrip a b v →
      ∃ p : (latticeGraph 1).Walk u v, IsStripWalk a b p ∧ p.IsPath ∧
        (walkCost ω p : ℝ≥0∞) = stripTime a b ω u v)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ)
    (hNonempty : ∀ l, (S l).Nonempty) (hS : ∀ l s, s ∈ S l → InStrip a b s)
    (hball : ∀ (l : Bool) (t : ℝ),
      {x | InStrip a b x ∧ offerTime a b ω (S l) (o l) x ≤ (t : EReal)}.Finite) :
    let R := stripTraceRule hab S o
    let W := stripRestrict a b ω
    Function.Surjective (Explore.readIndex R W) ∧
    (OfferNoTies a b ω (S true) (o true) (S false) (o false) →
      ∀ k, stripTraceLabel hab S o k (Explore.readPrefix R W k) =
        edgeLabel a b ω (S true) (o true) (S false) (o false) (Explore.readIndex R W k).val) := by
  let R := stripTraceRule hab S o
  let W := stripRestrict a b ω
  have hstep := stripTrace_step_realized hab ω hgeo S o hNonempty hS hball
  refine ⟨?_, fun htie k => ((hstep k).2 htie).symm⟩
  intro e
  by_contra! hmiss
  obtain ⟨x, hx⟩ : ∃ x : Vertex 1, x ∈ (e.val : Sym2 (Vertex 1)) :=
    (e.val : Sym2 (Vertex 1)).inductionOn fun u v => ⟨u, Sym2.mem_mk_left u v⟩
  obtain ⟨t, ht⟩ := stripTrace_exists_arrival_eq_coe hab ω S o hNonempty hS (e.property.1 x hx)
  let V := {y | InStrip a b y ∧ explorationArrival a b ω S o y ≤ (t : EReal)}
  have hV : V.Finite := stripTrace_finite_arrival_sublevel a b ω S o t (fun l => hball l t)
  let f (k : ℕ) : Edge 1 := (Explore.readIndex R W k).val
  have hsub : range f ⊆ {g | ∃ y ∈ V, y ∈ (g : Sym2 (Vertex 1))} := by
    rintro g ⟨k, rfl⟩
    obtain ⟨y, hy, hle⟩ := (hstep k).1
    have he : e.val ∉ range (fun j : Fin k => f j) := by
      rintro ⟨j, hj⟩
      exact hmiss j (Subtype.ext hj)
    exact ⟨y, ⟨(Explore.readIndex R W k).property.1 y hy,
      (hle x ⟨e.val, e.property, he, hx⟩).trans ht.le⟩, hy⟩
  have hinj : Function.Injective f := by
    intro k j hj
    have hij : Explore.readIndex R W k = Explore.readIndex R W j := Subtype.ext hj
    rcases lt_trichotomy k j with hlt | h | hgt
    · exact (Explore.readIndex_ne_of_lt R W hlt hij.symm).elim
    · exact h
    · exact (Explore.readIndex_ne_of_lt R W hgt hij).elim
  exact (infinite_range_of_injective hinj) ((exploration_finite_incident_edges hV).subset hsub)

end FPPLattice
