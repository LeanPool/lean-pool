/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Exploration.FirstCrossing
public import LeanPool.FPPFluctuations.Shift.Explore.Rule

/-! The predictable strip search uses the prior weights to score unread edges and a fixed
enumeration to break ties. Its realized transcript finds every strip edge and determines its label.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance
open FPPFluctuations

theorem explorationEdges_infinite : Infinite (Edge 1) :=
  Set.infinite_univ_iff.mp ((stripEdgeSet_infinite (a := 0) (b := 2) (by decide)).mono (subset_univ
    _))

attribute [local instance] explorationEdges_infinite

/-- A fixed enumeration rank on edge-family pairs. -/
noncomputable def latticeExplorationRank : Edge 1 × Bool → ℕ :=
  @Encodable.encode _ (Encodable.ofCountable _)

theorem latticeExplorationRank_injective : Function.Injective latticeExplorationRank :=
  @Encodable.encode_injective _ (Encodable.ofCountable _)

/-- The configuration of weights read so far. Filler values are ignored by frontier walks. -/
noncomputable def latticeExplorationFill {k : ℕ} (prev : Fin k → Edge 1) (v : Fin k → ℝ≥0)
    (e : Edge 1) : ℝ≥0 := by
  classical
  let I := Finset.univ.filter fun j => prev j = e
  exact if h : I.Nonempty then v (I.min' h) else 0

theorem latticeExplorationFill_eq {k : ℕ} (prev : Fin k → Edge 1) (ω : Config 1)
    {e : Edge 1} (he : e ∈ range prev) :
    latticeExplorationFill prev (fun j => ω (prev j)) e = ω e := by
  classical
  let I := Finset.univ.filter fun j => prev j = e
  have h : I.Nonempty := by
    obtain ⟨j, hj⟩ := he
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hj := (Finset.mem_filter.mp (I.min'_mem h)).2
  change (if h : I.Nonempty then ω (prev (I.min' h)) else 0) = ω e
  rw [dite_eq_left h, hj]

private theorem measurable_latticeExplorationFill {k : ℕ} (prev : Fin k → Edge 1) :
    Measurable (latticeExplorationFill prev) := by
  classical
  apply measurable_pi_iff.mpr
  intro e
  let I := Finset.univ.filter fun j => prev j = e
  change Measurable (fun v : Fin k → ℝ≥0 => if h : I.Nonempty then v (I.min' h) else 0)
  by_cases h : I.Nonempty
  · simpa only [dite_eq_left h] using (measurable_pi_apply (I.min' h) :
      Measurable fun v : Fin k → ℝ≥0 => v (I.min' h))
  · simpa only [dite_eq_right h] using (measurable_const : Measurable fun _ : Fin k → ℝ≥0 =>
    (0 : ℝ≥0))

/-- The order on tentative scores, with unreachable candidates at the top. -/
noncomputable def latticeExplorationScores (a b : ℤ)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ) :
    Shift.ExplorationScores (Edge 1) ℝ≥0 :=
  fun _ prev v p => explorationScoreOfTime
    (explorationFrontierTime a b (range prev) (latticeExplorationFill prev v) (S p.2) (o p.2) p.1)

/-- The selected edge and its tentative family, computed from the reading history only. -/
noncomputable def latticeExplorationStep (a b : ℤ)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ) :
    (k : ℕ) → (Fin k → ℝ≥0) → Edge 1 × Bool :=
  Shift.explorationStep latticeExplorationRank latticeExplorationRank_injective
    (latticeExplorationScores a b S o)

theorem measurableSet_latticeExplorationStep (a b : ℤ)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ) (k : ℕ) (p : Edge 1 × Bool) :
    MeasurableSet {v | latticeExplorationStep a b S o k v = p} := by
  apply Shift.explorationStep_measurableSet
  intro k prev p
  exact measurable_explorationScoreOfTime.comp
    ((measurable_explorationFrontierTime a b (range prev) (S p.2) (o p.2) p.1).comp
      (measurable_latticeExplorationFill prev))

theorem latticeExplorationStep_fresh (a b : ℤ)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ)
    (k : ℕ) (v : Fin k → ℝ≥0) (j : Fin k) :
    (latticeExplorationStep a b S o k v).1 ≠
      (latticeExplorationStep a b S o j (fun i => v (Fin.castLE (le_of_lt j.isLt) i))).1 := by
  intro h
  exact Shift.explorationStep_fresh latticeExplorationRank latticeExplorationRank_injective
    (latticeExplorationScores a b S o) k v ⟨j, h.symm⟩

/-- On a realized transcript, the decision matches the true label and occurs at an arrival time
no greater than the arrival at any endpoint of an unread strip edge. -/
theorem latticeExplorationStep_realized {a b : ℤ} (hab : a + 2 ≤ b) (ω : Config 1)
    (hgeo : ∀ u v : Vertex 1, InStrip a b u → InStrip a b v →
      ∃ p : (latticeGraph 1).Walk u v, IsStripWalk a b p ∧ p.IsPath ∧
        (walkCost ω p : ℝ≥0∞) = stripTime a b ω u v)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ)
    (hS : ∀ l s, s ∈ S l → InStrip a b s)
    (htie : OfferNoTies a b ω (S true) (o true) (S false) (o false))
    (hball : ∀ (l : Bool) (t : ℝ),
      {x | InStrip a b x ∧ offerTime a b ω (S l) (o l) x ≤ (t : EReal)}.Finite)
    (R : Explore.ReadingRule (Edge 1) ℝ≥0)
    (hR : ∀ k v, R.next k v = (latticeExplorationStep a b S o k v).1)
    (k : ℕ) :
    let p := latticeExplorationStep a b S o k (Explore.readPrefix R ω k)
    p.1 ∈ stripEdgeSet a b ∧ edgeLabel a b ω (S true) (o true) (S false) (o false) p.1 = p.2 ∧
      ∃ y ∈ (p.1 : Sym2 (Vertex 1)),
        ∀ x ∈ explorationUnreadVertices a b (range fun j : Fin k => Explore.readIndex R ω j),
          explorationArrival a b ω S o y ≤ explorationArrival a b ω S o x := by
  let v := Explore.readPrefix R ω k
  let prev := Shift.explorationPrev latticeExplorationRank latticeExplorationRank_injective
    (latticeExplorationScores a b S o) k v
  have heq : prev = fun j : Fin k => Explore.readIndex R ω j := by
    funext j
    exact (hR j (Explore.readPrefix R ω j)).symm
  have hfill (e : Edge 1) (he : e ∈ range prev) : latticeExplorationFill prev v e = ω e := by
    have hv : v = fun j => ω (prev j) := by
      rw [heq]
      exact Shift.exploration_readPrefix_eq R ω k
    rw [hv]
    exact latticeExplorationFill_eq prev ω he
  let score := latticeExplorationScores a b S o k prev v
  have hscore (f : Edge 1) (l : Bool) : score (f, l) =
      explorationScoreOfTime (explorationFrontierTime a b (range prev) ω (S l) (o l) f) := by
    change explorationScoreOfTime
      (explorationFrontierTime a b (range prev) (latticeExplorationFill prev v) (S l) (o l) f) = _
    rw [explorationFrontierTime_congr hfill]
  obtain ⟨t, ⟨f, l, hf, he⟩, hmin, hle, hcorrect⟩ :=
    exploration_frontier_minimum hab ω hgeo S o hS htie hball (finite_range prev)
  let p := latticeExplorationStep a b S o k v
  have hpick :
      Shift.explorationIsPick latticeExplorationRank (fun q => q.1 ∉ range prev) score p := by
    unfold p latticeExplorationStep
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
  have hbest' : explorationFrontierTime a b (range prev) ω (S p.2) (o p.2) p.1 ≤ t := by
    cases hp : p with
    | mk g j =>
      rw [hp, hscore g j, hscore f l, he] at hbest
      exact explorationScoreOfTime_strictMono.le_iff_le.mp hbest
  obtain ⟨hp, hl, y, hy, hyt⟩ := hcorrect p.1 p.2 hpick.1 hbest'
  refine ⟨hp, hl, y, hy, fun x hx => ?_⟩
  rw [hyt]
  exact hle x (heq ▸ hx)

theorem latticeExploration_exhausts {a b : ℤ} (hab : a + 2 ≤ b) (ω : Config 1)
    (hgeo : ∀ u v : Vertex 1, InStrip a b u → InStrip a b v →
      ∃ p : (latticeGraph 1).Walk u v, IsStripWalk a b p ∧ p.IsPath ∧
        (walkCost ω p : ℝ≥0∞) = stripTime a b ω u v)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ)
    (hS : ∀ l s, s ∈ S l → InStrip a b s)
    (htie : OfferNoTies a b ω (S true) (o true) (S false) (o false))
    (hball : ∀ (l : Bool) (t : ℝ),
      {x | InStrip a b x ∧ offerTime a b ω (S l) (o l) x ≤ (t : EReal)}.Finite)
    (R : Explore.ReadingRule (Edge 1) ℝ≥0)
    (hR : ∀ k v, R.next k v = (latticeExplorationStep a b S o k v).1)
    {e : Edge 1} (he : e ∈ stripEdgeSet a b) :
    ∃ k, Explore.readIndex R ω k = e := by
  classical
  by_contra! h
  obtain ⟨x, hx⟩ : ∃ x : Vertex 1, x ∈ (e : Sym2 (Vertex 1)) :=
    (e : Sym2 (Vertex 1)).inductionOn fun u v => ⟨u, Sym2.mem_mk_left u v⟩
  have htie' := htie x x (he.1 x hx) (he.1 x hx)
  have htop : explorationArrival a b ω S o x ≠ ⊤ := by
    rcases lt_or_gt_of_ne htie' with hlt | hlt
    · exact ((min_le_left _ _).trans_lt (hlt.trans_le le_top)).ne
    · exact ((min_le_right _ _).trans_lt (hlt.trans_le le_top)).ne
  let t := (explorationArrival a b ω S o x).toReal
  let V := {y | InStrip a b y ∧ explorationArrival a b ω S o y ≤ (t : EReal)}
  have hV : V.Finite := by
    refine ((hball true t).union (hball false t)).subset ?_
    rintro y ⟨hy, hle⟩
    change min _ _ ≤ _ at hle
    exact (min_le_iff.mp hle).imp (fun hh => ⟨hy, hh⟩) (fun hh => ⟨hy, hh⟩)
  have hsub : range (Explore.readIndex R ω) ⊆ {f | ∃ y ∈ V, y ∈ (f : Sym2 (Vertex 1))} := by
    rintro f ⟨k, rfl⟩
    obtain ⟨hf, _, y, hy, hle⟩ := latticeExplorationStep_realized hab ω hgeo S o hS htie hball R hR
      k
    have hek := hR k (Explore.readPrefix R ω k)
    rw [← hek] at hf hy
    have he' : e ∉ range (fun j : Fin k => Explore.readIndex R ω j) :=
      fun ⟨j, hj⟩ => h j hj
    exact ⟨y, ⟨hf.1 y hy, (hle x ⟨e, he, he', hx⟩).trans (EReal.le_coe_toReal htop)⟩, hy⟩
  have hinj : Function.Injective (Explore.readIndex R ω) := by
    intro k j hj
    rcases lt_trichotomy k j with hlt | rfl | hgt
    · exact (Explore.readIndex_ne_of_lt R ω hlt hj.symm).elim
    · rfl
    · exact (Explore.readIndex_ne_of_lt R ω hgt hj).elim
  exact (Set.infinite_range_of_injective hinj) ((exploration_finite_incident_edges hV).subset hsub)

end FPPLattice
