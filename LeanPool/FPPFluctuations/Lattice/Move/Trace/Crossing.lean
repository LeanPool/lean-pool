/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Exploration.FirstCrossing
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime

/-! The minimum tentative score gives a true earliest arrival at an unread strip edge,
including when the offers tie. Strict labels are certified separately. -/

public section

open Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance

private theorem stripTrace_exists_endpoint (e : Edge 1) :
    ∃ x : Vertex 1, x ∈ (e : Sym2 (Vertex 1)) :=
  (e : Sym2 (Vertex 1)).inductionOn fun u v => ⟨u, Sym2.mem_mk_left u v⟩

private theorem stripTrace_offer_le_walk {a b : ℤ} (ω : Config 1)
    (S : Finset (Vertex 1)) (o : Vertex 1 → ℝ) {s x : Vertex 1} (hs : s ∈ S)
    (p : (latticeGraph 1).Walk s x) (hp : IsStripWalk a b p) :
    offerTime a b ω S o x ≤ ((o s + (walkCost ω p : ℝ) : ℝ) : EReal) := by
  rw [EReal.coe_add, ← EReal.coe_nnreal_eq_coe_real]
  exact (offerTime_le_source a b ω S o x hs).trans
    (add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (stripTime_le_walkCost a b ω p hp))
      _)

private theorem stripTrace_exists_min_endpoint (e : Edge 1) (A : Vertex 1 → EReal) :
    ∃ x ∈ (e : Sym2 (Vertex 1)), ∀ y ∈ (e : Sym2 (Vertex 1)), A x ≤ A y := by
  let z : Sym2 (Vertex 1) := e
  change ∃ x ∈ z, ∀ y ∈ z, A x ≤ A y
  induction z using Sym2.inductionOn with
  | _ u v =>
    rcases le_total (A u) (A v) with h | h
    · exact ⟨u, Sym2.mem_mk_left _ _, fun y hy =>
        (Sym2.mem_iff.mp hy).elim (fun h' => h' ▸ le_rfl) (fun h' => h' ▸ h)⟩
    · exact ⟨v, Sym2.mem_mk_right _ _, fun y hy =>
        (Sym2.mem_iff.mp hy).elim (fun h' => h' ▸ h) (fun h' => h' ▸ le_rfl)⟩

private theorem stripTrace_exists_endpoint_offer_le {a b : ℤ} (D : Set (Edge 1))
    (ω : Config 1) (S : Finset (Vertex 1)) (o : Vertex 1 → ℝ) (e : Edge 1) :
    ∃ x ∈ (e : Sym2 (Vertex 1)),
      offerTime a b ω S o x ≤ explorationFrontierTime a b D ω S o e := by
  obtain ⟨x, hx, hmin⟩ := stripTrace_exists_min_endpoint e (offerTime a b ω S o)
  refine ⟨x, hx, ?_⟩
  apply le_iInf
  intro _
  apply le_iInf₂
  intro y hy
  apply le_iInf₂
  intro s hs
  apply le_iInf₂
  intro p hp
  exact (hmin y hy).trans (stripTrace_offer_le_walk ω S o hs p hp.1)

private theorem stripTrace_exists_family (a b : ℤ) (ω : Config 1)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ) (x : Vertex 1) :
    ∃ l : Bool, explorationArrival a b ω S o x = offerTime a b ω (S l) (o l) x := by
  rcases le_total (offerTime a b ω (S true) (o true) x)
    (offerTime a b ω (S false) (o false) x) with h | h
  · exact ⟨true, min_eq_left h⟩
  · exact ⟨false, min_eq_right h⟩

theorem stripTrace_finite_arrival_sublevel (a b : ℤ) (ω : Config 1)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ) (t : ℝ)
    (hball : ∀ l : Bool, {x | InStrip a b x ∧ offerTime a b ω (S l) (o l) x ≤ (t : EReal)}.Finite) :
    {x | InStrip a b x ∧ explorationArrival a b ω S o x ≤ (t : EReal)}.Finite := by
  refine ((hball true).union (hball false)).subset ?_
  rintro x ⟨hx, hle⟩
  change min _ _ ≤ _ at hle
  exact (min_le_iff.mp hle).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)

theorem stripTrace_exists_arrival_eq_coe {a b : ℤ} (hab : a + 2 ≤ b) (ω : Config 1)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ)
    (hNonempty : ∀ l, (S l).Nonempty) (hS : ∀ l s, s ∈ S l → InStrip a b s)
    {x : Vertex 1} (hx : InStrip a b x) :
    ∃ t : ℝ, explorationArrival a b ω S o x = (t : EReal) := by
  obtain ⟨l, hl⟩ := stripTrace_exists_family a b ω S o x
  obtain ⟨s, _, hs⟩ := exists_offerTime_eq_coe hab ω (S l) (hNonempty l) (hS l) (o l) hx
  exact ⟨o l s + (stripTime a b ω s x).toReal, hl.trans hs⟩

private theorem stripTrace_exists_min_arrival {a b : ℤ} (hab : a + 2 ≤ b) (ω : Config 1)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ)
    (hNonempty : ∀ l, (S l).Nonempty) (hS : ∀ l s, s ∈ S l → InStrip a b s)
    (hball : ∀ (l : Bool) (t : ℝ),
      {x | InStrip a b x ∧ offerTime a b ω (S l) (o l) x ≤ (t : EReal)}.Finite)
    {D : Set (Edge 1)} (hD : D.Finite) :
    ∃ x ∈ explorationUnreadVertices a b D, ∀ y ∈ explorationUnreadVertices a b D,
      explorationArrival a b ω S o x ≤ explorationArrival a b ω S o y := by
  obtain ⟨e, he, heD⟩ := (stripEdgeSet_infinite hab).exists_notMem_finite hD
  obtain ⟨x, hx⟩ := stripTrace_exists_endpoint e
  obtain ⟨t, ht⟩ := stripTrace_exists_arrival_eq_coe hab ω S o hNonempty hS (he.1 x hx)
  let V := {y ∈ explorationUnreadVertices a b D | explorationArrival a b ω S o y ≤ (t : EReal)}
  have hV : V.Finite := (stripTrace_finite_arrival_sublevel a b ω S o t (fun l => hball l t)).subset
    (fun _ ⟨⟨f, hf, _, hy⟩, hle⟩ => ⟨hf.1 _ hy, hle⟩)
  obtain ⟨y, hy, hmin⟩ := Set.exists_min_image V (explorationArrival a b ω S o) hV
    ⟨x, ⟨e, he, heD, hx⟩, ht.le⟩
  refine ⟨y, hy.1, fun z hz => ?_⟩
  by_cases h : explorationArrival a b ω S o z ≤ (t : EReal)
  · exact hmin z ⟨hz, h⟩
  · exact hy.2.trans (le_of_not_ge h)

private theorem stripTrace_exists_frontier_le {a b : ℤ} (hab : a + 2 ≤ b) (ω : Config 1)
    (hgeo : ∀ u v : Vertex 1, InStrip a b u → InStrip a b v →
      ∃ p : (latticeGraph 1).Walk u v, IsStripWalk a b p ∧ p.IsPath ∧
        (walkCost ω p : ℝ≥0∞) = stripTime a b ω u v)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ)
    (hNonempty : ∀ l, (S l).Nonempty) (hS : ∀ l s, s ∈ S l → InStrip a b s)
    {D : Set (Edge 1)} {x : Vertex 1} (hx : x ∈ explorationUnreadVertices a b D) :
    ∃ (e : stripEdgeSet a b) (l : Bool), e.val ∉ D ∧
      explorationFrontierTime a b D ω (S l) (o l) e.val ≤ explorationArrival a b ω S o x := by
  obtain ⟨e, he, heD, hxe⟩ := hx
  obtain ⟨l, hl⟩ := stripTrace_exists_family a b ω S o x
  obtain ⟨s, hs, p, hp, _, hcost⟩ :=
    exists_offerTime_eq_walkCost hab ω hgeo (S l) (hNonempty l) (hS l) (o l) (he.1 x hxe)
  rw [hl, hcost]
  rcases exploration_known_or_prefix ω p hp with hknown | ⟨y, f, hf, hfD, hy, q, hq, hknown, hle⟩
  · exact ⟨⟨e, he⟩, l, heD, explorationFrontierTime_le_walk ω (o l) he hs hxe p hp hknown⟩
  · refine ⟨⟨f, hf⟩, l, hfD, (explorationFrontierTime_le_walk ω (o l) hf hs hy q hq hknown).trans
    ?_⟩
    exact EReal.coe_le_coe_iff.mpr (add_le_add_right (NNReal.coe_le_coe.mpr hle) _)

private theorem stripTrace_label_eq_of_arrival {a b : ℤ} (ω : Config 1)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ)
    (e : stripEdgeSet a b) (l : Bool) {x : Vertex 1} (hx : x ∈ (e.val : Sym2 (Vertex 1)))
    (hmin : ∀ y ∈ (e.val : Sym2 (Vertex 1)), explorationArrival a b ω S o x ≤
      explorationArrival a b ω S o y)
    (hxEq : offerTime a b ω (S l) (o l) x = explorationArrival a b ω S o x)
    (htie : OfferNoTies a b ω (S true) (o true) (S false) (o false)) :
    edgeLabel a b ω (S true) (o true) (S false) (o false) e.val = l := by
  classical
  cases l
  · apply decide_eq_false
    rintro ⟨y, hy, hlt, hymin⟩
    have hEq : explorationArrival a b ω S o y = explorationArrival a b ω S o x :=
      le_antisymm (hymin x hx) (hmin y hy)
    exact htie y x (e.property.1 y hy) (e.property.1 x hx)
      ((min_eq_left hlt.le).symm.trans (hEq.trans hxEq.symm))
  · apply decide_eq_true
    have hle := hxEq.trans_le (explorationArrival_le_family a b ω S o x false)
    exact ⟨x, hx, lt_of_le_of_ne hle (htie x x (e.property.1 x hx) (e.property.1 x hx)), hmin⟩

/-- A minimum frontier score exists, and any pick with that score reaches an endpoint of least
true arrival among unread edges. The winning family is certified on the no-tie event. -/
theorem stripTrace_frontier_minimum {a b : ℤ} (hab : a + 2 ≤ b) (ω : Config 1)
    (hgeo : ∀ u v : Vertex 1, InStrip a b u → InStrip a b v →
      ∃ p : (latticeGraph 1).Walk u v, IsStripWalk a b p ∧ p.IsPath ∧
        (walkCost ω p : ℝ≥0∞) = stripTime a b ω u v)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ)
    (hNonempty : ∀ l, (S l).Nonempty) (hS : ∀ l s, s ∈ S l → InStrip a b s)
    (hball : ∀ (l : Bool) (t : ℝ),
      {x | InStrip a b x ∧ offerTime a b ω (S l) (o l) x ≤ (t : EReal)}.Finite)
    {D : Set (Edge 1)} (hD : D.Finite) :
    ∃ t : EReal,
      (∃ (e : stripEdgeSet a b) (l : Bool), e.val ∉ D ∧
        explorationFrontierTime a b D ω (S l) (o l) e.val = t) ∧
      ∀ (e : stripEdgeSet a b) (l : Bool), e.val ∉ D →
        t ≤ explorationFrontierTime a b D ω (S l) (o l) e.val ∧
        (explorationFrontierTime a b D ω (S l) (o l) e.val ≤ t →
          (∃ y ∈ (e.val : Sym2 (Vertex 1)), ∀ z ∈ explorationUnreadVertices a b D,
            explorationArrival a b ω S o y ≤ explorationArrival a b ω S o z) ∧
          (OfferNoTies a b ω (S true) (o true) (S false) (o false) →
            edgeLabel a b ω (S true) (o true) (S false) (o false) e.val = l)) := by
  obtain ⟨x, hx, hmin⟩ := stripTrace_exists_min_arrival hab ω S o hNonempty hS hball hD
  let t := explorationArrival a b ω S o x
  have hw (e : stripEdgeSet a b) (l : Bool) (heD : e.val ∉ D) :
      ∃ y ∈ (e.val : Sym2 (Vertex 1)), t ≤ explorationArrival a b ω S o y ∧
        offerTime a b ω (S l) (o l) y ≤ explorationFrontierTime a b D ω (S l) (o l) e.val := by
    obtain ⟨y, hy, hle⟩ := stripTrace_exists_endpoint_offer_le D ω (S l) (o l) e.val
    exact ⟨y, hy, hmin y ⟨e.val, e.property, heD, hy⟩, hle⟩
  have hlower (e : stripEdgeSet a b) (l : Bool) (heD : e.val ∉ D) :
      t ≤ explorationFrontierTime a b D ω (S l) (o l) e.val := by
    obtain ⟨y, _, hly, hle⟩ := hw e l heD
    exact hly.trans ((explorationArrival_le_family a b ω S o y l).trans hle)
  obtain ⟨e, l, heD, he⟩ := stripTrace_exists_frontier_le hab ω hgeo S o hNonempty hS hx
  refine ⟨t, ⟨e, l, heD, le_antisymm he (hlower e l heD)⟩, fun f j hfD => ⟨hlower f j hfD, ?_⟩⟩
  intro hf
  obtain ⟨y, hy, hly, hle⟩ := hw f j hfD
  have hfamily := explorationArrival_le_family a b ω S o y j
  have hyt : explorationArrival a b ω S o y ≤ t := hfamily.trans (hle.trans hf)
  refine ⟨⟨y, hy, fun z hz => hyt.trans (hmin z hz)⟩, fun htie => ?_⟩
  exact stripTrace_label_eq_of_arrival ω S o f j hy
    (fun z hz => hyt.trans (hmin z ⟨f.val, f.property, hfD, hz⟩))
    (le_antisymm (hle.trans (hf.trans hly)) hfamily) htie

end FPPLattice
