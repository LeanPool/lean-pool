/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Exploration.Frontier
public import LeanPool.FPPFluctuations.Lattice.Exploration.Balls
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime

/-! The minimum tentative offer at an unread edge is the minimum true arrival at the unread
frontier. With no cross-family ties, the minimizing offer determines the label. -/

@[expose] public section

open Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance

/-- The earlier true arrival from the two families. -/
noncomputable def explorationArrival (a b : ℤ) (ω : Config 1)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ) (x : Vertex 1) : EReal :=
  min (offerTime a b ω (S true) (o true) x) (offerTime a b ω (S false) (o false) x)

theorem explorationArrival_le_family (a b : ℤ) (ω : Config 1)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ) (x : Vertex 1) (l : Bool) :
    explorationArrival a b ω S o x ≤ offerTime a b ω (S l) (o l) x := by
  cases l
  · exact min_le_right _ _
  · exact min_le_left _ _

private theorem exploration_exists_arrival_walk {a b : ℤ} (hab : a + 2 ≤ b) (ω : Config 1)
    (hgeo : ∀ u v : Vertex 1, InStrip a b u → InStrip a b v →
      ∃ p : (latticeGraph 1).Walk u v, IsStripWalk a b p ∧ p.IsPath ∧
        (walkCost ω p : ℝ≥0∞) = stripTime a b ω u v)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ)
    (hS : ∀ l s, s ∈ S l → InStrip a b s)
    (htie : OfferNoTies a b ω (S true) (o true) (S false) (o false))
    {x : Vertex 1} (hx : InStrip a b x) :
    ∃ (l : Bool) (s : Vertex 1), s ∈ S l ∧ ∃ p : (latticeGraph 1).Walk s x,
      IsStripWalk a b p ∧ explorationArrival a b ω S o x = ((o l s + (walkCost ω p : ℝ) : ℝ) :
        EReal) := by
  have hn := htie x x hx hx
  have hop : ∃ l : Bool, explorationArrival a b ω S o x = offerTime a b ω (S l) (o l) x ∧
      offerTime a b ω (S l) (o l) x < ⊤ := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨true, min_eq_left h.le, h.trans_le le_top⟩
    · exact ⟨false, min_eq_right h.le, h.trans_le le_top⟩
  obtain ⟨l, hl, htop⟩ := hop
  have hnon : (S l).Nonempty := by
    by_contra! h
    rw [h] at htop
    simp [offerTime] at htop
  obtain ⟨s, hs, p, hp, _, hcost⟩ := exists_offerTime_eq_walkCost hab ω hgeo (S l) hnon (hS l) (o
    l) hx
  exact ⟨l, s, hs, p, hp, hl.trans hcost⟩

private theorem exploration_offerTime_le_walk {a b : ℤ} (ω : Config 1)
    (S : Finset (Vertex 1)) (o : Vertex 1 → ℝ) {s x : Vertex 1} (hs : s ∈ S)
    (p : (latticeGraph 1).Walk s x) (hp : IsStripWalk a b p) :
    offerTime a b ω S o x ≤ ((o s + (walkCost ω p : ℝ) : ℝ) : EReal) := by
  rw [EReal.coe_add, ← EReal.coe_nnreal_eq_coe_real]
  exact (offerTime_le_source a b ω S o x hs).trans
    (add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (stripTime_le_walkCost a b ω p hp))
      _)

private theorem exploration_exists_frontierTime_le {a b : ℤ} (hab : a + 2 ≤ b) (ω : Config 1)
    (hgeo : ∀ u v : Vertex 1, InStrip a b u → InStrip a b v →
      ∃ p : (latticeGraph 1).Walk u v, IsStripWalk a b p ∧ p.IsPath ∧
        (walkCost ω p : ℝ≥0∞) = stripTime a b ω u v)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ)
    (hS : ∀ l s, s ∈ S l → InStrip a b s)
    (htie : OfferNoTies a b ω (S true) (o true) (S false) (o false))
    (D : Set (Edge 1)) {e : Edge 1} (he : e ∈ stripEdgeSet a b) (heD : e ∉ D)
    {x : Vertex 1} (hx : x ∈ (e : Sym2 (Vertex 1))) :
    ∃ (f : Edge 1) (l : Bool), f ∈ stripEdgeSet a b ∧ f ∉ D ∧
      explorationFrontierTime a b D ω (S l) (o l) f ≤ explorationArrival a b ω S o x := by
  obtain ⟨l, s, hs, p, hp, hcost⟩ := exploration_exists_arrival_walk hab ω hgeo S o hS htie (he.1 x
    hx)
  rcases exploration_known_or_prefix ω p hp with hD | ⟨y, f, hf, hfD, hy, q, hq, hknown, hle⟩
  · exact ⟨e, l, he, heD, hcost ▸ explorationFrontierTime_le_walk ω (o l) he hs hx p hp hD⟩
  · refine ⟨f, l, hf, hfD, (explorationFrontierTime_le_walk ω (o l) hf hs hy q hq hknown).trans ?_⟩
    rw [hcost, EReal.coe_le_coe_iff]
    exact add_le_add_right (NNReal.coe_le_coe.mpr hle) _

/-- Endpoints that can still request an unread strip edge. -/
def explorationUnreadVertices (a b : ℤ) (D : Set (Edge 1)) : Set (Vertex 1) :=
  {x | ∃ e ∈ stripEdgeSet a b, e ∉ D ∧ x ∈ (e : Sym2 (Vertex 1))}

private theorem exploration_exists_min_arrival {a b : ℤ} (hab : a + 2 ≤ b) (ω : Config 1)
    (hgeo : ∀ u v : Vertex 1, InStrip a b u → InStrip a b v →
      ∃ p : (latticeGraph 1).Walk u v, IsStripWalk a b p ∧ p.IsPath ∧
        (walkCost ω p : ℝ≥0∞) = stripTime a b ω u v)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ)
    (hS : ∀ l s, s ∈ S l → InStrip a b s)
    (htie : OfferNoTies a b ω (S true) (o true) (S false) (o false))
    (hball : ∀ (l : Bool) (t : ℝ), {x | InStrip a b x ∧ offerTime a b ω (S l) (o l) x ≤
      (t : EReal)}.Finite)
    {D : Set (Edge 1)} (hD : D.Finite) :
    ∃ x ∈ explorationUnreadVertices a b D,
      ∀ y ∈ explorationUnreadVertices a b D,
        explorationArrival a b ω S o x ≤ explorationArrival a b ω S o y := by
  obtain ⟨e, he, heD⟩ := (stripEdgeSet_infinite hab).exists_notMem_finite hD
  obtain ⟨x, hx⟩ : ∃ x : Vertex 1, x ∈ (e : Sym2 (Vertex 1)) :=
    (e : Sym2 (Vertex 1)).inductionOn fun u v => ⟨u, Sym2.mem_mk_left u v⟩
  obtain ⟨l, s, _, p, _, ht⟩ :=
    exploration_exists_arrival_walk hab ω hgeo S o hS htie (he.1 x hx)
  let t : ℝ := o l s + walkCost ω p
  let V := explorationUnreadVertices a b D
  have hfin : {y ∈ V | explorationArrival a b ω S o y ≤ (t : EReal)}.Finite := by
    refine ((hball true t).union (hball false t)).subset ?_
    rintro y ⟨⟨f, hf, _, hy⟩, hle⟩
    change min _ _ ≤ _ at hle
    exact (min_le_iff.mp hle).imp (fun h => ⟨hf.1 y hy, h⟩) (fun h => ⟨hf.1 y hy, h⟩)
  obtain ⟨y, hy, hmin⟩ := Set.exists_min_image _ (explorationArrival a b ω S o) hfin
    ⟨x, ⟨e, he, heD, hx⟩, ht.le⟩
  refine ⟨y, hy.1, fun z hz => ?_⟩
  by_cases h : explorationArrival a b ω S o z ≤ (t : EReal)
  · exact hmin z ⟨hz, h⟩
  · exact hy.2.trans (le_of_not_ge h)

/-- The first-crossing comparison identifies a minimum tentative offer and certifies the edge and
label of any minimum. The comparison also bounds its arrival by every unread endpoint. -/
theorem exploration_frontier_minimum {a b : ℤ} (hab : a + 2 ≤ b) (ω : Config 1)
    (hgeo : ∀ u v : Vertex 1, InStrip a b u → InStrip a b v →
      ∃ p : (latticeGraph 1).Walk u v, IsStripWalk a b p ∧ p.IsPath ∧
        (walkCost ω p : ℝ≥0∞) = stripTime a b ω u v)
    (S : Bool → Finset (Vertex 1)) (o : Bool → Vertex 1 → ℝ)
    (hS : ∀ l s, s ∈ S l → InStrip a b s)
    (htie : OfferNoTies a b ω (S true) (o true) (S false) (o false))
    (hball : ∀ (l : Bool) (t : ℝ),
      {x | InStrip a b x ∧ offerTime a b ω (S l) (o l) x ≤ (t : EReal)}.Finite)
    {D : Set (Edge 1)} (hD : D.Finite) :
    ∃ t : EReal, (∃ (f : Edge 1) (l : Bool), f ∉ D ∧
        explorationFrontierTime a b D ω (S l) (o l) f = t) ∧
      (∀ (f : Edge 1) (l : Bool), f ∉ D →
        t ≤ explorationFrontierTime a b D ω (S l) (o l) f) ∧
      (∀ y ∈ explorationUnreadVertices a b D, t ≤ explorationArrival a b ω S o y) ∧
      ∀ (f : Edge 1) (l : Bool), f ∉ D →
        explorationFrontierTime a b D ω (S l) (o l) f ≤ t →
        f ∈ stripEdgeSet a b ∧ edgeLabel a b ω (S true) (o true) (S false) (o false) f = l ∧
        ∃ y ∈ (f : Sym2 (Vertex 1)), explorationArrival a b ω S o y = t := by
  classical
  obtain ⟨x, hx, hmin⟩ := exploration_exists_min_arrival hab ω hgeo S o hS htie hball hD
  obtain ⟨e, he, heD, hxe⟩ := hx
  let t := explorationArrival a b ω S o x
  have htop : t < ⊤ := by
    obtain ⟨_, _, _, _, _, ht⟩ :=
      exploration_exists_arrival_walk hab ω hgeo S o hS htie (he.1 x hxe)
    dsimp only [t]
    rw [ht]
    exact EReal.coe_lt_top _
  have hlower (f : Edge 1) (l : Bool) (hfD : f ∉ D) :
      t ≤ explorationFrontierTime a b D ω (S l) (o l) f := by
    apply le_iInf
    intro hf
    apply le_iInf₂
    intro y hy
    apply le_iInf₂
    intro s hs
    apply le_iInf₂
    intro p hp
    exact (hmin y ⟨f, hf, hfD, hy⟩).trans
      ((explorationArrival_le_family a b ω S o y l).trans (exploration_offerTime_le_walk ω _ _ hs p
      hp.1))
  obtain ⟨f, l, _, hfD, hf⟩ :=
    exploration_exists_frontierTime_le hab ω hgeo S o hS htie D he heD hxe
  refine ⟨t, ⟨f, l, hfD, le_antisymm hf (hlower f l hfD)⟩, hlower, hmin, ?_⟩
  intro g j hgD hscore
  have hg : g ∈ stripEdgeSet a b := by
    by_contra hg
    have hh := hscore
    unfold explorationFrontierTime at hh
    simp [hg, htop.not_ge] at hh
  have hw : ∃ y ∈ (g : Sym2 (Vertex 1)), offerTime a b ω (S j) (o j) y ≤ t := by
    let A := fun y => offerTime a b ω (S j) (o j) y
    have hlb : ∀ R : EReal, (∀ y ∈ (g : Sym2 (Vertex 1)), R ≤ A y) →
        R ≤ explorationFrontierTime a b D ω (S j) (o j) g := by
      intro R hR
      apply le_iInf
      intro _
      apply le_iInf₂
      intro y hy
      apply le_iInf₂
      intro s hs
      apply le_iInf₂
      intro p hp
      exact (hR y hy).trans (exploration_offerTime_le_walk ω _ _ hs p hp.1)
    have hpair : ∀ z : Sym2 (Vertex 1), ∃ y ∈ z, ∀ w ∈ z, A y ≤ A w := by
      intro z
      induction z using Sym2.inductionOn with
      | _ u v =>
        by_cases h : A u ≤ A v
        · exact ⟨u, Sym2.mem_mk_left _ _, fun w hw =>
            (Sym2.mem_iff.mp hw).elim (fun h' => h' ▸ le_rfl) (fun h' => h' ▸ h)⟩
        · exact ⟨v, Sym2.mem_mk_right _ _, fun w hw =>
            (Sym2.mem_iff.mp hw).elim (fun h' => h' ▸ le_of_not_ge h) (fun h' => h' ▸ le_rfl)⟩
    obtain ⟨y, hy, hymin⟩ := hpair g
    exact ⟨y, hy, (hlb _ hymin).trans hscore⟩
  obtain ⟨y, hy, hw⟩ := hw
  have hymin := hmin y ⟨g, hg, hgD, hy⟩
  have hyEq := le_antisymm ((explorationArrival_le_family a b ω S o y j).trans hw) hymin
  have hjEq := le_antisymm hw (hymin.trans (explorationArrival_le_family a b ω S o y j))
  refine ⟨hg, ?_, y, hy, hyEq⟩
  cases j
  · apply decide_eq_false
    rintro ⟨z, hz, hzA, hzmin⟩
    have ht' : explorationArrival a b ω S o z = t := le_antisymm
      ((hzmin y hy).trans hyEq.le) (hmin z ⟨g, hg, hgD, hz⟩)
    have hAz : offerTime a b ω (S true) (o true) z = t :=
      (min_eq_left hzA.le).symm.trans ht'
    exact htie z y (hg.1 z hz) (hg.1 y hy) (hAz.trans hjEq.symm)
  · apply decide_eq_true
    have hB := hymin.trans (explorationArrival_le_family a b ω S o y false)
    refine ⟨y, hy, lt_of_le_of_ne (hjEq.trans_le hB) (htie y y (hg.1 y hy) (hg.1 y hy)), ?_⟩
    intro z hz
    exact hyEq.le.trans (hmin z ⟨g, hg, hgD, hz⟩)

end FPPLattice
