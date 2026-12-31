/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Audit.OwnInside
public import LeanPool.VertexGuards.Audit.OwnTheoremA

/-! # The theorem with other definitions, version B: a polygon with holes

There are a simple outer polygon and `h` simple polygons, the holes. Every hole lies strictly
inside the outer
polygon; the holes do not meet, and none lies inside another one. The set `Room.floor` consists of
the points
on or inside the outer polygon that are not strictly inside a hole. `Inside` is defined in
`Audit/OwnInside.lean` by an odd number of crossed edges.

Nothing is assumed about closure, interior, or boundary. `Room.isRegion` proves that every such
set satisfies
`VertexGuards.IsRegion`. So the hypotheses of `VertexGuards.MainStatement` leave out no polygon
with holes in this
sense. The final theorem is used only in `statement_true`.

`Room.isRegion` adapts `region_isRegion` from `Audit/OwnTheoremB.lean` in the earlier
orthogonal-polygon formalization credited in `formalization.yaml`. -/

@[expose] public section

namespace VertexGuards.InteriorForm
open VertexGuards.PolygonCoordinates

/-- a polygon with holes: an outer polygon with `n₀` corners and `h` holes, hole `k` with `n k`
corners -/
structure Room (n₀ h : ℕ) (n : Fin h → ℕ) where
  /-- The polygon forming the outer boundary. -/
  outer : Poly n₀
  /-- The boundary polygon of the indexed hole. -/
  hole : ∀ k, Poly (n k)
  hole_inside : ∀ k x, (hole k).On x → Inside outer x
  holes_apart : ∀ k l, k ≠ l → ∀ x, (hole k).On x → ¬ (hole l).On x ∧ ¬ Inside (hole l) x

/-- the closed region: everything on or inside the outer polygon that is not strictly inside a
hole -/
def Room.floor {n₀ h : ℕ} {n : Fin h → ℕ} (A : Room n₀ h n) : Set (ℝ × ℝ) :=
  {x | (A.outer.On x ∨ Inside A.outer x) ∧ ∀ k, ¬ Inside (A.hole k) x}

/-- `G₀` are the guards at corners of the outer polygon, `G₁` those at corners of holes (hole `k`,
corner `i`) -/
def Statement : Prop :=
  ∀ (n₀ h : ℕ) (n : Fin h → ℕ) (A : Room n₀ h n),
    ∃ (G₀ : Finset (Fin n₀)) (G₁ : Finset (Σ k, Fin (n k))),
      G₀.card + G₁.card ≤ (n₀ + ∑ k, n k + h) / 3 ∧
      ∀ x ∈ A.floor, (∃ i ∈ G₀, between (A.outer.v i) x ⊆ A.floor) ∨
        ∃ g ∈ G₁, between ((A.hole g.1).v g.2) x ⊆ A.floor

open Set Filter Topology

section
variable {n₀ h : ℕ} {n : Fin h → ℕ} (A : Room n₀ h n)

/-- the outer polygon runs outside every hole -/
theorem outer_out (k : Fin h) : {x | A.outer.On x} ⊆ {x | ¬ (A.hole k).On x ∧ par (A.hole k) x =
  0} := by
  have apart : ∀ x, A.outer.On x → ¬ (A.hole k).On x := fun x h1 h2 => (A.hole_inside k x h2).1 h1
  -- each edge of the outer polygon lies on one side of hole `k`
  have one : ∀ i, ∀ x ∈ between (A.outer.v i) (A.outer.v (nxt i)), ∀ y ∈ between (A.outer.v i)
    (A.outer.v (nxt i)),
      par (A.hole k) x = 0 → par (A.hole k) y = 0 := by
    intro i x hx y hy h0
    have hc : IsPreconnected (between (A.outer.v i) (A.outer.v (nxt i))) := by
      rw [between_eq]; exact (convex_segment _ _).isPreconnected
    have hd : Disjoint {x | ¬ (A.hole k).On x ∧ par (A.hole k) x = 0}
        {x | ¬ (A.hole k).On x ∧ par (A.hole k) x = 1} := by
      rw [Set.disjoint_left]; rintro z ⟨_, h1⟩ ⟨_, h2⟩; rw [h1] at h2; exact absurd h2 (by decide)
    have hs : between (A.outer.v i) (A.outer.v (nxt i)) ⊆ {x | ¬ (A.hole k).On x ∧ par (A.hole k)
      x = 0} ∪
        {x | ¬ (A.hole k).On x ∧ par (A.hole k) x = 1} := by
      intro z hz
      have h1 := apart z ⟨i, hz⟩
      by_cases h2 : par (A.hole k) z = 1
      · exact .inr ⟨h1, h2⟩
      · exact .inl ⟨h1, (z01 _).1 h2⟩
    rcases hc.subset_or_subset (isOpen_par 0) (isOpen_par 1) hd hs with h1 | h1
    · exact (h1 hy).2
    · have := (h1 hx).2; rw [h0] at this; exact absurd this (by decide)
  have : Nonempty (Fin n₀) := ⟨⟨0, by have := A.outer.three; omega⟩⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => (A.outer.v i).1
  -- the corner farthest to the right
  have h0 : par (A.hole k) (A.outer.v j) = 0 := by
    refine (z01 _).1 fun h1 => ?_
    obtain ⟨⟨i, hi⟩, _⟩ := box h1
    have h2 : (A.hole k).On ((A.hole k).v i) := ⟨i, left_mem _ _⟩
    obtain ⟨⟨l, hl⟩, _⟩ := box ((odd_iff _ _).1 (A.hole_inside k _ h2).2)
    exact absurd (hi.trans hl) (not_lt.2 (hj l))
  have all : ∀ i, par (A.hole k) (A.outer.v i) = 0 :=
    round (A := fun i => par (A.hole k) (A.outer.v i) = 0)
      (fun i hi => one i _ (left_mem _ _) _ (right_mem _ _) hi) h0
  rintro x ⟨i, hi⟩
  exact ⟨apart x ⟨i, hi⟩, one i _ (left_mem _ _) _ hi (all i)⟩

/-- **Every polygon with holes in the sense of `Room` satisfies `VertexGuards.IsRegion`.** The
polygons `C` are the
outer one and the holes, in this order; only their curves matter. -/
theorem Room.isRegion (C : Fin (h + 1) → VertexGuards.Polygon) (h0 : (C 0).carrier = {x |
  A.outer.On x})
    (hs : ∀ k, (C (Fin.succ k)).carrier = {x | (A.hole k).On x}) : VertexGuards.IsRegion C A.floor
      := by
  set I : Set (ℝ × ℝ) := {x | ¬ A.outer.On x ∧ par A.outer x = 1} with hI
  let X : Fin h → Set (ℝ × ℝ) := fun k => {x | ¬ (A.hole k).On x ∧ par (A.hole k) x = 0}
  let U : Set (ℝ × ℝ) := I ∩ ⋂ k, X k
  have oI : IsOpen I := isOpen_par 1
  have oX : ∀ k, IsOpen (X k) := fun k => isOpen_par 0
  have oU : IsOpen U := oI.inter (isOpen_iInter_of_finite oX)
  have UP : U ⊆ A.floor := by
    rintro p ⟨h1, h2⟩
    refine ⟨.inr ((inside_iff _ _).2 h1), fun k h3 => ?_⟩
    have := ((inside_iff _ _).1 h3).2
    rw [(mem_iInter.1 h2 k).2] at this; exact absurd this (by decide)
  have hclosed : IsClosed A.floor := by
    have : A.floor = {x | ¬ A.outer.On x ∧ par A.outer x = 0}ᶜ ∩
        ⋂ k, {x | ¬ (A.hole k).On x ∧ par (A.hole k) x = 1}ᶜ := by
      ext p
      simp only [Room.floor, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
      refine and_congr ?_ (forall_congr' fun k => not_congr (inside_iff _ _))
      constructor
      · rintro (h1 | h1) ⟨h2, h3⟩
        · exact h2 h1
        · have := (odd_iff _ _).1 h1.2; rw [h3] at this; exact absurd this (by decide)
      · intro h1
        by_contra h2; push Not at h2
        exact h1 (not_inside h2.1 h2.2)
    rw [this]
    exact (isOpen_par 0).isClosed_compl.inter (isClosed_iInter fun k => (isOpen_par
      1).isClosed_compl)
  -- every point of the region is a limit of points of `U`
  have PU : A.floor ⊆ closure U := by
    rintro p ⟨h1, h2⟩
    have ev : (∃ᶠ q in 𝓝 p, q ∈ I) → (∀ k, ∀ᶠ q in 𝓝 p, q ∈ X k) → p ∈ closure U := by
      intro h3 h4
      rw [mem_closure_iff_frequently]
      exact (h3.and_eventually (eventually_all.2 h4)).mono fun q hq => ⟨hq.1, mem_iInter.2 hq.2⟩
    rcases h1 with h1 | h1
    · refine ev ?_ fun k => (oX k).mem_nhds (outer_out A k h1)
      exact mem_closure_iff_frequently.1 (touches 1 h1)
    · have h1' := (inside_iff _ _).1 h1
      by_cases h3 : ∃ k, (A.hole k).On p
      · obtain ⟨k, hk⟩ := h3
        have h4 : ∃ᶠ q in 𝓝 p, q ∈ X k := mem_closure_iff_frequently.1 (touches 0 hk)
        have h5 : ∀ l, l ≠ k → ∀ᶠ q in 𝓝 p, q ∈ X l := fun l hl =>
          (oX l).mem_nhds (not_inside (A.holes_apart k l hl.symm p hk).1 (h2 l))
        have h6 : ∀ᶠ q in 𝓝 p, ∀ l, l ≠ k → q ∈ X l := by
          refine eventually_all.2 fun l => ?_
          by_cases hl : l = k
          · exact .of_forall fun q h => absurd hl h
          · exact (h5 l hl).mono fun q hq _ => hq
        rw [mem_closure_iff_frequently]
        refine (h4.and_eventually (h6.and (oI.mem_nhds h1'))).mono fun q hq => ⟨hq.2.2,
          mem_iInter.2 fun l => ?_⟩
        by_cases hl : l = k
        · subst hl; exact hq.1
        · exact hq.2.1 l hl
      · push Not at h3
        exact subset_closure ⟨h1', mem_iInter.2 fun k => not_inside (h3 k) (h2 k)⟩
  have Uint : U ⊆ interior A.floor := interior_maximal UP oU
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the polygons do not meet
    intro i j
    refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j <;> intro hij <;>
      rw [Set.disjoint_left] <;> intro p <;> simp only [h0, hs]
    · exact absurd rfl hij
    · exact fun h1 h2 => (A.hole_inside l p h2).1 h1
    · exact fun h1 h2 => (A.hole_inside k p h1).1 h2
    · exact fun h1 => (A.holes_apart k l (fun h => hij (by rw [h])) p h1).1
  · -- bounded and closed
    refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
    have : Nonempty (Fin n₀) := ⟨⟨0, by have := A.outer.three; omega⟩⟩
    obtain ⟨a, ha⟩ := Finite.exists_min fun i => (A.outer.v i).1
    obtain ⟨b, hb⟩ := Finite.exists_max fun i => (A.outer.v i).1
    obtain ⟨a', ha'⟩ := Finite.exists_min fun i => (A.outer.v i).2
    obtain ⟨b', hb'⟩ := Finite.exists_max fun i => (A.outer.v i).2
    have hbox : ∀ i, A.outer.v i ∈ Icc (A.outer.v a).1 (A.outer.v b).1 ×ˢ Icc (A.outer.v a').2
      (A.outer.v b').2 :=
      fun i => ⟨⟨ha i, hb i⟩, ha' i, hb' i⟩
    refine (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (A.outer.v a).1 (A.outer.v b).1 ×ˢ Icc (A.outer.v a').2 (A.outer.v
        b').2)).isBounded.subset ?_
    rintro p ⟨h1 | h1, _⟩
    · obtain ⟨i, hi⟩ := h1
      rw [between_eq] at hi
      exact ((convex_Icc _ _).prod (convex_Icc _ _)).segment_subset (hbox _) (hbox _) hi
    · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, l, hl⟩ := box ((inside_iff _ _).1 h1).2
      exact ⟨⟨(ha j).trans hj, hi.le.trans (hb i)⟩, (ha' l).trans hl, hk.le.trans (hb' k)⟩
  · -- closure of the interior
    exact (hclosed.closure_subset_iff.2 interior_subset).antisymm (PU.trans (closure_mono Uint))
  · -- the boundary
    rw [hclosed.frontier_eq]
    ext p
    have hC : p ∈ (⋃ i, (C i).carrier) ↔ A.outer.On p ∨ ∃ k, (A.hole k).On p := by
      rw [mem_iUnion, Fin.exists_fin_succ, h0]; simp only [hs, mem_ofPred_eq]
    rw [hC]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3; push Not at h3
      refine h2 (Uint ⟨(inside_iff _ _).1 (h1.1.resolve_left h3.1), mem_iInter.2 fun k => ?_⟩)
      exact not_inside (h3.2 k) (h1.2 k)
    · rintro (h1 | ⟨k, h1⟩)
      · refine ⟨⟨.inl h1, fun k h2 => ?_⟩, fun h2 => ?_⟩
        · have := (outer_out A k h1).2
          rw [((inside_iff _ _).1 h2).2] at this; exact absurd this (by decide)
        · have h3 := mem_closure_iff_frequently.1 (touches 0 h1)
          obtain ⟨q, q1, q2⟩ := (h3.and_eventually (isOpen_interior.mem_nhds h2)).exists
          rcases (interior_subset q2).1 with h4 | h4
          · exact q1.1 h4
          · have := ((inside_iff _ _).1 h4).2; rw [q1.2] at this; exact absurd this (by decide)
      · refine ⟨⟨.inr (A.hole_inside k p h1), fun l h2 => ?_⟩, fun h2 => ?_⟩
        · by_cases hl : l = k
          · subst hl; exact h2.1 h1
          · exact (A.holes_apart k l (fun h => hl h.symm) p h1).2 h2
        · have h3 := mem_closure_iff_frequently.1 (touches 1 h1)
          obtain ⟨q, q1, q2⟩ := (h3.and_eventually (isOpen_interior.mem_nhds h2)).exists
          exact (interior_subset q2).2 k ((inside_iff _ _).2 q1)

end

/-- **Version B follows from `VertexGuards.MainStatement`.** -/
theorem statement_of_main (M : VertexGuards.MainStatement) : Statement := by
  intro n₀ h n A
  obtain ⟨C₀, a1, a2, _, a3⟩ := A.outer.toPkg
  choose C b1 b2 _ b3 using fun k => (A.hole k).toPkg
  obtain ⟨G, g1, g2, g3⟩ := M h (Fin.cons C₀ C) A.floor
    (A.isRegion _ (by simpa using a3) (fun k => by simpa using b3 k))
  let pt : Fin n₀ ⊕ (Σ k, Fin (n k)) → ℝ × ℝ := Sum.elim A.outer.v fun i => (A.hole i.1).v i.2
  have : ∀ g ∈ G, ∃ s, g = pt s := by
    intro g hg
    obtain ⟨i, j, hj⟩ := g1 g hg
    revert j
    refine Fin.cases ?_ (fun k => ?_) i
    · intro j hj
      obtain ⟨i, hi⟩ := a2 j
      exact ⟨.inl i, hj.trans hi⟩
    · intro j hj
      obtain ⟨i, hi⟩ := b2 k j
      exact ⟨.inr ⟨k, i⟩, hj.trans hi⟩
  choose f hf using this
  classical
  let T := G.attach.image fun g => f g.val g.property
  refine ⟨T.toLeft, T.toRight, ?_, ?_⟩
  · rw [Finset.card_toLeft_add_card_toRight]
    refine (Finset.card_image_le.trans_eq G.card_attach).trans (g2.trans_eq ?_)
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, a1, b1]
  · intro x hx
    obtain ⟨g, hg, hs⟩ := g3 x hx
    have h1 : f g hg ∈ T := Finset.mem_image.2 ⟨⟨g, hg⟩, Finset.mem_attach _ _, rfl⟩
    have h2 := hf g hg
    rw [← between_eq, h2] at hs
    generalize f g hg = s at h1 hs
    rcases s with i | i
    · exact .inl ⟨i, Finset.mem_toLeft.2 h1, hs⟩
    · exact .inr ⟨i, Finset.mem_toRight.2 h1, hs⟩

/-- **The theorem, version B**, from the final theorem -/
theorem statement_true : Statement := statement_of_main VertexGuards.art_gallery_corner_guards

end VertexGuards.InteriorForm
