/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Audit.OwnPolygon

/-! # The theorem with other definitions, version A

*Let `P` be a bounded set in the plane that is the closure of its inner points, and let its
boundary consist
of `h + 1` pairwise disjoint simple polygons with `n` corners altogether. Then at most `⌊(n + h) /
3⌋` of
these corners see all of `P`. A corner `g` sees `x` if every point `(1 - t) g + t x` with `0 ≤ t ≤
1` lies in
`P`.*

The definitions are written out with the Euclidean distance (disks) and with explicit points. They
use neither
Mathlib's topology nor its segments nor cyclic numbers. The bound is the floor of a real number. A
guard is
given by its number (polygon `k`, corner `i`), so corners are counted.

`region_iff` compares the regions with those of `VertexGuards.IsRegion`. `statement_of_main` and
`main_of_statement` prove that this version and `VertexGuards.MainStatement` follow from each
other; the proofs do
not use that one of them is true. Only `statement_true` uses the final theorem
`VertexGuards.art_gallery_corner_guards`.

The distance and topology comparisons adapt `Audit/OwnTheoremA.lean` from the earlier
orthogonal-polygon formalization credited in `formalization.yaml`. -/

@[expose] public section

namespace VertexGuards.BoundaryForm
open VertexGuards.PolygonCoordinates

/-- the Euclidean distance in the plane -/
noncomputable def d (p q : ℝ × ℝ) : ℝ := √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- The region fits inside some disk centered at the origin. -/
def Bounded (P : Set (ℝ × ℝ)) : Prop := ∃ R : ℝ, ∀ p ∈ P, d p (0, 0) ≤ R
/-- a small disk around `p` lies in `P` -/
def InnerPoint (P : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Prop := ∃ ε > 0, ∀ q, d p q < ε → q ∈ P
/-- every disk around `p` meets `S` -/
def Touches (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Prop := ∀ ε > 0, ∃ q ∈ S, d p q < ε
/-- every disk around `p` has a point in `P` and a point not in `P` -/
def BoundaryPoint (P : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Prop :=
  ∀ ε > 0, (∃ q ∈ P, d p q < ε) ∧ ∃ q, q ∉ P ∧ d p q < ε

/-- `P` is a closed region bounded by the pairwise disjoint simple polygons `p 0, .., p h`. -/
structure RegionBoundedBy (P : Set (ℝ × ℝ)) {h : ℕ} {n : Fin (h + 1) → ℕ} (p : ∀ k, Poly (n k)) :
  Prop where
  bounded : Bounded P
  closure_of_interior : ∀ x, x ∈ P ↔ Touches {q | InnerPoint P q} x
  apart : ∀ k l, k ≠ l → ∀ x, (p k).On x → ¬ (p l).On x
  boundary : ∀ x, BoundaryPoint P x ↔ ∃ k, (p k).On x

/-- The coordinate statement of the vertex-guard bound for a polygonal region. -/
def Statement : Prop :=
  ∀ (h : ℕ) (n : Fin (h + 1) → ℕ) (p : ∀ k, Poly (n k)) (P : Set (ℝ × ℝ)), RegionBoundedBy P p →
    ∃ G : Finset (Σ k, Fin (n k)),
      (G.card : ℤ) ≤ ⌊(((∑ k, n k : ℕ) : ℝ) + h) / 3⌋ ∧
      ∀ x ∈ P, ∃ g ∈ G, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        ((1 - t) * ((p g.1).v g.2).1 + t * x.1, (1 - t) * ((p g.1).v g.2).2 + t * x.2) ∈ P

/-! ## Mathlib's definitions mean the same -/
open Set

theorem dist_le_d (p q : ℝ × ℝ) : dist p q ≤ d p q := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le (Real.abs_le_sqrt (by nlinarith [sq_nonneg (p.2 - q.2)]))
    (Real.abs_le_sqrt (by nlinarith [sq_nonneg (p.1 - q.1)]))

theorem d_le_dist (p q : ℝ × ℝ) : d p q ≤ 2 * dist p q := by
  have h1 : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
  have h2 : |p.2 - q.2| ≤ dist p q := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
  have h3 : (0 : ℝ) ≤ dist p q := dist_nonneg
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  have h4 := sq_le_sq' (by linarith [abs_nonneg (p.1 - q.1)]) h1
  have h5 := sq_le_sq' (by linarith [abs_nonneg (p.2 - q.2)]) h2
  rw [sq_abs] at h4 h5
  nlinarith [sq_nonneg (dist p q)]

theorem innerPoint_iff {P : Set (ℝ × ℝ)} {p : ℝ × ℝ} : InnerPoint P p ↔ p ∈ interior P := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  constructor
  · rintro ⟨ε, h1, h2⟩
    refine ⟨ε / 2, by linarith, fun q hq => h2 q ?_⟩
    have := d_le_dist p q
    rw [Metric.mem_ball, dist_comm] at hq; linarith
  · rintro ⟨ε, h1, h2⟩
    refine ⟨ε, h1, fun q hq => h2 ?_⟩
    rw [Metric.mem_ball, dist_comm]; exact (dist_le_d p q).trans_lt hq

theorem touches_iff {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} : Touches S p ↔ p ∈ closure S := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε h1; obtain ⟨q, h2, h3⟩ := h ε h1; exact ⟨q, h2, (dist_le_d p q).trans_lt h3⟩
  · intro h ε h1; obtain ⟨q, h2, h3⟩ := h (ε / 2) (by linarith)
    exact ⟨q, h2, by linarith [d_le_dist p q]⟩

theorem boundaryPoint_iff {P : Set (ℝ × ℝ)} {p : ℝ × ℝ} : BoundaryPoint P p ↔ p ∈ frontier P := by
  rw [frontier_eq_closure_inter_closure, mem_inter_iff, ← touches_iff, ← touches_iff]
  exact ⟨fun h => ⟨fun ε h1 => (h ε h1).1, fun ε h1 => (h ε h1).2⟩, fun h ε h1 => ⟨h.1 ε h1, h.2 ε
    h1⟩⟩

theorem inner_eq (P : Set (ℝ × ℝ)) : {q | InnerPoint P q} = interior P := by ext q; exact
  innerPoint_iff

/-- **`RegionBoundedBy` and `VertexGuards.IsRegion` are equivalent**, for polygons with the same
curves. The final
theorem is not used here. -/
theorem region_iff {h : ℕ} {n : Fin (h + 1) → ℕ} (p : ∀ k, Poly (n k)) (C : Fin (h + 1) →
  VertexGuards.Polygon)
    (hC : ∀ k, (C k).carrier = {x | (p k).On x}) (P : Set (ℝ × ℝ)) :
    RegionBoundedBy P p ↔ VertexGuards.IsRegion C P := by
  have hU : (⋃ k, (C k).carrier) = {x | ∃ k, (p k).On x} := by ext x; simp [hC]
  constructor
  · intro H
    have hcl : closure (interior P) = P := by
      ext x; rw [← touches_iff, ← inner_eq]; exact (H.closure_of_interior x).symm
    refine ⟨fun k l hkl => ?_, ?_, hcl, ?_⟩
    · rw [hC, hC, Set.disjoint_left]; exact fun x => H.apart k l hkl x
    · obtain ⟨R, hR⟩ := H.bounded
      exact Metric.isCompact_of_isClosed_isBounded (hcl ▸ isClosed_closure)
        ((Metric.isBounded_closedBall (x := ((0, 0) : ℝ × ℝ)) (r := R)).subset fun p hp =>
          Metric.mem_closedBall.2 ((dist_le_d _ _).trans (hR p hp)))
    · rw [hU]; ext x; rw [← boundaryPoint_iff]; exact H.boundary x
  · intro H
    refine ⟨?_, fun x => ?_, fun k l hkl x h1 h2 => ?_, fun x => ?_⟩
    · obtain ⟨R, hR⟩ := H.compact.isBounded.subset_closedBall (0, 0)
      exact ⟨2 * R, fun p hp => (d_le_dist _ _).trans
      (by linarith [Metric.mem_closedBall.1 (hR hp)])⟩
    · rw [touches_iff, inner_eq, H.regular]
    · have := H.disjoint k l hkl
      rw [hC, hC, Set.disjoint_left] at this
      exact this h1 h2
    · rw [boundaryPoint_iff, H.boundary, hU]; rfl

/-- the two forms of the bound are the same: the floor of a real number, and the division of natural
numbers -/
theorem bound_iff (g n h : ℕ) : (g : ℤ) ≤ ⌊((n : ℝ) + h) / 3⌋ ↔ g ≤ (n + h) / 3 := by
  rw [Int.le_floor, Nat.le_div_iff_mul_le (by norm_num), le_div_iff₀ (by norm_num)]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

/-- **Version A follows from `VertexGuards.MainStatement`.** -/
theorem statement_of_main (M : VertexGuards.MainStatement) : Statement := by
  intro h n p P H
  choose C a1 a2 a3 a4 using fun k => (p k).toPkg
  obtain ⟨G, g1, g2, g3⟩ := M h C P ((region_iff p C a4 P).1 H)
  have : ∀ g ∈ G, ∃ i : Σ k, Fin (n k), g = (p i.1).v i.2 := by
    intro g hg
    obtain ⟨k, j, hj⟩ := g1 g hg
    obtain ⟨i, hi⟩ := a2 k j
    exact ⟨⟨k, i⟩, hj.trans hi⟩
  choose f hf using this
  classical
  refine ⟨G.attach.image fun g => f g.val g.property, ?_, ?_⟩
  · rw [bound_iff]
    refine (Finset.card_image_le.trans_eq G.card_attach).trans ?_
    simpa only [a1] using g2
  · intro x hx
    obtain ⟨g, hg, hs⟩ := g3 x hx
    refine ⟨f g hg, Finset.mem_image.2 ⟨⟨g, hg⟩, Finset.mem_attach _ _, rfl⟩, fun t h0 h1 => ?_⟩
    rw [← hf g hg]
    exact hs (by rw [← between_eq]; exact ⟨t, h0, h1, rfl⟩)

/-- Conversely, `VertexGuards.MainStatement` follows from version A. -/
theorem main_of_statement (S : Statement) : VertexGuards.MainStatement := by
  intro h C P H
  choose p a2 a3 a4 using fun k => ofPkg (C k)
  obtain ⟨G, g2, g3⟩ := S h (fun k => (C k).N) p P ((region_iff p C a4 P).2 H)
  classical
  refine ⟨G.image fun g => (p g.1).v g.2, ?_, Finset.card_image_le.trans ((bound_iff _ _ _).1 g2),
    ?_⟩
  · intro g hg
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨j, hj⟩ := a3 i.1 i.2
    exact ⟨i.1, j, hj.symm⟩
  · intro x hx
    obtain ⟨g, hg, hs⟩ := g3 x hx
    refine ⟨_, Finset.mem_image_of_mem _ hg, ?_⟩
    rw [← between_eq]
    rintro _ ⟨t, h0, h1, rfl⟩
    exact hs t h0 h1

theorem statement_iff_main : Statement ↔ VertexGuards.MainStatement := ⟨main_of_statement,
  statement_of_main⟩

/-- **The theorem, version A**, from the final theorem -/
theorem statement_true : Statement := statement_of_main VertexGuards.art_gallery_corner_guards

end VertexGuards.BoundaryForm
