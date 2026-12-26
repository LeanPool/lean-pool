/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Count
public import Mathlib.Topology.Connected.TotallyDisconnected

/-! # The connected components of the region, and the number of triangles in general

The pieces of a triangulation are the connected components of the region (`card_components`). With
`k` pieces, `n` corners, and `L` polygons there are `F` triangles, where `F + 4 k = n + 2 L`
(`count_pieces`). -/

@[expose] public section

open Filter Topology

namespace VertexGuards

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Tiling

variable {O : Loops V} {I : Finset V} {T : Tiling O.p (O.W I)}

/-- all pieces -/
noncomputable def pieces (T : Tiling O.p (O.W I)) : Finset (Finset (V × V)) := T.D.image T.comp

omit [Fintype V] in
theorem mem_pieces {B : Finset (V × V)} :
    B ∈ T.pieces ↔ ∃ d ∈ T.D, T.comp d = B := Finset.mem_image

omit [Fintype V] in
theorem piece_part [Finite V] {B : Finset (V × V)} (h : B ∈ T.pieces) : T.Part B := by
  classical
  obtain ⟨d, _, rfl⟩ := mem_pieces.1 h; exact part_comp T d

omit [Fintype V] in
theorem piece_ne [Finite V] {B : Finset (V × V)} (h : B ∈ T.pieces) : B.Nonempty := by
  classical
  obtain ⟨d, hd, rfl⟩ := mem_pieces.1 h; exact ⟨d, self_comp hd⟩

omit [Fintype V] in
theorem piece_eq [Finite V] {B : Finset (V × V)} (h : B ∈ T.pieces) {d : V × V}
    (hd : d ∈ B) : T.comp d = B := by
  classical
  obtain ⟨e, _, rfl⟩ := mem_pieces.1 h; exact comp_eq hd

/-- a piece is a connected triangulation of its own -/
theorem piece_conn (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) {B : Finset (V × V)}
    (h : B ∈ T.pieces) : ((piece_part h).tiling hI hr).Conn := by
  intro d hd
  have hd : d ∈ B := hd
  refine Finset.Subset.antisymm (part_comp _ d).sub fun e he => ?_
  have he : e ∈ T.comp d := by rw [piece_eq h hd]; exact he
  refine (comp_ind (q := fun e => e ∈ B ∧ e ∈ ((piece_part h).tiling hI hr).comp d) ⟨hd, self_comp
    hd⟩
    (fun e _ h1 => ⟨(piece_part h).rho e h1.1, (part_comp _ d).rho e h1.2⟩)
    (fun e _ hs h1 => ?_) e he).2
  have h2 := (piece_part h).lk e h1.1 hs
  exact ⟨h2, (part_comp ((piece_part h).tiling hI hr) d).lk e h1.2 h2⟩

omit [Fintype V] in
theorem pieces_disjoint [Finite V] {B B' : Finset (V × V)} (h : B ∈ T.pieces)
    (h' : B' ∈ T.pieces) (hne : B ≠ B') : Disjoint B B' := by
  classical
  rw [Finset.disjoint_left]
  intro d hd hd'
  exact hne (by rw [← piece_eq h hd, piece_eq h' hd'])

/-- a corner lies in only one piece -/
theorem piece_unique (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) {B B' : Finset (V × V)}
    (hB : B ∈ T.pieces) (hB' : B' ∈ T.pieces) {v : V} (h1 : v ∈ crn B) (h2 : v ∈ crn B') : B = B'
      := by
  by_contra hne
  exact Finset.disjoint_left.1 (pieces_disjoint hB hB' hne) (((piece_part hB).wall_iff hI hr).2 h1)
    (((piece_part hB').wall_iff hI hr).2 h2)

theorem exists_piece (hr : Rim O.p (O.W I)) {v : V} (h : v ∈ I) : ∃ B ∈ T.pieces, v ∈ crn B :=
  ⟨_, mem_pieces.2 ⟨_, wall_D T hr h, rfl⟩, mem_crn.2 ⟨_, self_comp (wall_D T hr h), rfl⟩⟩

omit [Fintype V] in
theorem sum_sides [Finite V] (T : Tiling O.p (O.W I)) : T.D.card = ∑ B ∈ T.pieces, B.card := by
  classical
  refine Eq.trans ?_ (Finset.card_biUnion (t := fun B => B) fun B hB B' hB' hne =>
    pieces_disjoint hB hB' hne)
  congr 1
  ext d
  rw [Finset.mem_biUnion]
  refine ⟨fun h => ⟨_, mem_pieces.2 ⟨d, h, rfl⟩, self_comp h⟩, ?_⟩
  rintro ⟨B, hB, hd⟩; exact (piece_part hB).sub hd

/-- every corner is counted in exactly one piece -/
theorem sum_corners (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (T : Tiling O.p (O.W I)) :
    I.card = ∑ B ∈ T.pieces, (crn B).card := by
  rw [← Finset.card_biUnion fun B hB B' hB' hne =>
    Finset.disjoint_left.2 fun v h1 h2 => hne (piece_unique hI hr hB hB' h1 h2)]
  congr 1
  ext v
  rw [Finset.mem_biUnion]
  refine ⟨exists_piece hr, ?_⟩
  rintro ⟨B, hB, h⟩; exact (piece_part hB).crn_sub hr h

/-- every polygon is counted in exactly one piece -/
theorem sum_polygons (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (T : Tiling O.p (O.W I))
    {ι : Type*} [DecidableEq ι] (f : V → ι) (hf' : O.Same fun u v => f u = f v) :
    (I.image f).card = ∑ B ∈ T.pieces, ((crn B).image f).card := by
  rw [← Finset.card_biUnion fun B hB B' hB' hne => Finset.disjoint_left.2 fun l h1 h2 => ?_]
  · congr 1
    ext l
    rw [Finset.mem_biUnion]
    constructor
    · intro h
      obtain ⟨v, hv', rfl⟩ := Finset.mem_image.1 h
      obtain ⟨B, hB, h1⟩ := exists_piece (T := T) hr hv'
      exact ⟨B, hB, Finset.mem_image_of_mem f h1⟩
    · rintro ⟨B, hB, h⟩
      exact Finset.image_subset_image ((piece_part hB).crn_sub hr) h
  · obtain ⟨v, h3, h4⟩ := Finset.mem_image.1 h1
    obtain ⟨v', h3', h4'⟩ := Finset.mem_image.1 h2
    have h5 := hf' (fun v => v ∈ crn B) (fun v => propext ((piece_part hB).crn_inv hI hr v)) v v'
      (h4.trans h4'.symm)
    have h6 : v' ∈ crn B := by rw [← h5]; exact h3
    exact hne (piece_unique hI hr hB hB' h6 h3')

/-- **The number `F` of triangles**: `F + 4 k = n + 2 L` for `k` pieces, `n` corners, `L` polygons.
Here `T.D.card = 3 F`. -/
theorem count_pieces (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (T : Tiling O.p (O.W I))
    {ι : Type*} [DecidableEq ι] (f : V → ι)
    (hf : ∀ v, f (O.σ v) = f v) (hf' : O.Same fun u v => f u = f v) :
    T.D.card + 12 * T.pieces.card = 6 * (I.image f).card + 3 * I.card := by
  have c0 : ∀ B ∈ T.pieces, B.card + 12 = 6 * ((crn B).image f).card + 3 * (crn B).card := by
    intro B hB
    have hP := piece_part hB
    obtain ⟨d, hd⟩ := piece_ne hB
    exact count (hP.crn_inv hI hr) (hP.rim hI hr) (hP.tiling hI hr) (piece_conn hI hr hB)
      ⟨d.1, mem_crn.2 ⟨d, hd, rfl⟩⟩ f hf hf'
  have c4 := Finset.sum_congr rfl c0
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ←
    sum_sides,
    ← sum_corners hI hr, ← sum_polygons hI hr T f hf', Finset.sum_const, smul_eq_mul] at c4
  omega

omit [Fintype V] in
/-- a piece is connected as a set of points -/
theorem fill_conn [Finite V] {d0 : V × V} : IsPreconnected (T.fill (T.comp d0)) := by
  classical
  refine IsPreconnected.biUnion_of_reflTransGen (t := (T.comp d0 : Set (V × V))) (s := T.cl)
    (fun d _ => (convex_cTri _ _ _).isPreconnected) fun d hd e he => ?_
  have hd := Finset.mem_coe.1 hd
  have h1 : e ∈ T.comp d := by rw [comp_eq hd]; exact Finset.mem_coe.1 he
  have h2 := (mem_comp.1 h1).2
  clear h1 he
  induction h2 with
  | refl => exact .refl
  | @tail b c h3 h4 ih =>
    have hb : b ∈ T.comp d0 := by rw [← comp_eq hd]; exact mem_comp.2 ⟨h4.1, h3⟩
    refine ih.tail ⟨?_, Finset.mem_coe.2 hb⟩
    obtain ⟨h5, h6, h7 | h7⟩ := h4
    · subst h7; exact ⟨O.p b.1, left_mem_cTri (T.pos b h5), by
        rw [cl_rho h5]; exact left_mem_cTri (T.pos b h5)⟩
    · subst h7; exact ⟨O.p b.1, left_mem_cTri (T.pos b h5), mid_mem_cTri (T.pos _ h6)⟩

/-- **The pieces of the triangulation are the connected components of the region.** -/
theorem card_components (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (T : Tiling O.p (O.W
  I)) :
    Nat.card (ConnectedComponents (T.fill T.D)) = T.pieces.card := by
  classical
  let K := {B // B ∈ T.pieces}
  let _ : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  have h1 : ∀ x : T.fill T.D, ∃ B : K, x.1 ∈ T.fill B.1 := by
    rintro ⟨x, hx⟩
    obtain ⟨d, hd, h⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨⟨_, mem_pieces.2 ⟨d, hd, rfl⟩⟩, Set.mem_iUnion₂.2 ⟨d, self_comp hd, h⟩⟩
  have huniq : ∀ (B B' : K) (x : Pt), x ∈ T.fill B.1 → x ∈ T.fill B'.1 → B = B' := by
    rintro ⟨B, hB⟩ ⟨B', hB'⟩ x hx hx'
    obtain ⟨d, hd, rfl⟩ := mem_pieces.1 hB
    obtain ⟨d', hd', rfl⟩ := mem_pieces.1 hB'
    by_contra hne
    exact Set.disjoint_left.1 (comp_disjoint hI hr fun e => hne (Subtype.ext e)) hx hx'
  choose φ hφ using h1
  have hc : Continuous φ := by
    rw [continuous_iff_isClosed]
    intro s _
    have : φ ⁻¹' s = ⋃ B ∈ s, Subtype.val ⁻¹' T.fill B.1 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
      exact ⟨fun h => ⟨_, h, hφ x⟩, fun ⟨B, hB, h⟩ => by rw [huniq _ _ _ (hφ x) h]; exact hB⟩
    rw [this]
    exact s.toFinite.isClosed_biUnion fun B _ => (T.isClosed_fill B.1).preimage
      continuous_subtype_val
  have hsub : ∀ B : K, T.fill B.1 ⊆ T.fill T.D := fun B x hx => by
    obtain ⟨d, hd, h⟩ := Set.mem_iUnion₂.1 hx
    exact Set.mem_iUnion₂.2 ⟨d, (piece_part B.2).sub hd, h⟩
  have hb : Function.Bijective hc.connectedComponentsLift := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with | _ x
      induction b using Quotient.inductionOn with | _ y
      intro h
      have h : φ x = φ y := h
      have hp : IsPreconnected (Subtype.val ⁻¹' T.fill (φ x).1 : Set (T.fill T.D)) := by
        have h2 : IsPreconnected (T.fill (φ x).1) := by
          obtain ⟨d, hd, e⟩ := mem_pieces.1 (φ x).2
          rw [← e]; exact fill_conn
        refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
        rw [Subtype.image_preimage_coe, Set.inter_eq_right.2 (hsub _)]; exact h2
      have h3 := hp.subset_connectedComponent (x := y) (by
        change y.1 ∈ T.fill (φ x).1; rw [h]; exact hφ y) (hφ x)
      exact ConnectedComponents.coe_eq_coe'.2 h3
    · intro B
      obtain ⟨d, hd⟩ := piece_ne B.2
      have hdD := (piece_part B.2).sub hd
      have hx : O.p d.1 ∈ T.fill B.1 := Set.mem_iUnion₂.2 ⟨d, hd, left_mem_cTri (T.pos d hdD)⟩
      exact ⟨ConnectedComponents.mk ⟨_, hsub B hx⟩, huniq _ _ _ (hφ _) hx⟩
  rw [Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_eq_fintype_card, Fintype.card_coe]

end Tiling

end VertexGuards
