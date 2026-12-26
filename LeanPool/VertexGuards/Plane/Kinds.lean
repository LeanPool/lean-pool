/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Count

/-! # Outer polygons and holes

The signed number of edges of one directed polygon below a point is 0 or 1 almost everywhere
(`Outer`), or 0 or -1 (`Hole`). In a connected triangulation exactly one polygon is of the first
kind (`one_outer`): this gives the outer curve of the complex in
Lemma 3.2. -/

@[expose] public section

open Filter Topology

namespace VertexGuards

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem wind_W (O : Loops V) (J : Finset V) (x : Pt) :
    wind O.p (ind (O.W J)) x = ∑ v ∈ J, (cr (O.p v) (O.p (O.σ v)) x : ℚ) := by
  rw [wind_ind, Loops.W, Finset.sum_image fun _ _ _ _ e => (Prod.mk.inj e).1]

namespace Loops

variable (O : Loops V) {J : Finset V}

/-- all corners in `J` lie on one polygon -/
def One (J : Finset V) : Prop := O.Same fun u v => u ∈ J ∧ v ∈ J

/-- the polygon runs counterclockwise: the number is 1 inside and 0 outside -/
def Outer (J : Finset V) : Prop :=
  ∀ᶠ x in Al, wind O.p (ind (O.W J)) x = 0 ∨ wind O.p (ind (O.W J)) x = 1

/-- the polygon runs clockwise: the number is -1 inside and 0 outside -/
def Hole (J : Finset V) : Prop :=
  ∀ᶠ x in Al, wind O.p (ind (O.W J)) x = 0 ∨ wind O.p (ind (O.W J)) x = -1

/-- every polygon is of one of the two kinds -/
theorem outer_or_hole (hJ : ∀ v, O.σ v ∈ J ↔ v ∈ J) (hne : J.Nonempty) (h1 : O.One J) :
    O.Outer J ∨ O.Hole J := by
  let w := wind O.p (ind (O.W J))
  have hlc : LC w O.trᶜ := (wind_lc O.inj (O.cyc hJ)).mono fun z hz h => hz (O.trace_sub _ h)
  obtain ⟨g, hg, hg'⟩ := O.left_const hlc
  obtain ⟨v0, hv0⟩ := hne
  -- the values on both sides of the edges of `J`
  have hs : ∀ v ∈ J, ∀ m ∈ openSegment ℝ (O.p v) (O.p (O.σ v)),
      (∀ᶠ y in GmL (O.p v) (O.p (O.σ v)) m, w y = g v0) ∧
      ∀ᶠ y in GmL (O.p (O.σ v)) (O.p v) m, w y = g v0 - 1 := by
    intro v hv m hm
    have e := h1 g hg v v0 ⟨hv, hv0⟩
    have k := hg' v m hm
    obtain ⟨r, h2, h3⟩ := O.jump hJ hm
    rw [ite_eq_left hv] at h3
    have := gmL_neBot (O.pne v) (ccw_seg (openSegment_subset_segment _ _ _ hm)).ge
    have h4 : g v = r + 1 := gm_unique k h3
    rw [← e]
    refine ⟨k, ?_⟩
    rw [h4, add_sub_cancel_right]; exact h2
  let q : Pt → Prop := fun y => w y = g v0 ∨ w y = g v0 - 1
  have hq : LC q (Set.range O.p)ᶜ := by
    intro z hz
    by_cases hz' : z ∈ O.tr
    · obtain ⟨v, hv⟩ := O.off_corners hz hz'
      by_cases hvJ : v ∈ J
      · obtain ⟨h2, h3⟩ := hs v hvJ z hv
        refine ⟨True, ?_⟩
        rw [gm_split (O.pne v)]
        refine mem_sup.2 ⟨?_, ?_⟩
        · filter_upwards [h2] with y h4
          exact propext ⟨fun _ => trivial, fun _ => .inl h4⟩
        · filter_upwards [h3] with y h4
          exact propext ⟨fun _ => trivial, fun _ => .inr h4⟩
      · obtain ⟨r, h2, h3⟩ := O.jump hJ hv
        rw [ite_eq_right hvJ, add_zero] at h3
        refine ⟨r = g v0 ∨ r = g v0 - 1, ?_⟩
        rw [gm_split (O.pne v)]
        refine mem_sup.2 ⟨?_, ?_⟩
        · filter_upwards [h3] with y h4
          change (w y = g v0 ∨ w y = g v0 - 1) = _
          rw [show w y = r from h4]
        · filter_upwards [h2] with y h4
          change (w y = g v0 ∨ w y = g v0 - 1) = _
          rw [show w y = r from h4]
    · obtain ⟨r, h2⟩ := hlc z hz'
      refine ⟨r = g v0 ∨ r = g v0 - 1, ?_⟩
      filter_upwards [h2] with y h4
      change (w y = g v0 ∨ w y = g v0 - 1) = _
      rw [h4]
  obtain ⟨M, hM⟩ := exists_left O.p
  have ho : IsOpen {x : Pt | x.1 < M} := isOpen_lt continuous_fst continuous_const
  have hne' : {x : Pt | x.1 < M}.Nonempty := ⟨(M - 1, 0), by change M - 1 < M; linarith⟩
  have hsub : {x : Pt | x.1 < M} ⊆ (Set.range O.p)ᶜ := by
    rintro x hx ⟨v, rfl⟩
    have hx : (O.p v).1 < M := hx
    linarith [hM v]
  obtain ⟨A, hA⟩ := LC.on hq (conn_compl (Set.finite_range O.p)) (hne'.mono hsub)
  have h3 : ∀ᶠ y in Al, ∀ z ∈ Set.range O.p, y ≠ z :=
    (eventually_countable_ball (Set.finite_range O.p).countable).2 fun z _ => ae_ne z
  have hA' : ∀ᶠ y in Al, q y = A := by
    filter_upwards [hA, h3] with y h4 h5 using h4 fun h => h5 y h rfl
  -- `q` holds beside an edge, and so everywhere
  have hAt : A := by
    obtain ⟨m, hm⟩ := exists_mid (O.p v0) (O.p (O.σ v0))
    have := gmL_neBot (O.pne v0) (ccw_seg (openSegment_subset_segment _ _ _ hm)).ge
    obtain ⟨y, h4, h5⟩ := ((hs v0 hv0 m hm).1.and (hA'.filter_mono inf_le_right)).exists
    rw [← h5]; exact .inl h4
  have hall : ∀ᶠ y in Al, w y = g v0 ∨ w y = g v0 - 1 := by
    filter_upwards [hA'] with y h4
    have : q y := by rw [h4]; exact hAt
    exact this
  obtain ⟨y, hy, hy'⟩ := exists_gm ho hne' hall
  have h0 : w y = 0 := wind_far fun a b _ => by
    have hy : y.1 < M := hy
    linarith [hM a]
  rw [h0] at hy'
  rcases hy' with h | h
  · right
    filter_upwards [hall] with y h4
    rw [← h, zero_sub] at h4; exact h4
  · left
    have : g v0 = 1 := by linarith
    filter_upwards [hall] with y h4
    rw [this, sub_self] at h4; exact h4.symm

variable {O}

theorem Outer.left (h : O.Outer J) (hJ : ∀ v, O.σ v ∈ J ↔ v ∈ J) {v : V} (hv : v ∈ J) {m : Pt}
    (hm : m ∈ openSegment ℝ (O.p v) (O.p (O.σ v))) :
    ∀ᶠ y in GmL (O.p v) (O.p (O.σ v)) m, wind O.p (ind (O.W J)) y = 1 := by
  obtain ⟨r, h2, h3⟩ := O.jump hJ hm
  rw [ite_eq_left hv] at h3
  have hc := ccw_seg (openSegment_subset_segment _ _ _ hm)
  have n1 := gmL_neBot (O.pne v) hc.ge
  have n2 := gmL_neBot (O.pne v).symm (z := m) (by rw [ccw_swap, hc, neg_zero])
  obtain ⟨y, h4, h5⟩ := (h3.and (h.filter_mono inf_le_right)).exists
  obtain ⟨y', h6, h7⟩ := (h2.and (h.filter_mono inf_le_right)).exists
  rw [h4] at h5; rw [h6] at h7
  have : r = 0 := by rcases h5 with h5 | h5 <;> rcases h7 with h7 | h7 <;> linarith
  rw [this, zero_add] at h3; exact h3

theorem Hole.left (h : O.Hole J) (hJ : ∀ v, O.σ v ∈ J ↔ v ∈ J) {v : V} (hv : v ∈ J) {m : Pt}
    (hm : m ∈ openSegment ℝ (O.p v) (O.p (O.σ v))) :
    ∀ᶠ y in GmL (O.p v) (O.p (O.σ v)) m, wind O.p (ind (O.W J)) y = 0 := by
  obtain ⟨r, h2, h3⟩ := O.jump hJ hm
  rw [ite_eq_left hv] at h3
  have hc := ccw_seg (openSegment_subset_segment _ _ _ hm)
  have n1 := gmL_neBot (O.pne v) hc.ge
  have n2 := gmL_neBot (O.pne v).symm (z := m) (by rw [ccw_swap, hc, neg_zero])
  obtain ⟨y, h4, h5⟩ := (h3.and (h.filter_mono inf_le_right)).exists
  obtain ⟨y', h6, h7⟩ := (h2.and (h.filter_mono inf_le_right)).exists
  rw [h4] at h5; rw [h6] at h7
  have : r + 1 = 0 := by rcases h5 with h5 | h5 <;> rcases h7 with h7 | h7 <;> linarith
  rw [this] at h3; exact h3

/-- no polygon is of both kinds -/
theorem Outer.not_hole (h : O.Outer J) (hJ : ∀ v, O.σ v ∈ J ↔ v ∈ J) (hne : J.Nonempty) : ¬ O.Hole
  J := by
  intro h'
  obtain ⟨v, hv⟩ := hne
  obtain ⟨m, hm⟩ := exists_mid (O.p v) (O.p (O.σ v))
  have := gmL_neBot (O.pne v) (ccw_seg (openSegment_subset_segment _ _ _ hm)).ge
  exact one_ne_zero (gm_unique (h.left hJ hv hm) (h'.left hJ hv hm))

end Loops

namespace Tiling

variable {O : Loops V} {I : Finset V} {T : Tiling O.p (O.W I)}

/-- the number for a polygon in `J` is the same on all triangles of a piece -/
theorem val_comp (hr : Rim O.p (O.W I)) {J : Finset V} (hJ : ∀ v, O.σ v ∈ J ↔ v ∈ J)
    (hJI : J ⊆ I) {d0 : V × V} (hd0 : d0 ∈ T.D) : ∃ t : ℚ, ∀ d ∈ T.comp d0, ∀ᶠ y in Al, y ∈ T.op d →
      wind O.p (ind (O.W J)) y = t := by
  have hs : SuppOn T (ind (O.W J)) := by
    intro a b h
    have k : ∀ a b, (a, b) ∈ O.W J → (a, b) ∈ T.D := fun a b h => by
      obtain ⟨h1, rfl⟩ := O.mem_W.1 h; exact wall_D T hr (hJI h1)
    exact (net_ind_ne h).imp (k a b) (k b a)
  obtain ⟨t, ht⟩ := val_op hr (O.cyc hJ) hs hd0
  refine ⟨t, comp_ind ht (fun e he h => ?_) fun e he hsw h => ?_⟩
  · rw [op_rho (mem_comp.1 he).1]; exact h
  · have he := (mem_comp.1 he).1
    obtain ⟨t', ht'⟩ := val_op hr (O.cyc hJ) hs hsw
    obtain ⟨m, hm⟩ := exists_mid (O.p e.1) (O.p e.2)
    obtain ⟨r, h3, h4⟩ := jump_side hr (O.cyc hJ) hs he hm
    have hz : net (ind (O.W J)) e.1 e.2 = 0 := by
      by_contra h5
      have k : ∀ {a b}, (a, b) ∈ O.W J → (a, b) ∈ O.W I := fun h => by
        obtain ⟨h1, h2⟩ := O.mem_W.1 h; exact O.mem_W.2 ⟨hJI h1, h2⟩
      rcases net_ind_ne h5 with h6 | h6
      · exact (swap_iff hr.asym he).1 hsw (k h6)
      · exact (swap_iff hr.asym hsw).1 (by rw [Prod.swap_swap]; exact he) (k h6)
    rw [hz, add_zero] at h4
    have hne : O.p e.1 ≠ O.p e.2 := (ne_of_ccw (T.pos e he).ne').1
    have hcm := ccw_seg (openSegment_subset_segment _ _ _ hm)
    have n1 := gmL_neBot hne hcm.ge
    have n2 := gmL_neBot hne.symm (z := m) (by rw [ccw_swap, hcm, neg_zero])
    have e1 : t = r := by
      refine gm_unique ?_ h4
      filter_upwards [op_side he hm, h.filter_mono inf_le_right] with y h6 h7 using h7 h6
    have e2 : t' = r := by
      refine gm_unique ?_ h3
      filter_upwards [op_side hsw (by rw [openSegment_symm]; exact hm),
        ht'.filter_mono inf_le_right] with y h6 h7 using h7 h6
    rw [e1, ← e2]; exact ht'

/-- **A connected region has exactly one outer polygon.** -/
theorem one_outer (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (T : Tiling O.p (O.W I))
    (hT : T.Conn) (hne : I.Nonempty) {ι : Type*} [DecidableEq ι] (f : V → ι)
    (hf : ∀ v, f (O.σ v) = f v) (hf' : O.Same fun u v => f u = f v) :
    ∃ l ∈ I.image f, O.Outer (I.filter fun v => f v = l) ∧
      ∀ l' ∈ I.image f, l' ≠ l → O.Hole (I.filter fun v => f v = l') := by
  classical
  let J : ι → Finset V := fun l => I.filter fun v => f v = l
  have hJ : ∀ l v, O.σ v ∈ J l ↔ v ∈ J l := fun l v => by
    simp only [J, Finset.mem_filter, hI, hf]
  have hJ1 : ∀ l, O.One (J l) := fun l α g hg u v huv => hf' g hg u v
    ((Finset.mem_filter.1 huv.1).2.trans (Finset.mem_filter.1 huv.2).2.symm)
  have hJn : ∀ l ∈ I.image f, (J l).Nonempty := fun l hl => by
    obtain ⟨v, hv, h⟩ := Finset.mem_image.1 hl
    exact ⟨v, Finset.mem_filter.2 ⟨hv, h⟩⟩
  obtain ⟨v0, hv0⟩ := hne
  have hd0 := wall_D T hr hv0
  -- the value on the triangles is 1 for an outer polygon and 0 for a hole
  have hval : ∀ l ∈ I.image f, ∀ᶠ y in Al, y ∈ T.op (v0, O.σ v0) →
      wind O.p (ind (O.W (J l))) y = if O.Outer (J l) then 1 else 0 := by
    intro l hl
    obtain ⟨t, ht⟩ := val_comp hr (hJ l) (Finset.filter_subset _ _) hd0
    obtain ⟨v, hv⟩ := hJn l hl
    have hvI := (Finset.mem_filter.1 hv).1
    have h1 := ht (v, O.σ v) (by rw [hT _ hd0]; exact wall_D T hr hvI)
    obtain ⟨m, hm⟩ := exists_mid (O.p v) (O.p (O.σ v))
    have := gmL_neBot (O.pne v) (ccw_seg (openSegment_subset_segment _ _ _ hm)).ge
    have h2 : ∀ᶠ y in GmL (O.p v) (O.p (O.σ v)) m, wind O.p (ind (O.W (J l))) y = t := by
      filter_upwards [op_side (wall_D T hr hvI) hm, h1.filter_mono inf_le_right] with y h6 h7
        using h7 h6
    have h3 : t = if O.Outer (J l) then 1 else 0 := by
      split_ifs with h
      · exact gm_unique h2 (h.left (hJ l) hv hm)
      · exact gm_unique h2 (((O.outer_or_hole (hJ l) ⟨v, hv⟩ (hJ1 l)).resolve_left h).left (hJ l)
          hv hm)
    rw [← h3]; exact ht _ (self_comp hd0)
  have hsum : ∑ l ∈ I.image f, (if O.Outer (J l) then (1 : ℚ) else 0) = 1 := by
    have h1 : ∀ᶠ y in Al, ∀ l ∈ I.image f, y ∈ T.op (v0, O.σ v0) →
        wind O.p (ind (O.W (J l))) y = if O.Outer (J l) then 1 else 0 :=
      (Filter.eventually_all_finset _).2 hval
    obtain ⟨y, hy, h2, h3⟩ := exists_gm (isOpen_inTri _ _ _) (exists_inTri (T.pos _ hd0))
      (h1.and (one_op hr hd0))
    refine (Finset.sum_congr rfl fun l hl => (h2 l hl hy).symm).trans (Eq.trans ?_ (h3 hy))
    simp only [wind_W]
    exact Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image_of_mem f hv) _
  have h1 : ∃ l ∈ I.image f, O.Outer (J l) := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero fun l hl => ite_eq_right (h l hl)] at hsum
    exact zero_ne_one hsum
  obtain ⟨l, hl, hlo⟩ := h1
  refine ⟨l, hl, hlo, fun l' hl' hne' => ?_⟩
  refine (O.outer_or_hole (hJ l') (hJn l' hl') (hJ1 l')).resolve_left fun h => ?_
  have h2 : ∑ l ∈ ({l, l'} : Finset ι), (if O.Outer (J l) then (1 : ℚ) else 0) ≤ 1 := by
    refine le_of_le_of_eq (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => ?_) hsum
    swap
    · split_ifs <;> simp
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hl
    · rw [Finset.mem_singleton.1 ha]; exact hl'
  rw [Finset.sum_pair hne'.symm, ite_eq_left hlo, ite_eq_left h] at h2
  norm_num at h2

end Tiling

end VertexGuards
