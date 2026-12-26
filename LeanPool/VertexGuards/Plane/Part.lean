/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Corner

/-! # The connected pieces of a triangulation

A part `B` of a triangulation `T` is itself a triangulation, of the region bounded by the polygons
that it touches (`Part.tiling`, `Part.rim`). `T.comp d` is the smallest part that contains the side
`d`; two different ones have no common point (`comp_disjoint`). -/

@[expose] public section

open Filter Topology Real

namespace VertexGuards

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- directed polygons for which the number of edges below a point is 0 or 1, and 0 near the other
corners, have the properties of `Rim` -/
theorem Loops.rim_on (O : Loops V) {I : Finset V} (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I)
    (h01 : ∀ᶠ x in Al, wind O.p (ind (O.W I)) x = 0 ∨ wind O.p (ind (O.W I)) x = 1)
    (hd : ∀ c ∉ I, ∀ᶠ y in Gm (O.p c), wind O.p (ind (O.W I)) y = 0) : Rim O.p (O.W I) where
  inj := O.inj
  asym a b h1 h2 := by
    obtain ⟨_, rfl⟩ := O.mem_W.1 h1
    exact O.two a (O.mem_W.1 h2).2.symm
  cyc := O.cyc hI
  thin a b c h1 h2 := by
    obtain ⟨_, rfl⟩ := O.mem_W.1 h1
    rcases O.on _ _ (openSegment_subset_segment _ _ _ h2) with rfl | rfl
    · exact O.pne _ (left_mem_openSegment_iff.1 h2)
    · exact O.pne _ (right_mem_openSegment_iff.1 h2)
  dis := by
    rintro ⟨a, b⟩ h1 ⟨c, d⟩ h2 hne
    obtain ⟨_, rfl⟩ := O.mem_W.1 h1
    obtain ⟨_, rfl⟩ := O.mem_W.1 h2
    have h3 : c ≠ a := by rintro rfl; exact hne rfl
    exact (O.dis c a h3).mono_right (openSegment_subset_segment _ _ _)
  val := h01
  dead c h := hd c fun hc => h (O.σ c) (O.mem_W.2 ⟨hc, rfl⟩)

namespace Tiling

/-- the corners of the triangles in `B` -/
def crn (B : Finset (V × V)) : Finset V := B.image Prod.fst

omit [Fintype V] in
theorem mem_crn {B : Finset (V × V)} {v : V} : v ∈ crn B ↔ ∃ d ∈ B, d.1 = v := Finset.mem_image

variable {O : Loops V} {I : Finset V} {T : Tiling O.p (O.W I)} {B : Finset (V × V)}

theorem Part.crn_sub (hr : Rim O.p (O.W I)) (h : T.Part B) : crn B ⊆ I := by
  intro v hv
  obtain ⟨d, hd, rfl⟩ := mem_crn.1 hv
  exact mem_I hr (h.sub hd)

theorem Part.wall_iff (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (h : T.Part B) {v : V} :
    (v, O.σ v) ∈ B ↔ v ∈ crn B := by
  refine ⟨fun h1 => mem_crn.2 ⟨_, h1, rfl⟩, fun h1 => ?_⟩
  obtain ⟨d, hd, rfl⟩ := mem_crn.1 h1
  exact h.wall hI hr hd

/-- **A part contains all corners of a polygon or none.** -/
theorem Part.crn_inv (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (h : T.Part B) (v : V) :
    O.σ v ∈ crn B ↔ v ∈ crn B := by
  constructor
  · intro h1
    have h2 := (h.in_out hI hr (h.crn_sub hr h1)).2 ((h.wall_iff hI hr).2 h1)
    rw [Equiv.symm_apply_apply] at h2
    exact mem_crn.2 ⟨_, h2, rfl⟩
  · intro h1
    exact mem_crn.2 ⟨_, h.rho _ ((h.wall_iff hI hr).2 h1), rfl⟩

theorem Part.W_eq (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (h : T.Part B) :
    (O.W I).filter (· ∈ B) = O.W (crn B) := by
  ext ⟨a, b⟩
  rw [Finset.mem_filter, O.mem_W, O.mem_W, ← h.wall_iff hI hr]
  constructor
  · rintro ⟨⟨h1, rfl⟩, h2⟩; exact ⟨h2, rfl⟩
  · rintro ⟨h1, rfl⟩; exact ⟨⟨mem_I hr (h.sub h1), rfl⟩, h1⟩

/-- a part as a triangulation of its own -/
def Part.tiling (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (h : T.Part B) :
    Tiling O.p (O.W (crn B)) where
  D := B
  th := T.th
  next a b hd := ⟨h.rho _ hd, (T.next a b (h.sub hd)).2⟩
  pos d hd := T.pos d (h.sub hd)
  bal a b := by rw [h.net hr.asym, h.W_eq hI hr]
  empty d hd := T.empty d (h.sub hd)

omit [Fintype V] in
theorem rho_in_crn [Finite V] {B : Finset (V × V)} (h : T.Part B) {d : V × V} (hd : d ∈ B) :
    d.1 ∈ crn B ∧ d.2 ∈ crn B ∧ T.th d ∈ crn B := by
  classical
  refine ⟨mem_crn.2 ⟨d, hd, rfl⟩, mem_crn.2 ⟨_, h.rho d hd, rfl⟩, mem_crn.2 ⟨_, h.rho _ (h.rho d
    hd), ?_⟩⟩
  rw [rho2 (h.sub hd)]

theorem Part.rim (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (h : T.Part B) :
    Rim O.p (O.W (crn B)) := by
  classical
  have t1 := (h.tiling hI hr).tile
  refine O.rim_on (h.crn_inv hI hr) ?_ ?_
  · filter_upwards [t1, T.tile, hr.val] with y h1 h2 h3
    have h1 : (∑ d ∈ B, if InTri (O.p d.1) (O.p d.2) (O.p (T.th d)) y then (1 : ℚ) else 0) =
      3 * wind O.p (ind (O.W (crn B))) y := h1
    by_cases h4 : ∃ d ∈ B, InTri (O.p d.1) (O.p d.2) (O.p (T.th d)) y
    · right
      obtain ⟨d, hd, hy⟩ := h4
      have h5 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : V × V =>
        if InTri (O.p d.1) (O.p d.2) (O.p (T.th d)) y then (1 : ℚ) else 0) h.sub
        (fun f _ _ => by split_ifs <;> simp)
      have hdD := h.sub hd
      obtain ⟨n1, n2, n3⟩ := rho_ne hdD
      have hm : ∀ f, y ∈ T.op f → (if InTri (O.p f.1) (O.p f.2) (O.p (T.th f)) y then (1 : ℚ) else
        0) = 1 :=
        fun f hf => ite_eq_left hf
      have hsub : ({d, T.rho d, T.rho (T.rho d)} : Finset (V × V)) ⊆ B := by
        intro f hf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl
        exacts [hd, h.rho _ hd, h.rho _ (h.rho _ hd)]
      have h6 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : V × V =>
        if InTri (O.p d.1) (O.p d.2) (O.p (T.th d)) y then (1 : ℚ) else 0) hsub
        (fun f _ _ => by split_ifs <;> simp)
      have hy' : y ∈ T.op d := hy
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, hm d hy',
        hm _ (by rw [op_rho hdD]; exact hy'),
        hm _ (by simpa only [op_rho (rho_mem hdD), op_rho hdD] using hy')] at h6
      · rw [h1] at h5 h6
        rw [h2] at h5
        rcases h3 with h3 | h3 <;> rw [h3] at h5 <;> linarith
      · simp only [Finset.mem_singleton]; exact n3.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨n1.symm, n2.symm⟩
    · left
      push Not at h4
      rw [Finset.sum_eq_zero fun d hd => ite_eq_right (h4 d hd)] at h1
      linarith
  · intro c hc
    have h1 : ∀ᶠ y in 𝓝 (O.p c), ∀ d ∈ B, y ∉ T.cl d := by
      rw [Filter.eventually_all_finset]
      intro d hd
      refine (isClosed_cTri _ _ _).isOpen_compl.mem_nhds fun h2 => hc ?_
      obtain ⟨k1, k2, k3⟩ := rho_in_crn h hd
      rcases T.empty d (h.sub hd) c h2 with rfl | rfl | rfl
      exacts [k1, k2, k3]
    filter_upwards [nhds_gm h1, ae_gm t1 _] with y h2 h3
    have h3 : (∑ d ∈ B, if InTri (O.p d.1) (O.p d.2) (O.p (T.th d)) y then (1 : ℚ) else 0) =
      3 * wind O.p (ind (O.W (crn B))) y := h3
    rw [Finset.sum_eq_zero fun d hd => ite_eq_right fun h4 => h2 d hd (InTri.cTri h4)] at h3
    linarith

/-- at its corners, a part has the same angles as the whole triangulation -/
theorem Part.totB_tot (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (h : T.Part B) {v : V}
    (hv : v ∈ crn B) : T.totB B v = T.tot v := by
  obtain ⟨d, hd, rfl⟩ := mem_crn.1 hv
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext e
  simp only [Finset.mem_filter]
  exact ⟨fun h1 => ⟨h.sub h1.1, h1.2⟩, fun h1 => ⟨h.one_run hI hr hd h1.1 h1.2.symm, h1.2⟩⟩

/-! ### The smallest parts -/

/-- one step inside a triangle or over a link -/
def Step (T : Tiling O.p (O.W I)) (d e : V × V) : Prop := d ∈ T.D ∧ e ∈ T.D ∧ (e = T.rho d ∨ e =
  d.swap)

open Classical in
/-- the smallest part with the side `d` -/
noncomputable def comp (T : Tiling O.p (O.W I)) (d : V × V) : Finset (V × V) :=
  T.D.filter fun e => Relation.ReflTransGen T.Step d e

omit [Fintype V] in
theorem mem_comp {d e : V × V} :
    e ∈ T.comp d ↔ e ∈ T.D ∧ Relation.ReflTransGen T.Step d e := by
  classical
  simp [comp]

omit [Fintype V] in
theorem Step.symm [Finite V] {d e : V × V} (h : T.Step d e) : Relation.ReflTransGen T.Step e d := by
  classical
  obtain ⟨h1, h2, h3 | h3⟩ := h
  · subst h3
    refine (Relation.ReflTransGen.single ⟨h2, rho_mem h2, .inl rfl⟩).tail ⟨rho_mem h2, h1, .inl ?_⟩
    exact (rho3 h1).symm
  · subst h3
    exact Relation.ReflTransGen.single ⟨h2, h1, .inr (Prod.swap_swap _).symm⟩

omit [Fintype V] in
theorem reach_symm [Finite V] {d e : V × V} (h : Relation.ReflTransGen T.Step d e) :
    Relation.ReflTransGen T.Step e d := by
  classical
  induction h with
  | refl => exact .refl
  | tail _ h1 ih => exact h1.symm.trans ih

omit [Fintype V] in
theorem part_comp [Finite V] (T : Tiling O.p (O.W I)) (d : V × V) : T.Part (T.comp d) where
  sub _ h := (mem_comp.1 h).1
  rho e he := by
    obtain ⟨h1, h2⟩ := mem_comp.1 he
    exact mem_comp.2 ⟨rho_mem h1, h2.tail ⟨h1, rho_mem h1, .inl rfl⟩⟩
  lk e he h := by
    obtain ⟨h1, h2⟩ := mem_comp.1 he
    exact mem_comp.2 ⟨h, h2.tail ⟨h1, h, .inr rfl⟩⟩

omit [Fintype V] in
theorem self_comp {d : V × V} (hd : d ∈ T.D) : d ∈ T.comp d := mem_comp.2 ⟨hd, .refl⟩

omit [Fintype V] in
theorem comp_eq [Finite V] {d e : V × V} (he : e ∈ T.comp d) : T.comp e = T.comp d := by
  classical
  have h := (mem_comp.1 he).2
  ext f
  rw [mem_comp, mem_comp]
  exact ⟨fun h1 => ⟨h1.1, h.trans h1.2⟩, fun h1 => ⟨h1.1, (reach_symm h).trans h1.2⟩⟩

omit [Fintype V] in
/-- a property of `d` that is kept inside triangles and over links holds in the whole piece of `d`
-/
theorem comp_ind {d : V × V} {q : V × V → Prop} (hd : q d)
    (h1 : ∀ e ∈ T.comp d, q e → q (T.rho e))
    (h2 : ∀ e ∈ T.comp d, e.swap ∈ T.D → q e → q e.swap) : ∀ e ∈ T.comp d, q e := by
  classical
  intro e he
  obtain ⟨h3, h4⟩ := mem_comp.1 he
  clear he
  induction h4 with
  | refl => exact hd
  | @tail e f h4 h5 ih =>
    obtain ⟨k1, k2, k3 | k3⟩ := h5
    · subst k3; exact h1 e (mem_comp.2 ⟨k1, h4⟩) (ih k1)
    · subst k3; exact h2 e (mem_comp.2 ⟨k1, h4⟩) k2 (ih k1)

omit [Fintype V] in
/-- a part that contains a side of a piece contains the piece -/
theorem Part.comp_sub [Finite V] (h : T.Part B) {d : V × V} (hd : d ∈ B) : T.comp d ⊆ B :=
  comp_ind (q := (· ∈ B)) hd (fun e _ he => h.rho e he) fun e _ hs he => h.lk e he hs

/-- all points in the triangles of `B` -/
def fill (T : Tiling O.p (O.W I)) (B : Finset (V × V)) : Set Pt := ⋃ d ∈ B, T.cl d

omit [Fintype V] in
theorem isClosed_fill (T : Tiling O.p (O.W I)) (B : Finset (V × V)) :
    IsClosed (T.fill B) :=
  B.finite_toSet.isClosed_biUnion fun _ _ => isClosed_cTri _ _ _

/-- two triangles with a common point belong to the same part -/
theorem Part.touch (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (h : T.Part B) {d e : V × V}
    (hd : d ∈ B) (he : e ∈ T.D) {x : Pt} (hx : x ∈ T.cl d) (hx' : x ∈ T.cl e) : e ∈ B := by
  by_cases hs : T.Sib d e
  · rcases hs with rfl | rfl | rfl
    exacts [hd, h.rho _ hd, h.rho _ (h.rho _ hd)]
  have h1 : ∃ c, c ∈ T.cor d ∩ T.cor e := by
    rcases T.meet O.inj (h.sub hd) he hs hr.val hx hx' with ⟨c, hc, _⟩ | ⟨a, ha, _⟩
    exacts [⟨c, hc⟩, ⟨a, ha⟩]
  obtain ⟨c, hc⟩ := h1
  obtain ⟨h2, h3⟩ := Finset.mem_inter.1 hc
  have h4 : ∀ f ∈ T.D, c ∈ T.cor f → ∃ g ∈ T.D, g.1 = c ∧ T.Sib f g := by
    intro f hf h5
    rcases mem_cor.1 h5 with h6 | h6 | h6
    · exact ⟨f, hf, h6.symm, .inl rfl⟩
    · exact ⟨_, rho_mem hf, h6.symm, .inr (.inl rfl)⟩
    · exact ⟨_, rho_mem (rho_mem hf), by rw [rho2 hf]; exact h6.symm, .inr (.inr rfl)⟩
  obtain ⟨g, _, hg1, hg2⟩ := h4 d (h.sub hd) h2
  obtain ⟨g', hg', hg1', hg2'⟩ := h4 e he h3
  have h5 : g ∈ B := by
    rcases hg2 with rfl | rfl | rfl
    exacts [hd, h.rho _ hd, h.rho _ (h.rho _ hd)]
  have h6 := h.one_run hI hr h5 hg' (hg1.trans hg1'.symm)
  rcases hg2'.symm he with rfl | rfl | rfl
  exacts [h6, h.rho _ h6, h.rho _ (h.rho _ h6)]

/-- two different pieces have no common point -/
theorem comp_disjoint (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) {d e : V × V}
    (h : T.comp d ≠ T.comp e) : Disjoint (T.fill (T.comp d)) (T.fill (T.comp e)) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨d', hd', h1⟩ := Set.mem_iUnion₂.1 hx
  obtain ⟨e', he', h2⟩ := Set.mem_iUnion₂.1 hx'
  have h3 := (part_comp T d).touch hI hr hd' (mem_comp.1 he').1 h1 h2
  exact h (by rw [← comp_eq h3, comp_eq he'])

end Tiling

end VertexGuards
