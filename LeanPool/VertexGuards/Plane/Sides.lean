/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Faces

/-! # Links and walls of a triangulation

A side `d` in `T.D` is a link if its reverse is a side, too; otherwise it is a wall, that is, an
element of `W`. No side enters an open triangle. A point in the open part of a side lies on no other
side than this one and its reverse. -/

@[expose] public section

open Filter Topology

namespace VertexGuards

variable {V : Type*} [Fintype V] [DecidableEq V] {p : V → Pt} {W : Finset (V × V)}

namespace Tiling

variable {T : Tiling p W}

omit [Fintype V] in
theorem wall_mem (h : ∀ a b, (a, b) ∈ W → (b, a) ∉ W) {d : V × V} (hd : d ∈ W) :
    d ∈ T.D ∧ d.swap ∉ T.D := by
  obtain ⟨a, b⟩ := d
  have h1 := T.bal a b
  have h2 := h a b hd
  simp only [net, ind, hd, h2, ite_true, ite_false, sub_zero] at h1
  by_cases h3 : (a, b) ∈ T.D <;> by_cases h4 : (b, a) ∈ T.D <;> simp [h3, h4] at h1 ⊢
  norm_num at h1

omit [Fintype V] in
theorem link_or_wall {d : V × V} (hd : d ∈ T.D) : d.swap ∈ T.D ∨ d ∈ W := by
  obtain ⟨a, b⟩ := d
  by_contra h
  push Not at h
  have h1 := T.bal a b
  have h2 : (b, a) ∉ T.D := h.1
  simp only [net, ind, hd, h2, h.2, ite_true, ite_false] at h1
  split_ifs at h1 <;> norm_num at h1

omit [Fintype V] in
/-- the reverse of a side is a side, unless the side is a wall -/
theorem swap_iff (h : ∀ a b, (a, b) ∈ W → (b, a) ∉ W) {d : V × V} (hd : d ∈ T.D) :
    d.swap ∈ T.D ↔ d ∉ W :=
  ⟨fun h1 h2 => (wall_mem (T := T) h h2).2 h1, fun h1 => (link_or_wall hd).resolve_right h1⟩

/-- the number of edges below a point is 1 inside the triangles -/
theorem one_op (hr : Rim p W) {d : V × V} (hd : d ∈ T.D) :
    ∀ᶠ y in Al, y ∈ T.op d → wind p (ind W) y = 1 := by
  filter_upwards [T.wind_pos hd, hr.val] with y h1 h2 h3
  rcases h2 with h2 | h2
  · have := h1 h3; rw [h2] at this; exact (lt_irrefl _ this).elim
  · exact h2

/-- at every corner of a triangle an edge of `W` starts -/
theorem on_mem (hr : Rim p W) {d : V × V} (hd : d ∈ T.D) : On W d.1 := by
  by_contra h
  have h1 := hr.dead d.1 fun b hb => h ⟨b, hb⟩
  obtain ⟨u, hu, t, ht, h2⟩ := mem_inf_iff.1 h1
  obtain ⟨U, hU, ho, hcU⟩ := mem_nhds_iff.1 hu
  obtain ⟨y, hy, hy'⟩ := near_inTri (T.pos d hd) (left_mem_cTri (T.pos d hd)) (ho.mem_nhds hcU)
  have ht : ∀ᶠ y in Al, y ∈ t := ht
  obtain ⟨y, ⟨h3, h4⟩, h5, h6⟩ := exists_gm (ho.inter (isOpen_inTri _ _ _)) ⟨y, hy, hy'⟩
    (ht.and (one_op hr hd))
  have h7 : y ∈ {y | wind p (ind W) y = 0} := by rw [h2]; exact ⟨hU h3, h5⟩
  have h8 : wind p (ind W) y = 0 := h7
  rw [h6 h4] at h8
  exact one_ne_zero h8

/-- no side enters an open triangle -/
theorem edge_free (hr : Rim p W) {d e : V × V} (hd : d ∈ T.D) (he : e ∈ T.D) {x : Pt}
    (hx : x ∈ segment ℝ (p e.1) (p e.2)) : x ∉ T.op d := by
  intro h
  by_cases hs : T.Sib e d
  · have h1 : T.op d = T.op e := by
      rcases hs with rfl | rfl | rfl
      · rfl
      · exact op_rho he
      · rw [op_rho (rho_mem he), op_rho he]
    rw [h1] at h
    exact (ccw_seg hx).not_gt h.1
  · exact Set.disjoint_left.1 (T.apart' he hd hs hr.val) (side_sub (T.pos e he) hx) h

omit [Fintype V] in
theorem thin_side (hi : Function.Injective p) {d : V × V} (hd : d ∈ T.D) (c : V) :
    p c ∉ openSegment ℝ (p d.1) (p d.2) := side_thin hi (T.pos d hd) (T.empty d hd) c

/-- a point in the open part of a side lies on no other side than this one and its reverse -/
theorem side_unique (hr : Rim p W) {d e : V × V} (hd : d ∈ T.D) (he : e ∈ T.D) {x : Pt}
    (hx : x ∈ openSegment ℝ (p d.1) (p d.2)) (hx' : x ∈ segment ℝ (p e.1) (p e.2)) :
    e = d ∨ e = d.swap := by
  have hc : ∀ c, p c ≠ x := fun c e => thin_side hr.inj hd c (e ▸ hx)
  have hx' := mem_openSegment_of_ne_left_right (hc _) (hc _) hx'
  rcases side_cross' hr.inj (T.pos e he) (T.empty e he) (thin_side hr.inj hd)
    (fun y hy hy' => edge_free hr he hd hy hy') hx hx' with h | h
  · exact .inl (Prod.ext h.1.symm h.2.symm)
  · exact .inr (Prod.ext h.2.symm h.1.symm)

omit [Fintype V] in
/-- a set that contains exactly one side of every triangle in `B` -/
theorem exists_reps [Finite V] : ∀ B : Finset (V × V), B ⊆ T.D → (∀ d ∈ B, T.rho d ∈ B) →
    ∃ R ⊆ B, B.card = 3 * R.card ∧ (∀ d ∈ B, ∃ r ∈ R, T.Sib r d) ∧
      ∀ r ∈ R, ∀ r' ∈ R, T.Sib r r' → r = r' := by
  classical
  intro B
  induction B using Finset.strongInduction with
  | _ B ih =>
    intro hB hc
    rcases B.eq_empty_or_nonempty with rfl | ⟨d, hd⟩
    · exact ⟨∅, by simp, by simp, by simp, by simp⟩
    have hdD := hB hd
    obtain ⟨n1, n2, n3⟩ := rho_ne hdD
    let t : Finset (V × V) := {d, T.rho d, T.rho (T.rho d)}
    have ht : t ⊆ B := by
      intro e he
      simp only [t, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      exacts [hd, hc _ hd, hc _ (hc _ hd)]
    have htc : t.card = 3 := by
      simp only [t]
      rw [Finset.card_insert_of_notMem, Finset.card_pair n3.symm]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨n1.symm, n2.symm⟩
    obtain ⟨R, hR, h1, h2, h2'⟩ := ih (B \ t) (Finset.sdiff_ssubset ht ⟨d, by simp [t]⟩)
      (Finset.sdiff_subset.trans hB) (by
        intro e he
        rw [Finset.mem_sdiff] at he ⊢
        refine ⟨hc e he.1, fun h => he.2 ?_⟩
        have he3 := rho3 (hB he.1)
        simp only [t, Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with h | h | h
        · rw [h] at he3; exact .inr (.inr he3.symm)
        · rw [h, rho3 hdD] at he3; exact .inl he3.symm
        · rw [h, rho3 hdD] at he3; exact .inr (.inl he3.symm))
    have hdR : d ∉ R := fun h => (Finset.mem_sdiff.1 (hR h)).2 (by simp [t])
    have hout : ∀ r ∈ R, ¬ T.Sib d r := fun r hr hs => (Finset.mem_sdiff.1 (hR hr)).2 (by
      simp only [t, Finset.mem_insert, Finset.mem_singleton]; exact hs)
    refine ⟨insert d R, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.1 he with rfl | he
      · exact hd
      · exact (Finset.mem_sdiff.1 (hR he)).1
    · rw [Finset.card_insert_of_notMem hdR]
      have := Finset.card_sdiff_add_card_eq_card ht
      omega
    · intro e he
      by_cases h : e ∈ t
      · exact ⟨d, Finset.mem_insert_self _ _, by
          simp only [t, Finset.mem_insert, Finset.mem_singleton] at h; exact h⟩
      · obtain ⟨r, hr, hs⟩ := h2 e (Finset.mem_sdiff.2 ⟨he, h⟩)
        exact ⟨r, Finset.mem_insert_of_mem hr, hs⟩
    · intro r hr r' hr' hs
      rcases Finset.mem_insert.1 hr with e | hr <;> rcases Finset.mem_insert.1 hr' with e' | hr'
      · rw [e, e']
      · rw [e] at hs; exact (hout r' hr' hs).elim
      · rw [e'] at hs
        exact (hout r hr (hs.symm (hB (Finset.mem_sdiff.1 (hR hr)).1))).elim
      · exact h2' r hr r' hr' hs

omit [Fintype V] in
theorem Sib.op_eq [Finite V] {d e : V × V} (hd : d ∈ T.D) (h : T.Sib d e) : T.op e = T.op d := by
  classical
  rcases h with rfl | rfl | rfl
  · rfl
  · exact op_rho hd
  · rw [op_rho (rho_mem hd), op_rho hd]

omit [Fintype V] in
/-- a set that contains one direction of every side: links and walls once each -/
theorem exists_dirs (h : ∀ a b, (a, b) ∈ W → (b, a) ∉ W) : ∃ S ⊆ T.D, 2 * S.card = T.D.card +
  W.card ∧
    (∀ d ∈ T.D, d ∈ S ∨ d.swap ∈ S) ∧ ∀ d ∈ S, d.swap ∉ S := by
  classical
  obtain ⟨S, hS, hmax⟩ := (T.D.powerset.filter fun S => ∀ d ∈ S, d.swap ∉ S).exists_max_image
    Finset.card ⟨∅, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS hmax
  have hne : ∀ d ∈ T.D, d.swap ≠ d := by
    rintro ⟨a, b⟩ hd e
    have : b = a := (Prod.mk.inj e).1
    subst this
    have := T.pos _ hd; simp at this
  have h1 : ∀ d ∈ T.D, d ∈ S ∨ d.swap ∈ S := by
    intro d hd
    by_contra h1
    push Not at h1
    have h2 := hmax (insert d S) ⟨Finset.insert_subset hd hS.1, by
      intro e he he'
      rcases Finset.mem_insert.1 he with rfl | he
      · rcases Finset.mem_insert.1 he' with h3 | h3
        · exact hne _ hd h3
        · exact h1.2 h3
      · rcases Finset.mem_insert.1 he' with h3 | h3
        · have : e = d.swap := by rw [← h3, Prod.swap_swap]
          exact h1.2 (this ▸ he)
        · exact hS.2 e he h3⟩
    rw [Finset.card_insert_of_notMem h1.1] at h2
    omega
  refine ⟨S, hS.1, ?_, h1, hS.2⟩
  have hW : W ⊆ S := by
    intro d hd
    have h2 := wall_mem (T := T) h hd
    exact (h1 d h2.1).resolve_right fun h3 => h2.2 (hS.1 h3)
  have h2 : (T.D \ S).card = (S \ W).card := by
    refine Finset.card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => Prod.swap_swap _) fun _ _ =>
      Prod.swap_swap _
    · intro d hd
      have hd := Finset.mem_sdiff.1 (Finset.mem_coe.1 hd)
      refine Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨(h1 d hd.1).resolve_left hd.2, fun h3 => ?_⟩)
      have := (wall_mem (T := T) h h3).2
      rw [Prod.swap_swap] at this; exact this hd.1
    · intro d hd
      have hd := Finset.mem_sdiff.1 (Finset.mem_coe.1 hd)
      exact Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨(swap_iff h (hS.1 hd.1)).2 hd.2, hS.2 d hd.1⟩)
  have h3 := Finset.card_sdiff_add_card_eq_card hS.1
  have h4 := Finset.card_sdiff_add_card_eq_card hW
  omega

end Tiling

end VertexGuards
