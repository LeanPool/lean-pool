/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Rim

/-! # The first corner

Take the corner with the smallest first coordinate, and among several the lowest one. All edges at
this corner `v` go to the right or straight up. If `v → w` is an edge, there is a next edge at `v`
counterclockwise after it, and it leads to `v` (`Rim.next`). Otherwise the sector between them, or
beside `v → w`, would get two different values of the number of edges below a point. -/

@[expose] public section

open Filter Topology

namespace VertexGuards

variable {V : Type*} [Fintype V] [DecidableEq V] {p : V → Pt} {W : Finset (V × V)}

/-- a corner at which an edge starts -/
def On (W : Finset (V × V)) (a : V) : Prop := ∃ b, (a, b) ∈ W

/-- the first corner with an edge: the smallest first coordinate, then the smallest second one -/
structure First (p : V → Pt) (W : Finset (V × V)) (v : V) : Prop where
  on : On W v
  le : ∀ c, On W c → (p v).1 < (p c).1 ∨ ((p v).1 = (p c).1 ∧ (p v).2 ≤ (p c).2)

omit [DecidableEq V] [Fintype V] in
theorem exists_first [Finite V] (p : V → Pt) (hW : W.Nonempty) : ∃ v, First p W v := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨⟨a, b⟩, hab⟩ := hW
  obtain ⟨v, hv, h1⟩ := (Finset.univ.filter fun a => On W a).exists_min_image
    (fun a => toLex ((p a).1, (p a).2)) ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hab⟩⟩
  refine ⟨v, (Finset.mem_filter.1 hv).2, fun c hc => ?_⟩
  have := h1 c (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
  rw [Prod.Lex.toLex_le_toLex] at this
  exact this

namespace Rim

theorem on_right (h : Rim p W) {a b : V} (hab : (a, b) ∈ W) : On W b := h.out hab

/-- a neighbor of the first corner lies to the right of it, or straight above -/
theorem first_nb (h : Rim p W) {v y : V} (hv : First p W v) (hy : (v, y) ∈ W ∨ (y, v) ∈ W) :
    (p v).1 < (p y).1 ∨ ((p v).1 = (p y).1 ∧ (p v).2 < (p y).2) := by
  have h1 : On W y ∧ y ≠ v := by
    rcases hy with hy | hy
    · exact ⟨h.on_right hy, (h.ne hy).symm⟩
    · exact ⟨⟨_, hy⟩, h.ne hy⟩
  rcases hv.le y h1.1 with h2 | ⟨h2, h3⟩
  · exact .inl h2
  · refine .inr ⟨h2, lt_of_le_of_ne h3 fun e => h1.2 (h.inj (Prod.ext h2.symm e.symm))⟩

omit [Fintype V] [DecidableEq V] in
theorem ccw_line {a b x o : Pt} {s t : ℝ} (hst : s + t = 1) (h : s • a + t • b = x) :
    ccw a o x = t * ccw a o b := by
  rw [← h, ccw_combo _ _ _ _ hst]; simp

/-- some neighbor of `v` lies on the left of `v → w` -/
theorem exists_nb (h : Rim p W) {v w : V} (hv : First p W v) (hw : (v, w) ∈ W) :
    ∃ y, ((v, y) ∈ W ∨ (y, v) ∈ W) ∧ 0 < ccw (p v) (p w) (p y) := by
  by_contra hno
  push Not at hno
  obtain ⟨U, hU, hUc, hvU, hd⟩ := h.disc v
  have hK : IsOpen (U ∩ {y | 0 < ccw (p v) (p w) y}) :=
    hU.inter (isOpen_lt continuous_const (continuous_ccw _ _))
  have hKc : Convex ℝ (U ∩ {y | 0 < ccw (p v) (p w) y}) := by
    refine hUc.inter fun x hx y hy s t hs ht hst => ?_
    change 0 < ccw _ _ _
    rw [ccw_combo _ _ _ _ hst]
    have hx : 0 < ccw (p v) (p w) x := hx
    have hy : 0 < ccw (p v) (p w) y := hy
    rcases hs.eq_or_lt with rfl | hs
    · have : t = 1 := by linarith
      rw [this]; linarith
    · have := mul_pos hs hx; have := mul_nonneg ht hy.le; linarith
  have hnb : ∀ y, ((v, y) ∈ W ∨ (y, v) ∈ W) → ∀ x ∈ segment ℝ (p v) (p y),
      ccw (p v) (p w) x ≤ 0 := by
    rintro y hy x ⟨s, t, hs, ht, hst, e⟩
    rw [ccw_line hst e]
    exact mul_nonpos_of_nonneg_of_nonpos ht (hno y hy)
  -- the number is 1 on this half disk
  obtain ⟨s, t, hs, ht, hst, hm⟩ := near_end (b := p w) (hU.mem_nhds hvU)
  have h1 := h.region_one hKc.isPreconnected (by
    rintro a b hab x ⟨hx, hx'⟩ hs
    have hx' : 0 < ccw (p v) (p w) x := hx'
    rcases hd a b hab x hx hs with rfl | rfl
    · exact (hnb b (.inl hab) x hs).not_gt hx'
    · rw [segment_symm] at hs
      exact (hnb a (.inr hab) x hs).not_gt hx') hw ⟨s, t, hs, ht, hst, rfl⟩
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hm)) self_mem_nhdsWithin)
  -- but it has points left of all corners
  obtain ⟨r, hr1, hr⟩ : ∃ r : Pt, r.1 = (p v).1 - 1 ∧ 0 < ccw (p v) (p w) r := by
    rcases h.first_nb hv (.inl hw) with h2 | ⟨h2, h3⟩
    · have h3 : 0 < (p w).1 - (p v).1 := sub_pos.2 h2
      refine ⟨((p v).1 - 1, (p v).2 + (1 - ((p w).2 - (p v).2)) / ((p w).1 - (p v).1)), rfl, ?_⟩
      have : ccw (p v) (p w) ((p v).1 - 1, (p v).2 + (1 - ((p w).2 - (p v).2)) / ((p w).1 - (p
        v).1)) = 1 := by
        simp only [ccw]; field_simp; ring
      rw [this]; exact one_pos
    · refine ⟨((p v).1 - 1, (p v).2), rfl, ?_⟩
      simp only [ccw]; rw [h2]; ring_nf; linarith
  obtain ⟨s, t, hs, ht, hst, hq⟩ := near_end (b := r) (hU.mem_nhds hvU)
  have hq2 : 0 < ccw (p v) (p w) (s • p v + t • r) := by
    rw [ccw_line hst rfl]; exact mul_pos ht hr
  have hq1 : (s • p v + t • r).1 < (p v).1 := by
    have : (s • p v + t • r).1 = s * (p v).1 + t * r.1 := rfl
    rw [this, hr1]
    have : s = 1 - t := by linarith
    rw [this]; linarith
  obtain ⟨y, ⟨hy, hy1⟩, hy2⟩ := exists_gm (hK.inter (isOpen_lt continuous_fst continuous_const))
    ⟨_, ⟨hq, hq2⟩, hq1⟩ h1
  have h2 : wind p (ind W) y = 0 := by
    refine wind_far fun a b hab => ?_
    have h3 : On W a := by
      rcases net_ind_ne hab with h4 | h4
      · exact ⟨b, h4⟩
      · exact h.on_right h4
    have hy1 : y.1 < (p v).1 := hy1
    rcases hv.le a h3 with h4 | h4
    · linarith
    · linarith [h4.1]
  rw [h2] at hy2
  exact zero_ne_one (hy2 hy)

/-- **The next edge at the first corner**, counterclockwise after `v → w`, leads to this corner. -/
theorem next (h : Rim p W) {v w : V} (hv : First p W v) (hw : (v, w) ∈ W) :
    ∃ u, (u, v) ∈ W ∧ 0 < ccw (p v) (p w) (p u) ∧
      ∀ y, ((v, y) ∈ W ∨ (y, v) ∈ W) → 0 < ccw (p v) (p w) (p y) → 0 ≤ ccw (p v) (p u) (p y) := by
  classical
  obtain ⟨y0, hy0, hy0'⟩ := h.exists_nb hv hw
  -- the first one counterclockwise
  let dot : V → ℝ := fun y => ((p w).1 - (p v).1) * ((p y).1 - (p v).1) +
    ((p w).2 - (p v).2) * ((p y).2 - (p v).2)
  obtain ⟨u, hu, hmin⟩ := (Finset.univ.filter fun y =>
      ((v, y) ∈ W ∨ (y, v) ∈ W) ∧ 0 < ccw (p v) (p w) (p y)).exists_min_image
    (fun y => - dot y / ccw (p v) (p w) (p y)) ⟨y0, by simp [hy0, hy0']⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hmin
  have hpw : p v ≠ p w := fun e => h.ne hw (h.inj e)
  have hsq : 0 < ((p w).1 - (p v).1) ^ 2 + ((p w).2 - (p v).2) ^ 2 := by
    by_contra h1
    have h2 : (p w).1 - (p v).1 = 0 := by nlinarith [sq_nonneg ((p w).1 - (p v).1), sq_nonneg ((p
      w).2 - (p v).2)]
    have h3 : (p w).2 - (p v).2 = 0 := by nlinarith [sq_nonneg ((p w).1 - (p v).1), sq_nonneg ((p
      w).2 - (p v).2)]
    exact hpw (Prod.ext (by linarith) (by linarith))
  have hnext : ∀ y, ((v, y) ∈ W ∨ (y, v) ∈ W) → 0 < ccw (p v) (p w) (p y) →
      0 ≤ ccw (p v) (p u) (p y) := by
    intro y hy hy'
    have h1 := hmin y ⟨hy, hy'⟩
    rw [div_le_div_iff₀ hu.2 hy'] at h1
    have h2 : (((p w).1 - (p v).1) ^ 2 + ((p w).2 - (p v).2) ^ 2) * ccw (p v) (p u) (p y) =
        dot u * ccw (p v) (p w) (p y) - ccw (p v) (p w) (p u) * dot y := by
      simp only [dot, ccw]; ring
    by_contra h3
    nlinarith [mul_pos hsq (neg_pos.2 (not_le.1 h3))]
  refine ⟨u, ?_, hu.2, hnext⟩
  by_contra huv
  have hvu : (v, u) ∈ W := hu.1.resolve_right huv
  obtain ⟨U, hU, hUc, hvU, hd⟩ := h.disc v
  let K : Set Pt := U ∩ ({y | 0 < ccw (p v) (p w) y} ∩ {y | 0 < ccw (p u) (p v) y})
  have half : ∀ a b : Pt, Convex ℝ {y | 0 < ccw a b y} := by
    intro a b x hx y hy s t hs ht hst
    change 0 < ccw _ _ _
    rw [ccw_combo _ _ _ _ hst]
    have hx : 0 < ccw a b x := hx
    have hy : 0 < ccw a b y := hy
    rcases hs.eq_or_lt with rfl | hs
    · have : t = 1 := by linarith
      rw [this]; linarith
    · have := mul_pos hs hx; have := mul_nonneg ht hy.le; linarith
  have hKc : Convex ℝ K := hUc.inter ((half _ _).inter (half _ _))
  have hnb : ∀ y, ((v, y) ∈ W ∨ (y, v) ∈ W) → ∀ x ∈ segment ℝ (p v) (p y),
      0 < ccw (p v) (p w) x → ¬ 0 < ccw (p u) (p v) x := by
    rintro y hy x ⟨s, t, hs, ht, hst, e⟩ h1 h2
    rw [ccw_swap] at h2
    rw [ccw_line hst e] at h1 h2
    have h3 : 0 < ccw (p v) (p w) (p y) := by
      by_contra h4; nlinarith [mul_nonneg ht (neg_nonneg.2 (not_lt.1 h4))]
    nlinarith [mul_nonneg ht (hnext y hy h3)]
  have hKd : ∀ a b, (a, b) ∈ W → ∀ x ∈ K, x ∉ segment ℝ (p a) (p b) := by
    rintro a b hab x ⟨hx, hx1, hx2⟩ hs
    rcases hd a b hab x hx hs with rfl | rfl
    · exact hnb b (.inl hab) x hs hx1 hx2
    · rw [segment_symm] at hs
      exact hnb a (.inr hab) x hs hx1 hx2
  have hswap : 0 < ccw (p u) (p v) (p w) := by rw [ccw_rot']; exact hu.2
  obtain ⟨s, t, hs, ht, hst, hm⟩ := near_end (b := p w) (hU.mem_nhds hvU)
  have h1 := h.region_one hKc.isPreconnected hKd hw ⟨s, t, hs, ht, hst, rfl⟩ (by
    refine inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hm)) (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const (continuous_ccw _ _)).mem_nhds ?_)))
    change 0 < ccw _ _ _
    rw [ccw_combo _ _ _ _ hst]; simpa using mul_pos ht hswap)
  -- but right of `v → u` it is 0
  obtain ⟨s, t, hs, ht, hst, hm⟩ := near_end (b := p u) (hU.mem_nhds hvU)
  have hmo : s • p v + t • p u ∈ openSegment ℝ (p v) (p u) := ⟨s, t, hs, ht, hst, rfl⟩
  have h2 := (h.sides hvu hmo).2
  have h3 : ∀ᶠ y in GmL (p u) (p v) (s • p v + t • p u), y ∈ K := by
    refine mem_inf_of_left (inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hm)) (inter_mem
      (mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const (continuous_ccw _ _)).mem_nhds ?_))
      self_mem_nhdsWithin))
    change 0 < ccw _ _ _
    rw [ccw_line hst rfl]; exact mul_pos ht hu.2
  have n1 : (GmL (p u) (p v) (s • p v + t • p u)).NeBot :=
    gmL_neBot (fun e => h.ne hvu (h.inj e.symm))
      (by rw [ccw_swap, ccw_seg (openSegment_subset_segment _ _ _ hmo), neg_zero])
  obtain ⟨y, e1, e2, e3⟩ := (h2.and (h3.and (h1.filter_mono inf_le_right))).exists
  rw [e3 e2] at e1
  exact one_ne_zero e1

end Rim

end VertexGuards
