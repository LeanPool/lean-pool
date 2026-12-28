/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Sides
public import LeanPool.VertexGuards.Plane.Region

/-! # The values along the right side of a polygon

Let `c` be weights on the sides of a triangulation such that at every corner as much goes in as
comes out. Along the right side of a polygon, where the region is not, `wind c` has one value
(`right_const`). For the polygon through the first corner this value is 0 (`right_zero`). -/

@[expose] public section

open Filter Topology

namespace VertexGuards

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- near a point of a closed triangle: what holds for almost all points holds for some point of the
open triangle -/
theorem Tiling.near_op {p : V → Pt} {W : Finset (V × V)} {T : Tiling p W} {d : V × V}
    (hd : d ∈ T.D)
    {x : Pt} (hx : x ∈ T.cl d) {q : Pt → Prop} (h : ∀ᶠ y in Gm x, q y) : ∃ y ∈ T.op d, q y := by
  classical
  obtain ⟨u, hu, t, ht, h2⟩ := mem_inf_iff.1 h
  obtain ⟨U, hU, ho, hcU⟩ := mem_nhds_iff.1 hu
  obtain ⟨y, hy, hy'⟩ := near_inTri (T.pos d hd) hx (ho.mem_nhds hcU)
  have ht : ∀ᶠ y in Al, y ∈ t := ht
  obtain ⟨y, ⟨h3, h4⟩, h5⟩ := exists_gm (ho.inter (isOpen_inTri _ _ _)) ⟨y, hy, hy'⟩ ht
  have h7 : y ∈ {y | q y} := by rw [h2]; exact ⟨hU h3, h5⟩
  exact ⟨y, h4, h7⟩

variable {O : Loops V} {I : Finset V} {T : Tiling O.p (O.W I)} {c : V → V → ℚ}

/-- the weights stand only on sides of the triangulation -/
def SuppOn (T : Tiling O.p (O.W I)) (c : V → V → ℚ) : Prop :=
  ∀ a b, net c a b ≠ 0 → (a, b) ∈ T.D ∨ (b, a) ∈ T.D

omit [Fintype V] in
theorem SuppOn.mem_trace (h : SuppOn T c) {z : Pt} (hz : z ∈ trace O.p c) :
    ∃ d ∈ T.D, z ∈ segment ℝ (O.p d.1) (O.p d.2) := by
  classical
  obtain ⟨a, b, h1, h2⟩ := hz
  rcases h a b h1 with h3 | h3
  · exact ⟨_, h3, h2⟩
  · exact ⟨_, h3, by rwa [segment_symm]⟩

/-- `wind c` outside the region, and 0 in the region -/
noncomputable def outer (O : Loops V) (I : Finset V) (c : V → V → ℚ) (y : Pt) : ℚ :=
  if wind O.p (ind (O.W I)) y = 0 then wind O.p c y else 0

theorem lc_outer (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (hc : Cyc c) (hs : SuppOn T
  c) :
    LC (outer O I c) O.trᶜ := by
  intro z hz
  obtain ⟨t, ht⟩ := wind_lc O.inj (O.cyc hI) z fun h => hz (O.trace_sub _ h)
  by_cases h0 : t = 0
  · subst h0
    have h1 : z ∉ trace O.p c := by
      intro h
      obtain ⟨d, hd, hz'⟩ := hs.mem_trace h
      obtain ⟨y, h2, h3, h4⟩ := Tiling.near_op hd (side_sub (T.pos d hd) hz')
        (ht.and (ae_gm (Tiling.one_op hr hd) z))
      rw [h4 h2] at h3
      exact one_ne_zero h3
    obtain ⟨r, h2⟩ := wind_lc O.inj hc z h1
    refine ⟨r, ?_⟩
    filter_upwards [ht, h2] with y h3 h4
    simp only [outer, h3, h4, ite_true]
  · refine ⟨0, ?_⟩
    filter_upwards [ht] with y h3
    simp only [outer, h3, h0, ite_false]

/-- on the right of an edge `outer` is equal to `wind c` -/
theorem outer_right (hr : Rim O.p (O.W I)) {v : V} (hv : v ∈ I) {m : Pt}
    (hm : m ∈ openSegment ℝ (O.p v) (O.p (O.σ v))) :
    ∀ᶠ y in GmL (O.p (O.σ v)) (O.p v) m, outer O I c y = wind O.p c y := by
  filter_upwards [(hr.sides (O.mem_W.2 ⟨hv, rfl⟩) hm).2] with y hy
  simp only [outer, hy, ite_true]

/-- **One value along the right side of a polygon** -/
theorem right_const (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (hc : Cyc c)
    (hs : SuppOn T c) : ∃ g : V → ℚ, (∀ v, g (O.σ v) = g v) ∧
    ∀ v ∈ I, ∀ m ∈ openSegment ℝ (O.p v) (O.p (O.σ v)),
      ∀ᶠ y in GmL (O.p (O.σ v)) (O.p v) m, wind O.p c y = g v := by
  obtain ⟨g, hg, hg'⟩ := O.rev.left_const (by rw [O.rev_tr]; exact lc_outer hI hr hc hs)
  refine ⟨fun v => g (O.σ v), fun v => ?_, fun v hv m hm => ?_⟩
  · have := hg (O.σ (O.σ v))
    rw [O.rev_σ, Equiv.symm_apply_apply] at this
    exact this.symm
  · have h1 := hg' (O.σ v) m (by
      rw [O.rev_σ, O.rev_p, Equiv.symm_apply_apply, openSegment_symm]; exact hm)
    rw [O.rev_σ, O.rev_p, Equiv.symm_apply_apply] at h1
    filter_upwards [h1, outer_right (c := c) hr hv hm] with y h2 h3
    rw [← h3, h2]

theorem right_zero (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I)) (hc : Cyc c)
    (hs : SuppOn T c) {v : V} (hv : First O.p (O.W I) v) {g : V → ℚ}
    (hg : ∀ v ∈ I, ∀ m ∈ openSegment ℝ (O.p v) (O.p (O.σ v)),
      ∀ᶠ y in GmL (O.p (O.σ v)) (O.p v) m, wind O.p c y = g v) : g v = 0 := by
  have hvI : v ∈ I := by obtain ⟨b, hb⟩ := hv.on; exact (O.mem_W.1 hb).1
  have hw : (v, O.σ v) ∈ O.W I := O.mem_W.2 ⟨hvI, rfl⟩
  obtain ⟨u, hu, hD, _⟩ := hr.next hv hw
  have huv : O.σ u = v := (O.mem_W.1 hu).2.symm
  obtain ⟨U, hU, hUc, hvU, hd⟩ := O.disc (O.p v)
  let K : Set Pt := U ∩ {y | 0 < ccw (O.p (O.σ v)) (O.p v) y}
  have hKo : IsOpen K := hU.inter (isOpen_lt continuous_const (continuous_ccw _ _))
  have hKc : IsPreconnected K := (hUc.inter (convex_left _ _)).isPreconnected
  have hKt : K ⊆ O.trᶜ := by
    rintro x ⟨hx, hx'⟩ hxt
    have hx' : 0 < ccw (O.p (O.σ v)) (O.p v) x := hx'
    obtain ⟨u', hu'⟩ := O.mem_tr.1 hxt
    rcases O.on _ _ (hd u' x hx hu') with h | h
    · subst h
      rw [ccw_swap, ccw_seg hu', neg_zero] at hx'
      exact lt_irrefl _ hx'
    · have h1 : u' = u := O.σ.injective (by rw [huv, ← h])
      subst h1
      obtain ⟨s, t, hs, ht, hst, e⟩ := hu'
      rw [ccw_swap, ← e, ccw_combo _ _ _ _ hst, huv, ccw_self_left] at hx'
      nlinarith [mul_nonneg hs hD.le]
  -- `v → σ v` goes to the right
  have hw1 : 0 < (O.p (O.σ v)).1 - (O.p v).1 := by
    rcases hr.first_nb hv (.inl hw) with h | ⟨h, h'⟩
    · exact sub_pos.2 h
    · exfalso
      have h1 : (O.p v).1 ≤ (O.p u).1 := by
        rcases hr.first_nb hv (.inr hu) with h | h
        · exact h.le
        · exact h.1.le
      simp only [ccw] at hD
      rw [← h, sub_self, zero_mul] at hD
      nlinarith [mul_nonneg (sub_nonneg.2 h'.le) (sub_nonneg.2 h1)]
  obtain ⟨r, hr1, hr2⟩ : ∃ r : Pt, r.1 = (O.p v).1 - 1 ∧ 0 < ccw (O.p (O.σ v)) (O.p v) r := by
    refine ⟨((O.p v).1 - 1, (O.p v).2 - (1 + ((O.p (O.σ v)).2 - (O.p v).2)) / ((O.p (O.σ v)).1 -
      (O.p v).1)), rfl, ?_⟩
    have : ccw (O.p (O.σ v)) (O.p v) ((O.p v).1 - 1, (O.p v).2 - (1 + ((O.p (O.σ v)).2 - (O.p
      v).2)) /
        ((O.p (O.σ v)).1 - (O.p v).1)) = 1 := by
      rw [ccw_swap]; simp only [ccw]; field_simp; ring
    rw [this]; exact one_pos
  obtain ⟨s, t, hs', ht, hst, hq⟩ := near_end (b := r) (hU.mem_nhds hvU)
  have hq2 : 0 < ccw (O.p (O.σ v)) (O.p v) (s • O.p v + t • r) := by
    rw [ccw_combo _ _ _ _ hst]; simpa using mul_pos ht hr2
  have hq1 : (s • O.p v + t • r).1 < (O.p v).1 := by
    have : (s • O.p v + t • r).1 = s * (O.p v).1 + t * r.1 := rfl
    rw [this, hr1]
    have : s = 1 - t := by linarith
    rw [this]; linarith
  obtain ⟨a, ha⟩ := LC.on ((lc_outer hI hr hc hs).mono hKt) hKc ⟨_, hq, hq2⟩
  -- on the left of all corners the value is 0
  have h0 : a = 0 := by
    obtain ⟨y, ⟨hy, hy1⟩, hy2⟩ := exists_gm (hKo.inter (isOpen_lt continuous_fst continuous_const))
      ⟨_, ⟨hq, hq2⟩, hq1⟩ ha
    have hy1 : y.1 < (O.p v).1 := hy1
    have h2 : wind O.p c y = 0 := by
      refine wind_far fun a b hab => ?_
      have h3 : On (O.W I) a := by
        rcases hs a b hab with h4 | h4
        · exact Tiling.on_mem hr h4
        · exact Tiling.on_mem hr (Tiling.rho_mem h4)
      rcases hv.le a h3 with h4 | h4
      · linarith
      · linarith [h4.1]
    rw [← hy2 hy]; simp only [outer, h2, ite_self]
  -- and beside the wall it is `g v`
  obtain ⟨s, t, hs', ht, hst, hm⟩ := near_end (b := O.p (O.σ v)) (hU.mem_nhds hvU)
  have hmo : s • O.p v + t • O.p (O.σ v) ∈ openSegment ℝ (O.p v) (O.p (O.σ v)) := ⟨s, t, hs', ht,
    hst, rfl⟩
  have n1 : (GmL (O.p (O.σ v)) (O.p v) (s • O.p v + t • O.p (O.σ v))).NeBot :=
    gmL_neBot (O.pne v).symm (by rw [ccw_swap, ccw_seg (openSegment_subset_segment _ _ _ hmo),
      neg_zero])
  have h3 : ∀ᶠ y in GmL (O.p (O.σ v)) (O.p v) (s • O.p v + t • O.p (O.σ v)), y ∈ K :=
    mem_inf_of_left (inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hm)) self_mem_nhdsWithin)
  obtain ⟨y, e1, e2, e3, e4⟩ := ((hg v hvI _ hmo).and (h3.and
    ((outer_right (c := c) hr hvI hmo).and (ha.filter_mono inf_le_right)))).exists
  rw [← e1, ← e3, e4 e2, h0]

end VertexGuards
