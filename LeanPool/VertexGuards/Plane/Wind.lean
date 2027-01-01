/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Plane

/-! # The signed number of edges below a point

This is the only tool from plane topology in the proof. Let every directed edge `p a → p b` have a
weight `c a b`, such that at every corner as much goes in as comes out (`Cyc`). `wind p c x` is the
weighted number of edges below `x`, counted with the sign of `cr`. It is constant near every point
off the edges (`wind_lc`), and at an edge it jumps by the weight of this edge (`wind_jump`).

The crossing estimate `cr_far` adapts the far-edge calculation in `Rooms/Tile.lean` from the
orthogonal-polygon formalization credited in `formalization.yaml`. -/

@[expose] public section

open Filter Topology

namespace VertexGuards

theorem InTri.cTri {p q r x : Pt} (h : InTri p q r x) : x ∈ CTri p q r := ⟨h.1.le, h.2.1.le,
  h.2.2.le⟩

instance al_neBot : (Al : Filter Pt).NeBot := (gm_neBot 0).mono inf_le_right

/-- the sum of `cr` over the three sides of the triangle `a b o` -/
noncomputable def cr3 (a b o y : Pt) : ℤ := cr a b y + cr b o y + cr o a y

theorem cr3_swap (a b o y : Pt) : cr3 b a o y = - cr3 a b o y := by
  simp only [cr3]; rw [cr_swap a b, cr_swap o a, cr_swap b o]; ring

theorem ne_of_ccw {p q r : Pt} (h : ccw p q r ≠ 0) : p ≠ q ∧ q ≠ r ∧ r ≠ p := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp at h

open Classical in
theorem cr3_eq {a b o : Pt} (hD : 0 < ccw a b o) :
    ∀ᶠ y in Al, cr3 a b o y = if InTri a b o y then 1 else 0 := by
  obtain ⟨h1, h2, h3⟩ := ne_of_ccw hD.ne'
  filter_upwards [ae_off h1, ae_off h2, ae_off h3, ae_vert a.1, ae_vert b.1, ae_vert o.1]
    with y k1 k2 k3 k4 k5 k6 using tri_cr hD k1 k2 k3 k4 k5 k6

theorem cr3_const {a b o z : Pt} (hD : ccw a b o ≠ 0) (h1 : z ∉ segment ℝ a b)
    (h2 : z ∉ segment ℝ b o) (h3 : z ∉ segment ℝ o a) : ∃ t : ℤ, ∀ᶠ y in Gm z, cr3 a b o y = t := by
  classical
  have key : ∀ {a b : Pt}, 0 < ccw a b o → z ∉ segment ℝ a b → z ∉ segment ℝ b o →
      z ∉ segment ℝ o a → ∃ t : ℤ, ∀ᶠ y in Gm z, cr3 a b o y = t := by
    intro a b hD h1 h2 h3
    by_cases hin : InTri a b o z
    · refine ⟨1, ?_⟩
      filter_upwards [ae_gm (cr3_eq hD) z, nhds_gm ((isOpen_inTri a b o).eventually_mem hin)] with
        y e1 e2
      rw [e1]; exact ite_eq_left e2
    · refine ⟨0, ?_⟩
      have h4 : z ∈ (CTri a b o)ᶜ := fun h => hin (inTri_of_cTri hD h h1 h2 h3)
      filter_upwards [ae_gm (cr3_eq hD) z,
        nhds_gm ((isClosed_cTri a b o).isOpen_compl.eventually_mem h4)] with y e1 e2
      rw [e1]; exact ite_eq_right fun h => e2 h.cTri
  rcases lt_or_gt_of_ne hD with h | h
  · obtain ⟨t, ht⟩ := key (a := b) (b := a) (by rw [ccw_swap]; linarith) (by rwa [segment_symm])
      (by rwa [segment_symm]) (by rwa [segment_symm])
    refine ⟨-t, ?_⟩
    filter_upwards [ht] with y hy
    rw [cr3_swap b a, hy]
  · exact key h h1 h2 h3

theorem cr3_jump {a b o m : Pt} (hD : ccw a b o ≠ 0) (hm : m ∈ openSegment ℝ a b) :
    ∃ t : ℤ, (∀ᶠ y in GmL b a m, cr3 a b o y = t) ∧ ∀ᶠ y in GmL a b m, cr3 a b o y = t + 1 := by
  classical
  have key : ∀ {a b : Pt}, 0 < ccw a b o → m ∈ openSegment ℝ a b →
      (∀ᶠ y in GmL b a m, cr3 a b o y = 0) ∧ ∀ᶠ y in GmL a b m, cr3 a b o y = 1 := by
    intro a b hD hm
    constructor
    · filter_upwards [(ae_gm (cr3_eq hD) m).filter_mono (gmL_le _ _ _), gmL_left b a m] with y e1 e2
      rw [e1]; exact ite_eq_right fun h => by have := h.1; rw [ccw_swap] at e2; linarith
    · obtain ⟨s, t, hs, ht, hst, rfl⟩ := hm
      have h1 : 0 < ccw b o (s • a + t • b) := by
        rw [ccw_combo _ _ _ _ hst, ccw_rot]; simpa using mul_pos hs hD
      have h2 : 0 < ccw o a (s • a + t • b) := by
        have : ccw o a b = ccw a b o := ccw_rot' a b o
        rw [ccw_combo _ _ _ _ hst, this]; simpa using mul_pos ht hD
      have h3 := (isOpen_lt continuous_const (continuous_ccw b o)).eventually_mem h1
      have h4 := (isOpen_lt continuous_const (continuous_ccw o a)).eventually_mem h2
      filter_upwards [(ae_gm (cr3_eq hD) _).filter_mono (gmL_le _ _ _), gmL_left a b _,
        (nhds_gm (h3.and h4)).filter_mono (gmL_le _ _ _)] with y e1 e2 e3
      rw [e1]; exact ite_eq_left ⟨e2, e3⟩
  rcases lt_or_gt_of_ne hD with h | h
  · obtain ⟨h1, h2⟩ := key (a := b) (b := a) (by rw [ccw_swap]; linarith) (by rwa
      [openSegment_symm])
    refine ⟨-1, ?_, ?_⟩
    · filter_upwards [h2] with y hy
      rw [cr3_swap b a, hy]
    · filter_upwards [h1] with y hy
      rw [cr3_swap b a, hy]; rfl
  · obtain ⟨h1, h2⟩ := key h hm
    exact ⟨0, h1, h2⟩

variable {V : Type*} [Fintype V] (p : V → Pt)

/-- The antisymmetric part of an edge weight, computed by subtracting the reverse weight. -/
def net (c : V → V → ℚ) (a b : V) : ℚ := c a b - c b a

/-- at every corner, as much goes in as comes out -/
def Cyc (c : V → V → ℚ) : Prop := ∀ a, ∑ b, c a b = ∑ b, c b a

/-- the signed number of edges below `x`, with weights -/
noncomputable def wind (c : V → V → ℚ) (x : Pt) : ℚ := ∑ a, ∑ b, c a b * (cr (p a) (p b) x : ℚ)

/-- all points on edges with a weight that does not cancel with that of the reverse edge -/
def trace (c : V → V → ℚ) : Set Pt := {z | ∃ a b, net c a b ≠ 0 ∧ z ∈ segment ℝ (p a) (p b)}

omit [Fintype V] in
theorem net_swap (c : V → V → ℚ) (a b : V) : net c b a = - net c a b := by simp [net]

omit [Fintype V] in
theorem net_ne {c : V → V → ℚ} {a b : V} (h : net c a b ≠ 0) : a ≠ b := by
  rintro rfl; simp [net] at h

variable {p} {c : V → V → ℚ}

theorem two_wind (c : V → V → ℚ) (x : Pt) :
    2 * wind p c x = ∑ a, ∑ b, net c a b * (cr (p a) (p b) x : ℚ) := by
  have h : ∑ a, ∑ b, c b a * (cr (p a) (p b) x : ℚ) = - wind p c x := by
    rw [Finset.sum_comm, wind, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [cr_swap]; push_cast; ring
  simp only [net, sub_mul, Finset.sum_sub_distrib]
  rw [h, wind]; ring

/-- With an additional point `o`, the edges become triangles; the added sides cancel. -/
theorem wind_tri (hc : Cyc c) (o : Pt) (x : Pt) :
    2 * wind p c x = ∑ a, ∑ b, net c a b * (cr3 (p a) (p b) o x : ℚ) := by
  have h0 : ∀ a, ∑ b, net c a b = 0 := fun a => by
    simp only [net, Finset.sum_sub_distrib]; rw [hc a, sub_self]
  have h0' : ∀ b, ∑ a, net c a b = 0 := fun b => by
    simp only [net, Finset.sum_sub_distrib]; rw [hc b, sub_self]
  have h1 : ∑ a, ∑ b, net c a b * (cr (p b) o x : ℚ) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Finset.sum_mul, h0', zero_mul]
  have h2 : ∑ a, ∑ b, net c a b * (cr o (p a) x : ℚ) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.sum_mul, h0, zero_mul]
  simp only [cr3, Int.cast_add, mul_add, Finset.sum_add_distrib]
  rw [h1, h2, two_wind]; ring

omit [Fintype V] in
theorem exists_off [Finite V] (p : V → Pt) (z : Pt) :
    ∃ o, (∀ a b, p a ≠ p b → ccw (p a) (p b) o ≠ 0) ∧
    ∀ a, p a ≠ z → ccw z (p a) o ≠ 0 := by
  let _ := Fintype.ofFinite V
  have h1 : ∀ᶠ o in Al, ∀ a b, p a ≠ p b → ccw (p a) (p b) o ≠ 0 := by
    rw [eventually_all]; intro a
    rw [eventually_all]; intro b
    by_cases h : p a = p b
    · exact Eventually.of_forall fun o h' => (h' h).elim
    · filter_upwards [ae_off h] with o ho _ using ho
  have h2 : ∀ᶠ o in Al, ∀ a, p a ≠ z → ccw z (p a) o ≠ 0 := by
    rw [eventually_all]; intro a
    by_cases h : p a = z
    · exact Eventually.of_forall fun o h' => (h' h).elim
    · filter_upwards [ae_off fun e => h e.symm] with o ho _ using ho
  exact (h1.and h2).exists

theorem not_mem_ray {z a o : Pt} (h : ccw z a o ≠ 0) : z ∉ segment ℝ a o := fun h1 => by
  apply h; rw [← ccw_rot]; exact ccw_seg h1

/-- **Off the edges, the weighted number of edges below a point is constant near every point.** -/
theorem wind_lc (hp : Function.Injective p) (hc : Cyc c) : LC (wind p c) (trace p c)ᶜ := by
  intro z hz
  obtain ⟨o, ho, hoz⟩ := exists_off p z
  have h1 : ∀ a b, ∃ t : ℚ, ∀ᶠ y in Gm z, net c a b * (cr3 (p a) (p b) o y : ℚ) = t := by
    intro a b
    by_cases h : net c a b = 0
    · exact ⟨0, Eventually.of_forall fun y => by rw [h, zero_mul]⟩
    have hab := net_ne h
    have hb : p b ≠ z := by
      rintro rfl; exact hz ⟨a, b, h, right_mem_segment ℝ _ _⟩
    have ha : p a ≠ z := by
      rintro rfl; exact hz ⟨a, b, h, left_mem_segment ℝ _ _⟩
    obtain ⟨t, ht⟩ := cr3_const (z := z) (ho a b fun e => hab (hp e)) (fun h2 => hz ⟨a, b, h, h2⟩)
      (not_mem_ray (hoz b hb)) (by rw [segment_symm]; exact not_mem_ray (hoz a ha))
    exact ⟨net c a b * t, ht.mono fun y hy => by rw [hy]⟩
  choose t ht using h1
  refine ⟨(∑ a, ∑ b, t a b) / 2, ?_⟩
  filter_upwards [eventually_all.2 fun a => eventually_all.2 (ht a)] with y hy
  have := wind_tri (p := p) hc o y
  simp only [hy] at this
  linarith

/-- **At an edge it jumps by the weight of the edge**: on the left of `p a → p b` it is larger by
`net c a b`. -/
theorem wind_jump (hp : Function.Injective p) (hc : Cyc c) {a b : V} (hab : a ≠ b) {m : Pt}
    (hm : m ∈ openSegment ℝ (p a) (p b))
    (alone : ∀ a' b', net c a' b' ≠ 0 → (a', b') ≠ (a, b) → (a', b') ≠ (b, a) →
      m ∉ segment ℝ (p a') (p b')) :
    ∃ r, (∀ᶠ y in GmL (p b) (p a) m, wind p c y = r) ∧
      ∀ᶠ y in GmL (p a) (p b) m, wind p c y = r + net c a b := by
  classical
  obtain ⟨o, ho, hoz⟩ := exists_off p m
  have h1 : ∀ a' b', ∃ t : ℚ,
      (∀ᶠ y in GmL (p b) (p a) m, net c a' b' * (cr3 (p a') (p b') o y : ℚ) = t) ∧
      ∀ᶠ y in GmL (p a) (p b) m, net c a' b' * (cr3 (p a') (p b') o y : ℚ) =
        t + ((if a' = a then if b' = b then net c a b else 0 else 0) +
          (if a' = b then if b' = a then net c a b else 0 else 0)) := by
    intro a' b'
    by_cases e1 : (a', b') = (a, b)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
      obtain ⟨t, h2, h3⟩ := cr3_jump (ho a' b' fun e => hab (hp e)) hm
      refine ⟨net c a' b' * t, h2.mono fun y hy => by rw [hy], h3.mono fun y hy => ?_⟩
      rw [hy]; simp [hab]; ring
    by_cases e2 : (a', b') = (b, a)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
      obtain ⟨t, h2, h3⟩ := cr3_jump (ho b' a' fun e => hab (hp e)) hm
      refine ⟨net c b' a' * t, h2.mono fun y hy => ?_, h3.mono fun y hy => ?_⟩
      · rw [cr3_swap (p b') (p a'), hy, net_swap c b' a']; push_cast; ring
      · rw [cr3_swap (p b') (p a'), hy, net_swap c b' a']; simp [hab.symm]; ring
    have e3 : ((if a' = a then if b' = b then net c a b else 0 else 0) +
          (if a' = b then if b' = a then net c a b else 0 else 0)) = 0 := by
      have k1 : ¬ (a' = a ∧ b' = b) := fun h => e1 (by rw [h.1, h.2])
      have k2 : ¬ (a' = b ∧ b' = a) := fun h => e2 (by rw [h.1, h.2])
      rw [← ite_and, ← ite_and, ite_eq_right k1, ite_eq_right k2, add_zero]
    simp only [e3, add_zero]
    by_cases h : net c a' b' = 0
    · exact ⟨0, Eventually.of_forall fun y => by rw [h, zero_mul],
        Eventually.of_forall fun y => by rw [h, zero_mul]⟩
    have h0 := alone a' b' h e1 e2
    have hb : p b' ≠ m := by
      rintro rfl; exact h0 (right_mem_segment ℝ _ _)
    have ha : p a' ≠ m := by
      rintro rfl; exact h0 (left_mem_segment ℝ _ _)
    obtain ⟨t, ht⟩ := cr3_const (z := m) (ho a' b' fun e => net_ne h (hp e)) h0
      (not_mem_ray (hoz b' hb)) (by rw [segment_symm]; exact not_mem_ray (hoz a' ha))
    exact ⟨net c a' b' * t, (ht.filter_mono (gmL_le _ _ _)).mono fun y hy => by rw [hy],
      (ht.filter_mono (gmL_le _ _ _)).mono fun y hy => by rw [hy]⟩
  choose t ht ht' using h1
  refine ⟨(∑ a, ∑ b, t a b) / 2, ?_, ?_⟩
  · filter_upwards [eventually_all.2 fun a => eventually_all.2 (ht a)] with y hy
    have := wind_tri (p := p) hc o y
    simp only [hy] at this
    linarith
  · filter_upwards [eventually_all.2 fun a => eventually_all.2 (ht' a)] with y hy
    have := wind_tri (p := p) hc o y
    simp only [hy, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] at this
    linarith

theorem cr_far {q r x : Pt} (h1 : x.1 ≤ q.1) (h2 : x.1 ≤ r.1) : cr q r x = 0 := by
  have k1 : ¬ (q.1 < x.1 ∧ x.1 < r.1 ∧ 0 < ccw q r x) := fun h => by linarith [h.1]
  have k2 : ¬ (r.1 < x.1 ∧ x.1 < q.1 ∧ ccw q r x < 0) := fun h => by linarith [h.1]
  simp [cr, k1, k2]

/-- the number is 0 at a point that has no end of an edge on its left -/
theorem wind_far {x : Pt} (h : ∀ a b, net c a b ≠ 0 → x.1 ≤ (p a).1) : wind p c x = 0 := by
  have h1 := two_wind (p := p) c x
  rw [Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_] at h1
  · linarith
  · by_cases h2 : net c a b = 0
    · rw [h2, zero_mul]
    · rw [cr_far (h a b h2) (h b a (by rw [net_swap]; exact neg_ne_zero.2 h2))]; simp

theorem wind_add (c c' : V → V → ℚ) (x : Pt) :
    wind p (fun a b => c a b + c' a b) x = wind p c x + wind p c' x := by
  simp only [wind, add_mul, Finset.sum_add_distrib]

theorem wind_smul (t : ℚ) (c : V → V → ℚ) (x : Pt) :
    wind p (fun a b => t * c a b) x = t * wind p c x := by
  simp only [wind, Finset.mul_sum, mul_assoc]

theorem wind_sub (c c' : V → V → ℚ) (x : Pt) :
    wind p (fun a b => c a b - c' a b) x = wind p c x - wind p c' x := by
  simp only [wind, sub_mul, Finset.sum_sub_distrib]

omit [Fintype V] in
theorem isClosed_trace [Finite V] : IsClosed (trace p c) := by
  have : trace p c = ⋃ a, ⋃ b, ⋃ _ : net c a b ≠ 0, segment ℝ (p a) (p b) := by
    ext z; simp [trace]
  rw [this]
  refine isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite fun b =>
    isClosed_iUnion_of_finite fun _ => ?_
  rw [← convexHull_pair]
  exact ((Set.toFinite _).isCompact_convexHull ℝ).isClosed

end VertexGuards
