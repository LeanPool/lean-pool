/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Near
public import Mathlib.Analysis.Normed.Module.Convex

/-! # The region that is still to be cut into triangles

Triangles are cut off one after the other. `W` is the set of the directed boundary edges of what is
left, with the region on the left of every edge. `Rim p W` collects the properties that every step
keeps. -/

@[expose] public section

open Filter Topology

namespace VertexGuards

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- the edges of `W` with the weight 1 -/
def ind (W : Finset (V × V)) : V → V → ℚ := fun a b => if (a, b) ∈ W then 1 else 0

/-- The directed boundary edges of what is left. No edge occurs together with its reverse, at every
corner as many edges end as start, no corner lies inside an edge, and different edges have disjoint
open parts. The number of edges below a point is 0 or 1 almost everywhere: 1 in the region and 0
outside. Near a corner without edges it is 0. -/
structure Rim (p : V → Pt) (W : Finset (V × V)) : Prop where
  inj : Function.Injective p
  asym : ∀ a b, (a, b) ∈ W → (b, a) ∉ W
  cyc : Cyc (ind W)
  thin : ∀ a b c, (a, b) ∈ W → p c ∉ openSegment ℝ (p a) (p b)
  dis : ∀ e ∈ W, ∀ f ∈ W, e ≠ f →
    Disjoint (openSegment ℝ (p e.1) (p e.2)) (openSegment ℝ (p f.1) (p f.2))
  val : ∀ᶠ x in Al, wind p (ind W) x = 0 ∨ wind p (ind W) x = 1
  dead : ∀ c, (∀ b, (c, b) ∉ W) → ∀ᶠ y in Gm (p c), wind p (ind W) y = 0

variable {p : V → Pt} {W : Finset (V × V)}

omit [Fintype V] in
theorem net_ind_ne {a b : V} (h : net (ind W) a b ≠ 0) : (a, b) ∈ W ∨ (b, a) ∈ W := by
  by_contra h1
  push Not at h1
  simp [net, ind, h1.1, h1.2] at h

namespace Rim

theorem net_one (h : Rim p W) {a b : V} (hab : (a, b) ∈ W) : net (ind W) a b = 1 := by
  simp [net, ind, hab, h.asym a b hab]

theorem ne (h : Rim p W) {a b : V} (hab : (a, b) ∈ W) : a ≠ b := by
  rintro rfl; exact h.asym _ _ hab hab

theorem out (h : Rim p W) {a b : V} (hab : (a, b) ∈ W) : ∃ c, (b, c) ∈ W := by
  by_contra h1
  push Not at h1
  have h2 := h.cyc b
  rw [Finset.sum_eq_zero fun c _ => by simp [ind, h1 c]] at h2
  have h3 : ind W a b ≤ ∑ c, ind W c b :=
    Finset.single_le_sum (f := fun c => ind W c b) (fun c _ => by simp only [ind]; split_ifs <;>
      simp)
      (Finset.mem_univ a)
  rw [← h2] at h3
  simp [ind, hab] at h3
  linarith

theorem inc (h : Rim p W) {a b : V} (hab : (a, b) ∈ W) : ∃ c, (c, a) ∈ W := by
  by_contra h1
  push Not at h1
  have h2 := h.cyc a
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun c => ind W c a) fun c _ => by simp [ind, h1
    c]] at h2
  have h3 : ind W a b ≤ ∑ c, ind W a c :=
    Finset.single_le_sum (f := fun c => ind W a c) (fun c _ => by simp only [ind]; split_ifs <;>
      simp)
      (Finset.mem_univ b)
  rw [h2] at h3
  simp [ind, hab] at h3
  linarith

/-- two edges that meet away from their ends are equal -/
theorem cross (h : Rim p W) {a b c d : V} (hab : (a, b) ∈ W ∨ (b, a) ∈ W)
    (hcd : (c, d) ∈ W ∨ (d, c) ∈ W) {x : Pt} (h1 : x ∈ openSegment ℝ (p a) (p b))
    (h2 : x ∈ openSegment ℝ (p c) (p d)) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have key : ∀ {a b c d : V}, (a, b) ∈ W → (c, d) ∈ W → x ∈ openSegment ℝ (p a) (p b) →
      x ∈ openSegment ℝ (p c) (p d) → a = c ∧ b = d := by
    intro a b c d hab hcd h1 h2
    by_contra h3
    exact Set.disjoint_left.1 (h.dis _ hab _ hcd fun e => h3 (Prod.mk.inj e)) h1 h2
  rcases hab with hab | hab <;> rcases hcd with hcd | hcd
  · exact .inl (key hab hcd h1 h2)
  · rw [openSegment_symm] at h2; exact .inr (key hab hcd h1 h2)
  · rw [openSegment_symm] at h1; exact .inr (key hab hcd h1 h2).symm
  · rw [openSegment_symm] at h1 h2; exact .inl (key hab hcd h1 h2).symm

theorem thin' (h : Rim p W) {a b : V} (hab : (a, b) ∈ W ∨ (b, a) ∈ W) (c : V) :
    p c ∉ openSegment ℝ (p a) (p b) := by
  rcases hab with hab | hab
  · exact h.thin a b c hab
  · rw [openSegment_symm]; exact h.thin b a c hab

omit [Fintype V] in
theorem trace_mem {z : Pt} (hz : z ∈ trace p (ind W)) : ∃ a b, (a, b) ∈ W ∧ z ∈ segment ℝ (p a) (p
  b) := by
  obtain ⟨a, b, h1, h2⟩ := hz
  rcases net_ind_ne h1 with h3 | h3
  · exact ⟨a, b, h3, h2⟩
  · exact ⟨b, a, h3, by rwa [segment_symm]⟩

/-- left of an edge the number is 1, right of it 0 -/
theorem sides (h : Rim p W) {a b : V} (hab : (a, b) ∈ W) {m : Pt} (hm : m ∈ openSegment ℝ (p a) (p
  b)) :
    (∀ᶠ y in GmL (p a) (p b) m, wind p (ind W) y = 1) ∧
      ∀ᶠ y in GmL (p b) (p a) m, wind p (ind W) y = 0 := by
  have hne := h.ne hab
  have hpne : p a ≠ p b := fun e => hne (h.inj e)
  obtain ⟨r, h1, h2⟩ := wind_jump h.inj h.cyc hne hm (by
    intro a' b' h1 h2 h3 h4
    have h5 := net_ind_ne h1
    have ha : p a' ≠ m := by rintro rfl; exact h.thin _ _ _ hab hm
    have hb : p b' ≠ m := by rintro rfl; exact h.thin _ _ _ hab hm
    rcases h.cross h5 (.inl hab) (mem_openSegment_of_ne_left_right ha hb h4) hm with h6 | h6
    · exact h2 (by rw [h6.1, h6.2])
    · exact h3 (by rw [h6.1, h6.2]))
  rw [h.net_one hab] at h2
  have hc : ccw (p a) (p b) m = 0 := ccw_seg (openSegment_subset_segment _ _ _ hm)
  have n1 : (GmL (p a) (p b) m).NeBot := gmL_neBot hpne hc.ge
  have n2 : (GmL (p b) (p a) m).NeBot := gmL_neBot hpne.symm (by rw [ccw_swap, hc, neg_zero])
  have v1 := (h2.and ((ae_gm h.val m).filter_mono (gmL_le _ _ _))).exists
  have v2 := (h1.and ((ae_gm h.val m).filter_mono (gmL_le _ _ _))).exists
  obtain ⟨y1, e1, e1'⟩ := v1
  obtain ⟨y2, e2, e2'⟩ := v2
  have hr : r = 0 := by
    rw [e1] at e1'; rw [e2] at e2'
    rcases e1' with g | g <;> rcases e2' with g' | g' <;> linarith
  rw [hr] at h1 h2
  exact ⟨by simpa using h2, h1⟩

/-- on a connected set that meets no edge the number is constant -/
theorem region (h : Rim p W) {K : Set Pt} (hK : IsPreconnected K) (hne : K.Nonempty)
    (hd : ∀ a b, (a, b) ∈ W → ∀ x ∈ K, x ∉ segment ℝ (p a) (p b)) :
    ∃ r, ∀ᶠ y in Al, y ∈ K → wind p (ind W) y = r := by
  refine LC.on ((wind_lc h.inj h.cyc).mono fun z hz hz' => ?_) hK hne
  obtain ⟨a, b, h1, h2⟩ := trace_mem hz'
  exact hd a b h1 z hz h2

/-- and it is 1 if the set lies beside an edge, on the left -/
theorem region_one (h : Rim p W) {K : Set Pt} (hK : IsPreconnected K)
    (hd : ∀ a b, (a, b) ∈ W → ∀ x ∈ K, x ∉ segment ℝ (p a) (p b)) {a b : V} (hab : (a, b) ∈ W)
    {m : Pt} (hm : m ∈ openSegment ℝ (p a) (p b)) (hKm : K ∈ 𝓝[{y | 0 < ccw (p a) (p b) y}] m) :
    ∀ᶠ y in Al, y ∈ K → wind p (ind W) y = 1 := by
  have hpne : p a ≠ p b := fun e => h.ne hab (h.inj e)
  have n1 : (GmL (p a) (p b) m).NeBot :=
    gmL_neBot hpne (ccw_seg (openSegment_subset_segment _ _ _ hm)).ge
  have h1 : ∀ᶠ y in GmL (p a) (p b) m, y ∈ K := mem_inf_of_left hKm
  obtain ⟨r, hr⟩ := h.region hK (h1.exists.imp fun _ h => h) hd
  obtain ⟨y, h2, h3, h4⟩ := (h1.and ((h.sides hab hm).1.and (hr.filter_mono inf_le_right))).exists
  have : r = 1 := by rw [← h4 h2, h3]
  rw [this] at hr; exact hr

/-- a neighborhood of a corner that meets only the edges at this corner -/
theorem disc (h : Rim p W) (v : V) : ∃ U, IsOpen U ∧ Convex ℝ U ∧ p v ∈ U ∧
    ∀ a b, (a, b) ∈ W → ∀ x ∈ U, x ∈ segment ℝ (p a) (p b) → a = v ∨ b = v := by
  have h1 : ∀ᶠ x in 𝓝 (p v), ∀ a b, (a, b) ∈ W → x ∈ segment ℝ (p a) (p b) → a = v ∨ b = v := by
    rw [eventually_all]; intro a
    rw [eventually_all]; intro b
    by_cases h2 : (a, b) ∈ W ∧ a ≠ v ∧ b ≠ v
    · have h3 : p v ∈ (segment ℝ (p a) (p b))ᶜ := fun h4 =>
        h.thin a b v h2.1 (mem_openSegment_of_ne_left_right (fun e => h2.2.1 (h.inj e))
          (fun e => h2.2.2 (h.inj e)) h4)
      have h4 : IsClosed (segment ℝ (p a) (p b)) := by
        rw [← convexHull_pair]; exact ((Set.toFinite _).isCompact_convexHull ℝ).isClosed
      filter_upwards [h4.isOpen_compl.eventually_mem h3] with x hx _ hx'
      exact (hx hx').elim
    · refine Eventually.of_forall fun x h3 _ => ?_
      by_contra h4
      push Not at h4
      exact h2 ⟨h3, h4⟩
  obtain ⟨ε, he, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  exact ⟨Metric.ball (p v) ε, Metric.isOpen_ball, convex_ball _ _, Metric.mem_ball_self he,
    fun a b hab x hx hx' => h2 x hx a b hab hx'⟩

end Rim

end VertexGuards
