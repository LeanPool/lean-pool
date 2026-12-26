/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Peel

/-! # Two segments on one line, and a side of the new triangle against the old edges

If the open part of an old edge meets the open part of a side of the triangle that is cut off, the
edge
is this side, in one of the two directions (`Rim.side_cross`). So the new edges cross no old ones.
-/

@[expose] public section

open Filter Topology

namespace VertexGuards

theorem line_param {c d a : Pt} (hcd : c ≠ d) (h : ccw c d a = 0) : ∃ α : ℝ, a = (1 - α) • c + α •
  d := by
  have hsq : (d.1 - c.1) ^ 2 + (d.2 - c.2) ^ 2 ≠ 0 := by
    intro h1
    have h2 : d.1 - c.1 = 0 := by nlinarith [sq_nonneg (d.1 - c.1), sq_nonneg (d.2 - c.2)]
    have h3 : d.2 - c.2 = 0 := by nlinarith [sq_nonneg (d.1 - c.1), sq_nonneg (d.2 - c.2)]
    exact hcd (Prod.ext (by linarith) (by linarith))
  refine ⟨((d.1 - c.1) * (a.1 - c.1) + (d.2 - c.2) * (a.2 - c.2)) /
    ((d.1 - c.1) ^ 2 + (d.2 - c.2) ^ 2), ?_⟩
  simp only [ccw] at h
  apply Prod.ext <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp
  · linear_combination (c.2 - d.2) * h
  · linear_combination (d.1 - c.1) * h

theorem param_inj {c d : Pt} (hcd : c ≠ d) {α β : ℝ} (h : (1 - α) • c + α • d = (1 - β) • c + β •
  d) :
    α = β := by
  by_contra h1
  have h2 : (α - β) • (d - c) = 0 := by
    have : (α - β) • (d - c) = ((1 - α) • c + α • d) - ((1 - β) • c + β • d) := by module
    rw [this, h, sub_self]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact h1 (sub_eq_zero.1 h3)
  · exact hcd (sub_eq_zero.1 h3).symm

/-- two segments on one line that overlap, no end of one inside the other, are equal -/
theorem overlap {a b c d x : Pt} (hcd : c ≠ d) (ha : ccw c d a = 0) (hb : ccw c d b = 0)
    (hx : x ∈ openSegment ℝ a b) (hx' : x ∈ openSegment ℝ c d) (h1 : a ∉ openSegment ℝ c d)
    (h2 : b ∉ openSegment ℝ c d) (h3 : c ∉ openSegment ℝ a b) (h4 : d ∉ openSegment ℝ a b) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  obtain ⟨α, rfl⟩ := line_param hcd ha
  obtain ⟨β, rfl⟩ := line_param hcd hb
  obtain ⟨s', ξ, hs', hξ, hst', e'⟩ := hx'
  obtain ⟨s, t, hs, ht, hst, e⟩ := hx
  obtain rfl : s' = 1 - ξ := by linarith
  obtain rfl : s = 1 - t := by linarith
  have h5 : (1 - t) * α + t * β = ξ := by
    refine param_inj hcd ?_
    rw [e', ← e]; module
  have out : ∀ γ : ℝ, (1 - γ) • c + γ • d ∉ openSegment ℝ c d → γ ≤ 0 ∨ 1 ≤ γ := by
    intro γ h
    by_contra h6
    push Not at h6
    exact h ⟨1 - γ, γ, by linarith, h6.1, by ring, rfl⟩
  have key : ∀ α β t : ℝ, 0 < 1 - t → 0 < t → (1 - t) * α + t * β = ξ → α < β →
      c ∉ openSegment ℝ ((1 - α) • c + α • d) ((1 - β) • c + β • d) →
      d ∉ openSegment ℝ ((1 - α) • c + α • d) ((1 - β) • c + β • d) →
      (α ≤ 0 ∨ 1 ≤ α) → (β ≤ 0 ∨ 1 ≤ β) → α = 0 ∧ β = 1 := by
    intro α β t hs ht h5 hlt h3 h4 h6 h7
    have k1 : α < ξ := by nlinarith
    have k2 : ξ < β := by nlinarith
    have k3 : α ≤ 0 := h6.resolve_right fun h => by linarith
    have k4 : 1 ≤ β := h7.resolve_left fun h => by linarith
    have ho : ∀ γ : ℝ, α < γ → γ < β →
        (1 - γ) • c + γ • d ∈ openSegment ℝ ((1 - α) • c + α • d) ((1 - β) • c + β • d) := by
      intro γ g1 g2
      have g3 : β - α ≠ 0 := by linarith
      refine ⟨(β - γ) / (β - α), (γ - α) / (β - α), div_pos (by linarith) (by linarith),
        div_pos (by linarith) (by linarith), by field_simp; ring, ?_⟩
      have g4 : (β - γ) / (β - α) * α + (γ - α) / (β - α) * β = γ := by field_simp; ring
      have g5 : (β - γ) / (β - α) + (γ - α) / (β - α) = 1 := by field_simp; ring
      calc _ = (((β - γ) / (β - α) + (γ - α) / (β - α)) -
              ((β - γ) / (β - α) * α + (γ - α) / (β - α) * β)) • c +
              ((β - γ) / (β - α) * α + (γ - α) / (β - α) * β) • d := by module
        _ = _ := by rw [g4, g5]
    constructor
    · by_contra h8
      have := ho 0 (lt_of_le_of_ne k3 h8) (by linarith)
      exact h3 (by simpa using this)
    · by_contra h8
      have := ho 1 (by linarith) (lt_of_le_of_ne k4 (Ne.symm h8))
      exact h4 (by simpa using this)
  rcases lt_trichotomy α β with h6 | h6 | h6
  · obtain ⟨rfl, rfl⟩ := key α β t hs ht h5 h6 h3 h4 (out _ h1) (out _ h2)
    left; simp
  · exfalso
    subst h6
    have : α = ξ := by linarith
    rcases out _ h1 with h7 | h7 <;> linarith
  · rw [openSegment_symm] at h3 h4
    obtain ⟨rfl, rfl⟩ := key β α (1 - t) (by linarith) hs (by linarith) h6 h3 h4 (out _ h2) (out _
      h1)
    right; simp

variable {V : Type*} [Fintype V] [DecidableEq V] {p : V → Pt} {W : Finset (V × V)}

/-- a point on a side of a triangle lies in the triangle -/
theorem side_sub {p q r x : Pt} (h : 0 < ccw p q r) (hx : x ∈ segment ℝ p q) : x ∈ CTri p q r := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  have h1 : ccw q r p = ccw p q r := ccw_rot p q r
  have h2 : ccw r p q = ccw p q r := ccw_rot' p q r
  refine ⟨?_, ?_, ?_⟩ <;> rw [ccw_combo _ _ _ _ hst]
  · simp
  · rw [h1]; simpa using mul_nonneg hs h.le
  · rw [h2]; simpa using mul_nonneg ht h.le

omit [Fintype V] [DecidableEq V] in
/-- no corner lies in the open part of a side of a triangle that contains no other corners -/
theorem side_thin (_hi : Function.Injective p) {a b c : V} (hD : 0 < ccw (p a) (p b) (p c))
    (he : ∀ d, p d ∈ CTri (p a) (p b) (p c) → d = a ∨ d = b ∨ d = c) (d : V) :
    p d ∉ openSegment ℝ (p a) (p b) := by
  intro hd
  have h1 := openSegment_subset_segment _ _ _ hd
  have hab : p a ≠ p b := (ne_of_ccw hD.ne').1
  rcases he d (side_sub hD h1) with rfl | rfl | rfl
  · exact hab (left_mem_openSegment_iff.1 hd)
  · exact hab (right_mem_openSegment_iff.1 hd)
  · exact hD.ne' (ccw_seg h1)

omit [Fintype V] [DecidableEq V] in
/-- Let a triangle contain no other corners, and let the segment `d e` have no corner in its open
part and not enter the triangle. If the open parts of `d e` and of a side of the triangle meet, then
`d e` is this side. -/
theorem side_cross' (hi : Function.Injective p) {a b c : V} (hD : 0 < ccw (p a) (p b) (p c))
    (he : ∀ d, p d ∈ CTri (p a) (p b) (p c) → d = a ∨ d = b ∨ d = c) {d e : V}
    (thin : ∀ c, p c ∉ openSegment ℝ (p d) (p e))
    (free : ∀ x ∈ segment ℝ (p d) (p e), ¬ InTri (p a) (p b) (p c) x)
    {x : Pt} (hx : x ∈ openSegment ℝ (p d) (p e))
    (hx' : x ∈ openSegment ℝ (p a) (p b)) : (d = a ∧ e = b) ∨ (d = b ∧ e = a) := by
  have hxs := openSegment_subset_segment _ _ _ hx
  have h0 : ccw (p a) (p b) x = 0 := ccw_seg (openSegment_subset_segment _ _ _ hx')
  have key : ∀ f, p f ∈ segment ℝ (p d) (p e) → ccw (p a) (p b) (p f) ≤ 0 := by
    intro f hf
    by_contra h1
    push Not at h1
    obtain ⟨U, hU, hxU, hU'⟩ := mem_nhdsWithin.1 (inTri_side hD hx')
    obtain ⟨s, t, hs, ht, hst, hm⟩ := near_end (b := p f) (hU.mem_nhds hxU)
    refine free _ ((convex_segment _ _) hxs hf hs.le ht.le hst) (hU' ⟨hm, ?_⟩)
    change 0 < ccw _ _ _
    rw [ccw_combo _ _ _ _ hst, h0]
    linarith [mul_pos ht h1]
  have h1 := key d (left_mem_segment ℝ _ _)
  have h2 := key e (right_mem_segment ℝ _ _)
  have h3 : ccw (p a) (p b) (p d) = 0 ∧ ccw (p a) (p b) (p e) = 0 := by
    obtain ⟨s, t, hs, ht, hst, e'⟩ := hx
    rw [← e', ccw_combo _ _ _ _ hst] at h0
    constructor <;> by_contra h3
    · nlinarith [mul_pos hs (neg_pos.2 (lt_of_le_of_ne h1 h3)), mul_nonneg ht.le (neg_nonneg.2 h2)]
    · nlinarith [mul_pos ht (neg_pos.2 (lt_of_le_of_ne h2 h3)), mul_nonneg hs.le (neg_nonneg.2 h1)]
  rcases overlap (ne_of_ccw hD.ne').1 h3.1 h3.2 hx hx' (side_thin hi hD he d) (side_thin hi hD he e)
    (thin a) (thin b) with h4 | h4
  · exact .inl ⟨hi h4.1, hi h4.2⟩
  · exact .inr ⟨hi h4.1, hi h4.2⟩

/-- the same for an old edge `d → e` -/
theorem Rim.side_cross (h : Rim p W) {a b c : V} (hD : 0 < ccw (p a) (p b) (p c))
    (he : ∀ d, p d ∈ CTri (p a) (p b) (p c) → d = a ∨ d = b ∨ d = c)
    (free : ∀ d e, (d, e) ∈ W → ∀ x ∈ segment ℝ (p d) (p e), ¬ InTri (p a) (p b) (p c) x)
    {d e : V} (hde : (d, e) ∈ W) {x : Pt} (hx : x ∈ openSegment ℝ (p d) (p e))
    (hx' : x ∈ openSegment ℝ (p a) (p b)) : (d = a ∧ e = b) ∨ (d = b ∧ e = a) :=
  side_cross' h.inj hD he (fun c => h.thin d e c hde) (free d e hde) hx hx'

end VertexGuards
