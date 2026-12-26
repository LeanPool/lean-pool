/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Angle
public import LeanPool.VertexGuards.Plane.Faces

/-! # Two triangles with a common side

The facts about the plane behind the last statement of Lemma 3.2 and
behind Lemma 3.3.

* `quad_two`: the two ways to cut a convex quadrilateral into two triangles cover the same points.
* `quad_sees`: a corner of a convex quadrilateral sees the opposite triangle through the common
  side. This is the case (S1).
* `doubled_sees`: let the triangle `c a b` have the neighbors `a c x` beyond `c a` and `c b y`
  beyond `c b`. Let the two angles beside `c a` at `c` add up to at least 180 degrees, also those
  beside `c b`, and let all three angles at `c` add up to less than 360 degrees. Then every point of
  the triangle is seen by `x` or by `y`. This is the case (S2). -/

@[expose] public section

open Real

namespace VertexGuards

/-- the convex quadrilateral `x w y z` -/
def Qu (x y z w : Pt) : Set Pt :=
  {q | 0 ≤ ccw x w q ∧ 0 ≤ ccw w y q ∧ 0 ≤ ccw y z q ∧ 0 ≤ ccw z x q}

theorem convex_qu (x y z w : Pt) : Convex ℝ (Qu x y z w) := by
  have h : ∀ a b : Pt, Convex ℝ {x | 0 ≤ ccw a b x} := by
    intro a b x hx y hy s t hs ht hst
    change 0 ≤ ccw _ _ _
    rw [ccw_combo _ _ _ _ hst]
    exact add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)
  exact (h x w).inter ((h w y).inter ((h y z).inter (h z x)))

/-- a point of a closed triangle lies on the left of a line if the three corners do -/
theorem left_of_cTri {a b c p q x : Pt} (hD : 0 < ccw a b c) (hx : x ∈ CTri a b c) (ha : 0 ≤ ccw p
  q a)
    (hb : 0 ≤ ccw p q b) (hc : 0 ≤ ccw p q c) : 0 ≤ ccw p q x := by
  have h1 := ccw_bary3 a b c p q x
  obtain ⟨h2, h3, h4⟩ := hx
  have h5 : 0 ≤ ccw a b c * ccw p q x := by rw [h1]; positivity
  exact nonneg_of_mul_nonneg_right h5 hD

/-- the quadrilateral, cut along `x y` -/
theorem qu_eq {x y z w : Pt} (h1 : 0 < ccw x y z) (h2 : 0 < ccw y x w) (h3 : 0 < ccw x w z)
    (h4 : 0 < ccw y z w) : CTri x y z ∪ CTri y x w = Qu x y z w := by
  have a1 : ccw x w y = ccw y x w := by simp only [ccw]; ring
  have a2 : ccw w y x = ccw y x w := by simp only [ccw]; ring
  have a3 : ccw w y z = ccw y z w := by simp only [ccw]; ring
  have a4 : ccw z x w = ccw x w z := by simp only [ccw]; ring
  have a5 : ccw y z x = ccw x y z := by simp only [ccw]; ring
  have a6 : ccw z x y = ccw x y z := by simp only [ccw]; ring
  apply Set.Subset.antisymm
  · rintro q (hq | hq)
    · refine ⟨left_of_cTri h1 hq (by simp) (by rw [a1]; exact h2.le) h3.le,
        left_of_cTri h1 hq (by rw [a2]; exact h2.le) (by simp) (by rw [a3]; exact h4.le), hq.2.1,
          hq.2.2⟩
    · refine ⟨hq.2.1, hq.2.2, left_of_cTri h2 hq (by simp) (by rw [a5]; exact h1.le) h4.le,
        left_of_cTri h2 hq (by rw [a6]; exact h1.le) (by simp) (by rw [a4]; exact h3.le)⟩
  · rintro q ⟨b1, b2, b3, b4⟩
    rcases le_total 0 (ccw x y q) with h | h
    · exact .inl ⟨h, b3, b4⟩
    · exact .inr ⟨by rw [ccw_swap]; linarith, b1, b2⟩

/-- **The two cuts of a convex quadrilateral cover the same points.** -/
theorem quad_two {x y z w : Pt} (h1 : 0 < ccw x y z) (h2 : 0 < ccw y x w) (h3 : 0 < ccw x w z)
    (h4 : 0 < ccw y z w) : CTri x y z ∪ CTri y x w = CTri x w z ∪ CTri y z w := by
  have h := qu_eq (x := w) (y := z) (z := x) (w := y) (by simp only [ccw] at *; linarith)
    (by simp only [ccw] at *; linarith) (by simp only [ccw] at *; linarith)
    (by simp only [ccw] at *; linarith)
  have e1 : CTri w z x = CTri x w z := cTri_rot
  have e2 : CTri z w y = CTri y z w := cTri_rot
  have e3 : Qu w z x y = Qu x y z w := by
    ext q; simp only [Qu, Set.mem_ofPred_eq]; tauto
  rw [qu_eq h1 h2 h3 h4, ← e3, ← h, e1, e2]

/-- **`x` sees the triangle on the other side of `b c`** if the quadrilateral `a b x c` is convex.
-/
theorem quad_sees {a b c x z : Pt} (h1 : 0 < ccw a b c) (h2 : 0 < ccw c b x) (hb : 0 < ccw a b x)
    (hc : 0 < ccw x c a) (hz : z ∈ CTri a b c) : segment ℝ x z ⊆ CTri a b c ∪ CTri c b x := by
  have e : CTri a b c ∪ CTri c b x = Qu b c a x := by
    rw [← cTri_rot (p := a)]
    exact qu_eq (by simp only [ccw] at *; linarith) h2 (by simp only [ccw] at *; linarith)
      (by simp only [ccw] at *; linarith)
  have hx : x ∈ CTri a b c ∪ CTri c b x := .inr (right_mem_cTri h2)
  rw [e] at hx ⊢
  exact (convex_qu _ _ _ _).segment_subset hx (by rw [← e]; exact .inl hz)

/-- an identity between the signed areas for four directions -/
theorem ccw_four (c a b x z : Pt) :
    ccw c a z * ccw b c x + ccw b c z * ccw a c x = ccw c a b * ccw c x z := by
  simp only [ccw]; ring

/-- `x` beyond the side `c a` sees the point `z` of the triangle if the angle at `c` from `x`
counterclockwise to `z` is at most 180 degrees -/
theorem left_sees {a b c x z : Pt} (h : 0 < ccw c a b) (hx : 0 < ccw a c x) (hb : 0 < ccw a b x)
    (hz : z ∈ CTri c a b) (hs : 0 ≤ ccw c x z) : segment ℝ x z ⊆ CTri c a b ∪ CTri a c x := by
  rintro q ⟨s, t, hs0, ht0, hst, rfl⟩
  obtain ⟨z1, z2, z3⟩ := hz
  have hxz : 0 ≤ ccw x a z := by
    refine left_of_cTri h ⟨z1, z2, z3⟩ ?_ (by simp) ?_
    · have : ccw x a c = ccw a c x := by simp only [ccw]; ring
      rw [this]; exact hx.le
    · have : ccw x a b = ccw a b x := by simp only [ccw]; ring
      rw [this]; exact hb.le
  have e1 : ccw c a x = - ccw a c x := ccw_swap _ _ _
  rcases le_total 0 (ccw c a (s • x + t • z)) with h1 | h1
  · left
    refine ⟨h1, ?_, ?_⟩
    · rw [ccw_combo _ _ _ _ hst]; exact add_nonneg (mul_nonneg hs0 hb.le) (mul_nonneg ht0 z2)
    · rw [ccw_combo _ _ _ _ hst] at h1 ⊢
      rw [e1] at h1
      have h2 := ccw_four c a b x z
      have h3 : 0 ≤ ccw c a b * ccw c x z := mul_nonneg h.le hs
      rcases le_total 0 (ccw b c x) with h4 | h4
      · exact add_nonneg (mul_nonneg hs0 h4) (mul_nonneg ht0 z3)
      · have h5 : 0 ≤ ccw a c x * (s * ccw b c x + t * ccw b c z) := by
          have h6 : s * ccw a c x * ccw b c x ≥ t * ccw c a z * ccw b c x := by
            nlinarith
          nlinarith [mul_nonneg ht0 h3]
        exact nonneg_of_mul_nonneg_right h5 hx
  · right
    refine ⟨by rw [ccw_swap]; linarith, ?_, ?_⟩
    · rw [ccw_combo _ _ _ _ hst]; simpa using mul_nonneg ht0 hs
    · rw [ccw_combo _ _ _ _ hst]; simpa using mul_nonneg ht0 hxz

/-- the same on the other side: `y` lies beyond `c b` -/
theorem right_sees {a b c y z : Pt} (h : 0 < ccw c a b) (hy : 0 < ccw c b y) (hb : 0 < ccw b y a)
    (hz : z ∈ CTri c a b) (hs : 0 ≤ ccw c z y) : segment ℝ y z ⊆ CTri c a b ∪ CTri c b y := by
  rintro q ⟨s, t, hs0, ht0, hst, rfl⟩
  obtain ⟨z1, z2, z3⟩ := hz
  have hyz : 0 ≤ ccw b y z := by
    refine left_of_cTri h ⟨z1, z2, z3⟩ ?_ hb.le (by simp)
    have : ccw b y c = ccw c b y := by simp only [ccw]; ring
    rw [this]; exact hy.le
  have e1 : ccw b c y = - ccw c b y := ccw_swap _ _ _
  rcases le_total 0 (ccw b c (s • y + t • z)) with h1 | h1
  · left
    refine ⟨?_, ?_, h1⟩
    · rw [ccw_combo _ _ _ _ hst] at h1 ⊢
      rw [e1] at h1
      have h2 : ccw b c z * ccw c a y + ccw c a z * ccw c b y = ccw c a b * ccw c z y := by
        simp only [ccw]; ring
      have h3 : 0 ≤ ccw c a b * ccw c z y := mul_nonneg h.le hs
      rcases le_total 0 (ccw c a y) with h4 | h4
      · exact add_nonneg (mul_nonneg hs0 h4) (mul_nonneg ht0 z1)
      · have h5 : 0 ≤ ccw c b y * (s * ccw c a y + t * ccw c a z) := by
          have h6 : s * ccw c b y * ccw c a y ≥ t * ccw b c z * ccw c a y := by
            nlinarith
          nlinarith [mul_nonneg ht0 h3]
        exact nonneg_of_mul_nonneg_right h5 hy
    · rw [ccw_combo _ _ _ _ hst]
      have : ccw a b y = ccw b y a := by simp only [ccw]; ring
      exact add_nonneg (mul_nonneg hs0 (by rw [this]; exact hb.le)) (mul_nonneg ht0 z2)
  · right
    refine ⟨by rw [ccw_swap]; linarith, ?_, ?_⟩
    · rw [ccw_combo _ _ _ _ hst]; simpa using mul_nonneg ht0 hyz
    · have : ∀ q, ccw y c q = ccw c q y := fun q => by simp only [ccw]; ring
      rw [ccw_combo _ _ _ _ hst, this z]; simpa using mul_nonneg ht0 hs

/-- **The case (S2)**: if both sides are reflex at `c` and the three angles at `c` add up to less
than 360 degrees, `x` or `y` sees the point `z`. -/
theorem doubled_sees {a b c x y z : Pt} (h : 0 < ccw c a b) (hx : 0 < ccw a c x) (hy : 0 < ccw c b
  y)
    (mx : π ≤ angl c x a + angl c a b) (my : π ≤ angl c a b + angl c b y)
    (lt : angl c x a + angl c a b + angl c b y < 2 * π) (hz : z ∈ CTri c a b) :
    segment ℝ x z ⊆ CTri c a b ∪ CTri a c x ∨ segment ℝ y z ⊆ CTri c a b ∪ CTri c b y := by
  have h1 : 0 < ccw a b c := by rw [ccw_rot]; exact h
  have h2 : 0 < ccw b c a := by rw [ccw_rot]; exact h1
  have hx' : 0 < ccw c x a := by rw [ccw_rot]; exact hx
  have hy' : 0 < ccw b y c := by rw [ccw_rot]; exact hy
  have s1 := angl_sum h
  have s2 := angl_sum hx
  have s3 := angl_sum hy
  -- at the other ends of the two sides the angles add up to less than 180 degrees
  have hb : 0 < ccw a b x := by
    refine (angl_lt h1 hx).1 ?_
    have := (angl_mem (show 0 < ccw b c a from h2)).1
    have := (angl_mem (show 0 < ccw x a c by rw [ccw_rot]; exact hx')).1
    linarith
  have ha : 0 < ccw b y a := by
    refine (angl_lt hy' h2).1 ?_
    have := (angl_mem h1).1
    have := (angl_mem (show 0 < ccw y c b by rw [ccw_rot]; exact hy')).1
    linarith
  by_cases hs : 0 ≤ ccw c x z
  · exact .inl (left_sees h hx hb hz hs)
  by_cases hs' : 0 ≤ ccw c z y
  · exact .inr (right_sees h hy ha hz hs')
  exfalso
  push Not at hs hs'
  obtain ⟨z1, _, z3⟩ := hz
  have e3 : ccw c z b = ccw b c z := by simp only [ccw]; ring
  have k1 : 0 < ccw c a z := by
    refine lt_of_le_of_ne z1 fun e => ?_
    have h4 := ccw_four c a b x z
    rw [← e, zero_mul, zero_add] at h4
    nlinarith [mul_nonneg z3 hx.le, mul_neg_of_pos_of_neg h hs]
  have k2 : 0 < ccw c z b := by
    rw [e3]
    refine lt_of_le_of_ne z3 fun e => ?_
    have h4 : ccw b c z * ccw c a y + ccw c a z * ccw c b y = ccw c a b * ccw c z y := by
      simp only [ccw]; ring
    rw [← e, zero_mul, zero_add] at h4
    nlinarith [mul_nonneg z1 hy.le, mul_neg_of_pos_of_neg h hs']
  have a1 := angl_add k1 k2 h
  have a2 : π ≤ angl c x a + angl c a z := by
    by_contra h4; exact hs.not_gt ((angl_lt hx' k1).1 (not_le.1 h4))
  have a3 : π ≤ angl c z b + angl c b y := by
    by_contra h4; exact hs'.not_gt ((angl_lt k2 hy).1 (not_le.1 h4))
  linarith

end VertexGuards
