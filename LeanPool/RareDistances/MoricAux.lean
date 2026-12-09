/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.Plane
public import LeanPool.RareDistances.Counting

/-!
Proof of `MoricPritchard` (Morić–Pritchard, *Counting large distances in
convex polygons*, Fact 3.3).

Let `a ≤ b < c ≤ d` be vertices of a strictly convex polygon. The proof is by induction on
`i + j`. If `a = b` or `c = d` there is nothing to prove. Otherwise `a, b, c, d` are the
vertices of a convex quadrilateral, one of whose angles is not acute (`exists_not_acute`).
If it is the angle at `d`, then the vertex `x = d - 1` satisfies `|ax| > |ad|`
(`dist_lt_at_d`, Fact 3.2 of the source), so `|ax|` is among the `j - 1` largest distances,
and the induction hypothesis applies to `a, b, c, x`. The three other cases are symmetric.
-/

@[expose] public section

open Finset

namespace RareDistances.MoricAux

open scoped Classical in
/-- The dot product of two vectors of the plane. -/
def dot (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

/-! ### Orientations -/

open scoped Classical in
theorem cross_self (z : ℂ) : cross z z = 0 := by
  unfold cross
  ring

open scoped Classical in
/-- The orientation of `(q, r, p)` is that of `(p, q, r)`. -/
theorem cross_rot1 (p q r : ℂ) : cross (r - q) (p - q) = cross (q - p) (r - p) := by
  simp only [cross, Complex.sub_re, Complex.sub_im]
  ring

open scoped Classical in
/-- The orientation of `(r, p, q)` is that of `(p, q, r)`. -/
theorem cross_rot2 (p q r : ℂ) : cross (p - r) (q - r) = cross (q - p) (r - p) := by
  simp only [cross, Complex.sub_re, Complex.sub_im]
  ring

open scoped Classical in
theorem normSq_pos_of_cross_ne {A C : ℂ} (h : cross A C ≠ 0) : 0 < A.re ^ 2 + A.im ^ 2 := by
  by_contra hcon
  have h0 : A.re ^ 2 + A.im ^ 2 ≤ 0 := not_lt.1 hcon
  have hr : A.re = 0 := by nlinarith [sq_nonneg A.re, sq_nonneg A.im]
  have hi : A.im = 0 := by nlinarith [sq_nonneg A.re, sq_nonneg A.im]
  apply h
  unfold cross
  rw [hr, hi]
  ring

/-! ### Some angle of a quadrilateral is not acute -/

open scoped Classical in
/-- If `(P + iQ)(P' + iQ')` is a nonnegative real, then `Q` and `Q'` are not both negative. -/
theorem no_pos_real_product {P Q P' Q' : ℝ} (hQ : Q < 0) (hQ' : Q' < 0)
    (hzero : P * Q' + Q * P' = 0) (hpos : 0 ≤ P * P' - Q * Q') : False := by
  have hQQ : 0 < Q * Q' := mul_pos_of_neg_of_neg hQ hQ'
  have hPP : 0 < P * P' := by linarith
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hPP with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 := mul_neg_of_pos_of_neg h1 hQ'
    have h4 := mul_neg_of_neg_of_pos hQ h2
    linarith
  · have h3 := mul_pos_of_neg_of_neg h1 hQ'
    have h4 := mul_pos_of_neg_of_neg hQ h2
    linarith

open scoped Classical in
/-- Four vectors `e₁, …, e₄` cannot turn left by more than a right angle at each step,
cyclically: the complex numbers `z_k = e_{k+1} * conj e_k` would lie in the open second
quadrant, while their product is `∏ |e_k|²`. -/
theorem no_four_acute {x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : ℝ}
    (p₁ : x₁ * x₂ + y₁ * y₂ < 0) (q₁ : 0 < x₁ * y₂ - y₁ * x₂)
    (p₂ : x₂ * x₃ + y₂ * y₃ < 0) (q₂ : 0 < x₂ * y₃ - y₂ * x₃)
    (p₃ : x₃ * x₄ + y₃ * y₄ < 0) (q₃ : 0 < x₃ * y₄ - y₃ * x₄)
    (p₄ : x₄ * x₁ + y₄ * y₁ < 0) (q₄ : 0 < x₄ * y₁ - y₄ * x₁) : False := by
  have hQ : (x₁ * x₂ + y₁ * y₂) * (x₂ * y₃ - y₂ * x₃) +
      (x₁ * y₂ - y₁ * x₂) * (x₂ * x₃ + y₂ * y₃) < 0 := by
    have h1 := mul_neg_of_neg_of_pos p₁ q₂
    have h2 := mul_neg_of_pos_of_neg q₁ p₂
    linarith
  have hQ' : (x₃ * x₄ + y₃ * y₄) * (x₄ * y₁ - y₄ * x₁) +
      (x₃ * y₄ - y₃ * x₄) * (x₄ * x₁ + y₄ * y₁) < 0 := by
    have h1 := mul_neg_of_neg_of_pos p₃ q₄
    have h2 := mul_neg_of_pos_of_neg q₃ p₄
    linarith
  refine no_pos_real_product
    (P := (x₁ * x₂ + y₁ * y₂) * (x₂ * x₃ + y₂ * y₃) - (x₁ * y₂ - y₁ * x₂) * (x₂ * y₃ - y₂ * x₃))
    (P' := (x₃ * x₄ + y₃ * y₄) * (x₄ * x₁ + y₄ * y₁) - (x₃ * y₄ - y₃ * x₄) * (x₄ * y₁ - y₄ * x₁))
    hQ hQ' (by ring) ?_
  have hprod : ((x₁ * x₂ + y₁ * y₂) * (x₂ * x₃ + y₂ * y₃) -
        (x₁ * y₂ - y₁ * x₂) * (x₂ * y₃ - y₂ * x₃)) *
      ((x₃ * x₄ + y₃ * y₄) * (x₄ * x₁ + y₄ * y₁) - (x₃ * y₄ - y₃ * x₄) * (x₄ * y₁ - y₄ * x₁)) -
      ((x₁ * x₂ + y₁ * y₂) * (x₂ * y₃ - y₂ * x₃) + (x₁ * y₂ - y₁ * x₂) * (x₂ * x₃ + y₂ * y₃)) *
      ((x₃ * x₄ + y₃ * y₄) * (x₄ * y₁ - y₄ * x₁) + (x₃ * y₄ - y₃ * x₄) * (x₄ * x₁ + y₄ * y₁)) =
      (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) * (x₃ ^ 2 + y₃ ^ 2) * (x₄ ^ 2 + y₄ ^ 2) := by
    ring
  rw [hprod]
  positivity

open scoped Classical in
/-- A convex quadrilateral `A B C D` (counterclockwise) has an angle that is not acute. -/
theorem exists_not_acute {A B C D : ℂ} (h₁ : 0 < cross (B - A) (C - A))
    (h₂ : 0 < cross (C - B) (D - B)) (h₃ : 0 < cross (C - A) (D - A))
    (h₄ : 0 < cross (B - A) (D - A)) :
    dot (B - A) (D - A) ≤ 0 ∨ dot (A - B) (C - B) ≤ 0 ∨ dot (D - C) (B - C) ≤ 0 ∨
      dot (C - D) (A - D) ≤ 0 := by
  by_contra hcon
  simp only [not_or, not_le] at hcon
  obtain ⟨ha, hb, hc, hd⟩ := hcon
  simp only [dot, cross, Complex.sub_re, Complex.sub_im] at h₁ h₂ h₃ h₄ ha hb hc hd
  refine no_four_acute (x₁ := B.re - A.re) (y₁ := B.im - A.im) (x₂ := C.re - B.re)
    (y₂ := C.im - B.im) (x₃ := D.re - C.re) (y₃ := D.im - C.im) (x₄ := A.re - D.re)
    (y₄ := A.im - D.im) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination hb
  · linear_combination h₁
  · linear_combination hc
  · linear_combination h₂
  · linear_combination hd
  · linear_combination h₃
  · linear_combination ha
  · linear_combination h₄

/-! ### A non-acute angle yields a larger distance (Fact 3.2) -/

open scoped Classical in
theorem dot_neg_aux {u s t n e f : ℝ} (key : u * f = s * e - t * n) (hu : 0 < u) (hs : 0 < s)
    (ht : 0 < t) (hn : 0 < n) (he : e ≤ 0) : f < 0 := by
  by_contra hcon
  have h1 : 0 ≤ u * f := mul_nonneg hu.le (not_lt.1 hcon)
  have h2 : s * e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le he
  have h3 : 0 < t * n := mul_pos ht hn
  linarith

open scoped Classical in
/-- If `C` and `X` are on the left of `A`, with `X` on the left of `C`, and the angle between
`A` and `C` is not acute, then the angle between `A` and `X` is obtuse. -/
theorem dot_neg_of_cross_pos {A C X : ℂ} (h1 : 0 < cross A X) (h2 : 0 < cross C X)
    (h3 : 0 < cross A C) (h : dot C A ≤ 0) : dot X A < 0 := by
  have hA := normSq_pos_of_cross_ne h3.ne'
  unfold cross at h1 h2 h3
  unfold dot at h ⊢
  exact dot_neg_aux (by ring) h3 h1 h2 hA h

open scoped Classical in
/-- The mirror image of `dot_neg_of_cross_pos`. -/
theorem dot_neg_of_cross_neg {A C X : ℂ} (h1 : 0 < cross X A) (h2 : 0 < cross X C)
    (h3 : 0 < cross C A) (h : dot C A ≤ 0) : dot X A < 0 := by
  have hA : 0 < A.re ^ 2 + A.im ^ 2 := by
    refine normSq_pos_of_cross_ne (C := C) ?_
    unfold cross at h3 ⊢
    intro h0
    linarith
  unfold cross at h1 h2 h3
  unfold dot at h ⊢
  exact dot_neg_aux (by ring) h3 h1 h2 hA h

open scoped Classical in
/-- If the angle `P O X` is not acute, then `|PX| > |PO|`. -/
theorem dist_lt_dist_of_dot_nonpos {P X O : ℂ} (h : dot (X - O) (P - O) ≤ 0) (hne : X ≠ O) :
    dist P O < dist P X := by
  have hpos : 0 < (X.re - O.re) ^ 2 + (X.im - O.im) ^ 2 := by
    by_contra hcon
    have h0 : (X.re - O.re) ^ 2 + (X.im - O.im) ^ 2 ≤ 0 := not_lt.1 hcon
    have hr : X.re - O.re = 0 := by nlinarith [sq_nonneg (X.re - O.re), sq_nonneg (X.im - O.im)]
    have hi : X.im - O.im = 0 := by nlinarith [sq_nonneg (X.re - O.re), sq_nonneg (X.im - O.im)]
    exact hne (Complex.ext (by linarith) (by linarith))
  have hsq : dist P O ^ 2 < dist P X ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq]
    simp only [dot, Complex.sub_re, Complex.sub_im] at h
    linear_combination hpos + 2 * h
  exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg hsq

section Polygon

variable {N : ℕ} {v : Fin N → ℂ}

open scoped Classical in
theorem ne_of_cross_pos {p q r : ℂ} (h : 0 < cross (q - p) (r - p)) : q ≠ r := by
  rintro rfl
  rw [cross_self] at h
  exact lt_irrefl _ h

open scoped Classical in
/-- Fact 3.2, angle at `d`. -/
theorem dist_lt_at_d (hv : IsConvexPolygon v) {a c x d : Fin N} (hac : a < c) (hcx : c ≤ x)
    (hxd : x < d) (h : dot (v c - v d) (v a - v d) ≤ 0) : dist (v a) (v d) < dist (v a) (v x) := by
  have hax : a < x := lt_of_lt_of_le hac hcx
  refine dist_lt_dist_of_dot_nonpos ?_ (ne_of_cross_pos (hv a x d hax hxd))
  rcases hcx.eq_or_lt with rfl | hcx'
  · exact h
  · refine (dot_neg_of_cross_pos (A := v a - v d) (C := v c - v d) ?_ ?_ ?_ h).le
    · rw [cross_rot2]
      exact hv a x d hax hxd
    · rw [cross_rot2]
      exact hv c x d hcx' hxd
    · rw [cross_rot2]
      exact hv a c d hac (lt_of_le_of_lt hcx hxd)

open scoped Classical in
/-- Fact 3.2, angle at `c`. -/
theorem dist_lt_at_c (hv : IsConvexPolygon v) {b c x d : Fin N} (hbc : b < c) (hcx : c < x)
    (hxd : x ≤ d) (h : dot (v d - v c) (v b - v c) ≤ 0) : dist (v b) (v c) < dist (v b) (v x) := by
  refine dist_lt_dist_of_dot_nonpos ?_ (ne_of_cross_pos (hv b c x hbc hcx)).symm
  rcases hxd.eq_or_lt with rfl | hxd'
  · exact h
  · refine (dot_neg_of_cross_neg (A := v b - v c) (C := v d - v c) ?_ ?_ ?_ h).le
    · rw [cross_rot1]
      exact hv b c x hbc hcx
    · exact hv c x d hcx hxd'
    · rw [cross_rot1]
      exact hv b c d hbc (lt_of_lt_of_le hcx hxd)

open scoped Classical in
/-- Fact 3.2, angle at `b`. -/
theorem dist_lt_at_b (hv : IsConvexPolygon v) {a x b c : Fin N} (hax : a ≤ x) (hxb : x < b)
    (hbc : b < c) (h : dot (v a - v b) (v c - v b) ≤ 0) : dist (v c) (v b) < dist (v c) (v x) := by
  have hne : v x ≠ v b := by
    intro heq
    have h1 := hv x b c hxb hbc
    rw [heq, sub_self] at h1
    simp [cross] at h1
  refine dist_lt_dist_of_dot_nonpos ?_ hne
  rcases hax.eq_or_lt with rfl | hax'
  · exact h
  · refine (dot_neg_of_cross_pos (A := v c - v b) (C := v a - v b) ?_ ?_ ?_ h).le
    · rw [cross_rot1]
      exact hv x b c hxb hbc
    · rw [cross_rot2]
      exact hv a x b hax' hxb
    · rw [cross_rot1]
      exact hv a b c (lt_of_le_of_lt hax hxb) hbc

open scoped Classical in
/-- Fact 3.2, angle at `a`. -/
theorem dist_lt_at_a (hv : IsConvexPolygon v) {a x b d : Fin N} (hax : a < x) (hxb : x ≤ b)
    (hbd : b < d) (h : dot (v b - v a) (v d - v a) ≤ 0) : dist (v d) (v a) < dist (v d) (v x) := by
  have hxd : x < d := lt_of_le_of_lt hxb hbd
  have hne : v x ≠ v a := by
    intro heq
    have h1 := hv a x d hax hxd
    rw [heq, sub_self] at h1
    simp [cross] at h1
  refine dist_lt_dist_of_dot_nonpos ?_ hne
  rcases hxb.eq_or_lt with rfl | hxb'
  · exact h
  · refine (dot_neg_of_cross_neg (A := v d - v a) (C := v b - v a) ?_ ?_ ?_ h).le
    · exact hv a x d hax hxd
    · exact hv a x b hax hxb'
    · exact hv a b d (lt_of_lt_of_le hax hxb) hbd

open scoped Classical in
/-- A distance larger than one of rank `< k` has rank `< k - 1`. -/
theorem rank_lt_of_dist_lt (v : Fin N → ℂ) {p q r s : Fin N} {k : ℕ}
    (h : dist (v p) (v q) < dist (v r) (v s))
    (hk : rank (univ.image v) (dist (v p) (v q)) < k) :
    rank (univ.image v) (dist (v r) (v s)) < k - 1 := by
  have hne : v r ≠ v s := dist_pos.1 (lt_of_le_of_lt dist_nonneg h)
  have hmem : dist (v r) (v s) ∈ distSet (univ.image v) :=
    mem_distSet.2 ⟨v r, mem_image_of_mem v (mem_univ r), v s, mem_image_of_mem v (mem_univ s),
      hne, rfl⟩
  have := rank_lt_rank hmem h
  omega

open scoped Classical in
/-- Fact 3.3, by induction on `i + j`. -/
theorem moric_aux (hv : IsConvexPolygon v) :
    ∀ (n : ℕ) (a b c d : Fin N) (i j : ℕ), i + j ≤ n → a ≤ b → b < c → c ≤ d →
      rank (univ.image v) (dist (v b) (v c)) < i →
      rank (univ.image v) (dist (v a) (v d)) < j →
      (b : ℕ) - a ≤ i + j - 2 ∨ (d : ℕ) - c ≤ i + j - 2 := by
  intro n
  induction n with
  | zero =>
    intro a b c d i j hij _ _ _ hi _
    omega
  | succ n ih =>
    intro a b c d i j hij hab hbc hcd hi hj
    rcases hab.eq_or_lt with rfl | hab
    · exact Or.inl (by simp)
    rcases hcd.eq_or_lt with rfl | hcd
    · exact Or.inr (by simp)
    have hab' : (a : ℕ) < b := Fin.lt_def.1 hab
    have hbc' : (b : ℕ) < c := Fin.lt_def.1 hbc
    have hcd' : (c : ℕ) < d := Fin.lt_def.1 hcd
    have hdN : (d : ℕ) < N := d.isLt
    rcases exists_not_acute (hv a b c hab hbc) (hv b c d hbc hcd) (hv a c d (hab.trans hbc) hcd)
      (hv a b d hab (hbc.trans hcd)) with ha | hb | hc | hd
    · -- the angle at `a`: replace `a` by `a + 1`
      obtain ⟨x, hx⟩ : ∃ x : Fin N, (x : ℕ) = a + 1 := ⟨⟨a + 1, by omega⟩, rfl⟩
      have hax : a < x := Fin.lt_def.2 (by omega)
      have hxb : x ≤ b := Fin.le_def.2 (by omega)
      have hlt := dist_lt_at_a hv hax hxb (hbc.trans hcd) ha
      rw [dist_comm (v d) (v a), dist_comm (v d) (v x)] at hlt
      have hj' := rank_lt_of_dist_lt v hlt hj
      rcases ih x b c d i (j - 1) (by omega) hxb hbc hcd.le hi hj' with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · -- the angle at `b`: replace `b` by `b - 1`
      obtain ⟨x, hx⟩ : ∃ x : Fin N, (x : ℕ) = b - 1 := ⟨⟨b - 1, by omega⟩, rfl⟩
      have hax : a ≤ x := Fin.le_def.2 (by omega)
      have hxb : x < b := Fin.lt_def.2 (by omega)
      have hlt := dist_lt_at_b hv hax hxb hbc hb
      rw [dist_comm (v c) (v b), dist_comm (v c) (v x)] at hlt
      have hi' := rank_lt_of_dist_lt v hlt hi
      rcases ih a x c d (i - 1) j (by omega) hax (hxb.trans hbc) hcd.le hi' hj with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · -- the angle at `c`: replace `c` by `c + 1`
      obtain ⟨x, hx⟩ : ∃ x : Fin N, (x : ℕ) = c + 1 := ⟨⟨c + 1, by omega⟩, rfl⟩
      have hcx : c < x := Fin.lt_def.2 (by omega)
      have hxd : x ≤ d := Fin.le_def.2 (by omega)
      have hlt := dist_lt_at_c hv hbc hcx hxd hc
      have hi' := rank_lt_of_dist_lt v hlt hi
      rcases ih a b x d (i - 1) j (by omega) hab.le (hbc.trans hcx) hxd hi' hj with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · -- the angle at `d`: replace `d` by `d - 1`
      obtain ⟨x, hx⟩ : ∃ x : Fin N, (x : ℕ) = d - 1 := ⟨⟨d - 1, by omega⟩, rfl⟩
      have hcx : c ≤ x := Fin.le_def.2 (by omega)
      have hxd : x < d := Fin.lt_def.2 (by omega)
      have hlt := dist_lt_at_d hv (hab.trans hbc) hcx hxd hd
      have hj' := rank_lt_of_dist_lt v hlt hj
      rcases ih a b c x i (j - 1) (by omega) hab.le hbc hcx hi hj' with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)

end Polygon

open scoped Classical in
/-- **Morić–Pritchard, Fact 3.3.** -/
theorem moricPritchard : MoricPritchard := by
  intro N v hv a b c d i j hab hbc hcd _ _ hi hj
  exact moric_aux hv (i + j) a b c d i j le_rfl hab hbc hcd hi hj

end RareDistances.MoricAux
