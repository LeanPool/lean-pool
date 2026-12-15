/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.FewAuxBasic

/-!
Lemma 5.1 (Few layers), auxiliary file 3: Step 1.

If `p` is an interior point of an arc `X` (at least `J` points of `X` on either side) and
`|pq|` is a top-`J` length, then `q` lies well inside the layer of `X`:
`V t q - V t p > 4/5 |pq|` (`interior_edge`). Consequently two arcs joined by a long edge
between interior points face each other (`sep_of_edge`).
-/

@[expose] public section

open Finset

namespace RareDistances.FewAux

open scoped Real

/-! ### Distances growing along one side -/

open scoped Classical in
/-- If the distance from `q` increases along `X` to the right of `p`, and `X` has at least
`J` points to the right of `p`, then `|pq|` is not a top-`J` length. -/
theorem not_top_of_grow {A : Finset ℂ} {J : ℕ} {X : Finset ℂ} (hXA : X ⊆ A) (u : ℂ → ℝ)
    {p q : ℂ} (hq : q ∈ A) (hp : p ∈ X) (hinj : Set.InjOn u X)
    (hgrow : ∀ z ∈ X, ∀ z' ∈ X, u p ≤ u z → u z < u z' → dist z q < dist z' q)
    (hJ : J ≤ #(X.filter fun z => u p < u z)) : dist p q ∉ topSet A J := by
  intro htop
  have hr := (mem_topSet.1 htop).2
  have hfar : ∀ z ∈ X.filter (fun z => u p < u z), dist p q < dist z q := fun z hz =>
    hgrow p hp z (mem_filter.1 hz).1 le_rfl (mem_filter.1 hz).2
  have hinjZ : Set.InjOn (fun z => dist z q) (X.filter fun z => u p < u z) := by
    intro z hz z' hz' h
    by_contra hne
    have hz1 := mem_filter.1 hz
    have hz1' := mem_filter.1 hz'
    have hne' : u z ≠ u z' := fun h' => hne (hinj hz1.1 hz1'.1 h')
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · exact absurd h (ne_of_lt (hgrow z hz1.1 z' hz1'.1 hz1.2.le hlt))
    · exact absurd h (ne_of_gt (hgrow z' hz1'.1 z hz1.1 hz1'.2.le hlt))
  have := le_rank_of_far hq ((filter_subset _ _).trans hXA) dist_nonneg hfar hinjZ
  omega

open scoped Classical in
theorem real_grow {P h a₁ b₁ a b d : ℝ} (hd : 0 ≤ d) (hP : 3 / 5 * d ≤ P) (hh : |h| ≤ d)
    (ha₁ : 0 ≤ a₁) (hb₁ : |b₁| ≤ 1 / 10 * a₁) (ha : 0 < a) (hb : |b| ≤ 1 / 10 * a) :
    (P + a₁) ^ 2 + (h + b₁) ^ 2 < (P + a₁ + a) ^ 2 + (h + b₁ + b) ^ 2 := by
  obtain ⟨hh1, hh2⟩ := abs_le.1 hh
  obtain ⟨hb11, hb12⟩ := abs_le.1 hb₁
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have h1 := mul_nonneg (sub_nonneg.2 hb2)
    (by linarith : (0 : ℝ) ≤ (d + 1 / 10 * a₁) - (h + b₁))
  have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 10 * a + b)
    (by linarith : (0 : ℝ) ≤ (d + 1 / 10 * a₁) + (h + b₁))
  have h3 := mul_nonneg ha.le hd
  have h4 := mul_nonneg ha.le ha₁
  have h5 := mul_pos ha ha
  have h6 := sq_nonneg b
  have h7 := mul_nonneg ha.le (sub_nonneg.2 hP)
  linarith

open scoped Classical in
/-- Step 1, first half, in abstract coordinates `(u, v)`: if `q` is far to the left of `p`,
the distance from `q` increases along `X` to the right of `p`. -/
theorem grow_of_side {u v : ℂ → ℝ}
    (hdist : ∀ z w : ℂ, dist z w ^ 2 = (u z - u w) ^ 2 + (v z - v w) ^ 2) {X : Finset ℂ}
    (hlip : ∀ z ∈ X, ∀ z' ∈ X, |v z' - v z| ≤ 1 / 10 * |u z' - u z|) {p q : ℂ} (hp : p ∈ X)
    (hside : 3 / 5 * dist p q ≤ u p - u q) :
    ∀ z ∈ X, ∀ z' ∈ X, u p ≤ u z → u z < u z' → dist z q < dist z' q := by
  intro z hz z' hz' hpz hzz'
  have hh : |v p - v q| ≤ dist p q := by
    refine abs_le_of_sq_le_sq ?_ dist_nonneg
    have := hdist p q
    nlinarith [sq_nonneg (u p - u q)]
  have hb₁ := hlip p hp z hz
  rw [abs_of_nonneg (sub_nonneg.2 hpz)] at hb₁
  have hb := hlip z hz z' hz'
  rw [abs_of_pos (sub_pos.2 hzz')] at hb
  have key := real_grow dist_nonneg hside hh (sub_nonneg.2 hpz) hb₁ (sub_pos.2 hzz') hb
  refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
  rw [hdist z q, hdist z' q]
  have e1 : u z - u q = u p - u q + (u z - u p) := by ring
  have e2 : v z - v q = v p - v q + (v z - v p) := by ring
  have e3 : u z' - u q = u p - u q + (u z - u p) + (u z' - u z) := by ring
  have e4 : v z' - v q = v p - v q + (v z - v p) + (v z' - v z) := by ring
  rw [e1, e2, e3, e4]
  exact key

/-! ### Strict quasi-convexity of the distance from an outer point -/

open scoped Classical in
theorem real_quasi {a c x y₁ y₂ y₃ : ℝ} (ha : 0 < a) (hc : 0 < c) (hy₂ : 0 < y₂)
    (hconv : (a + c) * y₂ < c * y₁ + a * y₃) :
    x ^ 2 + y₂ ^ 2 < (x - a) ^ 2 + y₁ ^ 2 ∨ x ^ 2 + y₂ ^ 2 < (x + c) ^ 2 + y₃ ^ 2 := by
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  obtain ⟨hg1, hg3⟩ := hcon
  have h1 : c * y₁ ^ 2 + a * y₃ ^ 2 ≤ (a + c) * y₂ ^ 2 - a * c * (a + c) := by
    have e1 := mul_nonneg hc.le (sub_nonneg.2 hg1)
    have e2 := mul_nonneg ha.le (sub_nonneg.2 hg3)
    linarith
  have h0 : 0 ≤ (a + c) * y₂ := by positivity
  have h3 : ((a + c) * y₂) ^ 2 < (c * y₁ + a * y₃) ^ 2 := pow_lt_pow_left₀ hconv h0 two_ne_zero
  have h4 : (c * y₁ + a * y₃) ^ 2 ≤ (a + c) * (c * y₁ ^ 2 + a * y₃ ^ 2) := by
    have := mul_nonneg (mul_nonneg ha.le hc.le) (sq_nonneg (y₁ - y₃))
    linarith
  have h5 : (a + c) * (c * y₁ ^ 2 + a * y₃ ^ 2) ≤
      (a + c) * ((a + c) * y₂ ^ 2 - a * c * (a + c)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h6 : 0 < a * c * (a + c) * (a + c) := by positivity
  linarith

open scoped Classical in
/-- A strictly quasi-convex function on a finite ordered set increases on one side of
every point. -/
theorem grow_or_grow {X : Finset ℂ} {u g : ℂ → ℝ}
    (hq : ∀ z₁ ∈ X, ∀ z₂ ∈ X, ∀ z₃ ∈ X, u z₁ < u z₂ → u z₂ < u z₃ → g z₂ < g z₁ ∨ g z₂ < g z₃)
    (p : ℂ) :
    (∀ z ∈ X, ∀ z' ∈ X, u p ≤ u z → u z < u z' → g z < g z') ∨
      (∀ z ∈ X, ∀ z' ∈ X, u z ≤ u p → u z' < u z → g z < g z') := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  push Not at h1 h2
  obtain ⟨z, hz, z', hz', hpz, hzz', hg⟩ := h1
  obtain ⟨w, hw, w', hw', hwp, hww', hg'⟩ := h2
  rcases lt_or_eq_of_le (hwp.trans hpz) with hlt | heq
  · rcases hq w' hw' w hw z hz hww' hlt with h | h
    · linarith
    · rcases hq w hw z hz z' hz' hlt hzz' with h' | h'
      · linarith
      · linarith
  · rcases hq w' hw' w hw z' hz' hww' (heq ▸ hzz') with h | h
    · linarith
    · rcases hq w' hw' z hz z' hz' (heq ▸ hww') hzz' with h' | h'
      · linarith
      · linarith

open scoped Classical in
/-- Step 1, second half, in abstract coordinates: if `q` lies strictly below a convex arc,
the distance from `q` is strictly quasi-convex along the arc. -/
theorem quasi_of_below {u v : ℂ → ℝ}
    (hdist : ∀ z w : ℂ, dist z w ^ 2 = (u z - u w) ^ 2 + (v z - v w) ^ 2) {X : Finset ℂ}
    (hconv : ∀ z₁ ∈ X, ∀ z₂ ∈ X, ∀ z₃ ∈ X, u z₁ < u z₂ → u z₂ < u z₃ →
      0 < (u z₂ - u z₁) * (v z₃ - v z₁) - (v z₂ - v z₁) * (u z₃ - u z₁))
    {q : ℂ} (hbelow : ∀ z ∈ X, v q < v z) :
    ∀ z₁ ∈ X, ∀ z₂ ∈ X, ∀ z₃ ∈ X, u z₁ < u z₂ → u z₂ < u z₃ →
      dist z₂ q < dist z₁ q ∨ dist z₂ q < dist z₃ q := by
  intro z₁ h₁ z₂ h₂ z₃ h₃ h12 h23
  have hc := hconv z₁ h₁ z₂ h₂ z₃ h₃ h12 h23
  have hconv' : (u z₂ - u z₁ + (u z₃ - u z₂)) * (v z₂ - v q) <
      (u z₃ - u z₂) * (v z₁ - v q) + (u z₂ - u z₁) * (v z₃ - v q) := by
    linarith
  rcases real_quasi (x := u z₂ - u q) (sub_pos.2 h12) (sub_pos.2 h23)
    (sub_pos.2 (hbelow z₂ h₂)) hconv' with h | h
  · left
    refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
    rw [hdist z₂ q, hdist z₁ q]
    have e : u z₁ - u q = u z₂ - u q - (u z₂ - u z₁) := by ring
    rw [e]
    exact h
  · right
    refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
    rw [hdist z₂ q, hdist z₃ q]
    have e : u z₃ - u q = u z₂ - u q + (u z₃ - u z₂) := by ring
    rw [e]
    exact h

/-! ### Step 1 -/

open scoped Classical in
/-- **Step 1.** If `p` has at least `J` points of the arc `X` on either side, `|pq|` is a
top-`J` length, and `X` is narrower than `|pq|`, then `q` lies on the inner side of `X`,
almost in the normal direction. -/
theorem interior_edge {A : Finset ℂ} {J : ℕ} {t : ℂ} (ht : ‖t‖ = 1) {X : Finset ℂ}
    (hXA : X ⊆ A) (hX : IsArc t X) {p q : ℂ} (hp : p ∈ X) (hq : q ∈ A)
    (hL : J ≤ #(X.filter fun z => U t z < U t p)) (hR : J ≤ #(X.filter fun z => U t p < U t z))
    (htop : dist p q ∈ topSet A J)
    (hwid : ∀ z ∈ X, ∀ z' ∈ X, |U t z' - U t z| ≤ dist p q) :
    4 / 5 * dist p q < V t q - V t p := by
  have hd : 0 < dist p q := pos_of_mem_distSet (topSet_subset A J htop)
  have hdist := dist_sq_UV ht
  have hinj := hX.U_injOn ht
  -- the mirrored coordinates
  have hdist' : ∀ z w : ℂ, dist z w ^ 2 = (-U t z - -U t w) ^ 2 + (V t z - V t w) ^ 2 := by
    intro z w
    rw [hdist z w]
    ring
  have hlip' : ∀ z ∈ X, ∀ z' ∈ X, |V t z' - V t z| ≤ 1 / 10 * |-U t z' - -U t z| := by
    intro z hz z' hz'
    have e : -U t z' - -U t z = -(U t z' - U t z) := by ring
    rw [e, abs_neg]
    exact hX.lip z hz z' hz'
  have hinj' : Set.InjOn (fun z => -U t z) X := fun z hz z' hz' h =>
    hinj hz hz' (neg_injective h)
  have hL' : J ≤ #(X.filter fun z => -U t p < -U t z) := by
    have e : (X.filter fun z => -U t p < -U t z) = X.filter fun z => U t z < U t p :=
      filter_congr fun z _ => neg_lt_neg_iff
    rw [e]
    exact hL
  -- first half
  have h1 : U t p - U t q < 3 / 5 * dist p q := by
    by_contra hcon
    exact not_top_of_grow hXA (U t) hq hp hinj
      (grow_of_side hdist hX.lip hp (not_lt.1 hcon)) hR htop
  have h2 : U t q - U t p < 3 / 5 * dist p q := by
    by_contra hcon
    refine not_top_of_grow hXA (fun z => -U t z) hq hp hinj'
      (grow_of_side (u := fun z => -U t z) hdist' hlip' hp ?_) hL' htop
    have := not_lt.1 hcon
    linarith
  have h3 : (4 / 5 * dist p q) ^ 2 < (V t q - V t p) ^ 2 := by
    have e := hdist p q
    have e1 : (U t p - U t q) ^ 2 < (3 / 5 * dist p q) ^ 2 := by
      apply sq_lt_sq'
      · linarith
      · linarith
    nlinarith
  have h4 : 4 / 5 * dist p q < |V t q - V t p| := by
    have := sq_lt_sq.1 h3
    rwa [abs_of_pos (by positivity)] at this
  rcases le_or_gt 0 (V t q - V t p) with h5 | h5
  · rwa [abs_of_nonneg h5] at h4
  · exfalso
    rw [abs_of_neg h5] at h4
    -- second half: `q` is below the whole arc
    have hbelow : ∀ z ∈ X, V t q < V t z := by
      intro z hz
      have e1 := hX.lip p hp z hz
      have e2 := hwid p hp z hz
      have e3 := (abs_le.1 (e1.trans (mul_le_mul_of_nonneg_left e2 (by norm_num)))).1
      linarith
    have hquasi := quasi_of_below hdist hX.conv hbelow
    rcases grow_or_grow (g := fun z => dist z q) hquasi p with h6 | h6
    · exact not_top_of_grow hXA (U t) hq hp hinj h6 hR htop
    · refine not_top_of_grow hXA (fun z => -U t z) hq hp hinj' ?_ hL' htop
      intro z hz z' hz' hpz hzz'
      exact h6 z hz z' hz' (neg_le_neg_iff.1 hpz) (neg_lt_neg_iff.1 hzz')

open scoped Classical in
/-- An arc of width `w` has diameter at most `2 w`. -/
theorem IsArc.dist_le {t : ℂ} (ht : ‖t‖ = 1) {X : Finset ℂ} (hX : IsArc t X) {w : ℝ}
    (hw : ∀ z ∈ X, ∀ z' ∈ X, |U t z' - U t z| ≤ w) {z z' : ℂ} (hz : z ∈ X) (hz' : z' ∈ X) :
    dist z z' ≤ 2 * w := by
  have h1 := hw z' hz' z hz
  have h2 := hX.lip z' hz' z hz
  have hw0 : 0 ≤ w := (abs_nonneg _).trans h1
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [dist_sq_UV ht z z']
  have h3 : (U t z - U t z') ^ 2 ≤ w ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h4 : (V t z - V t z') ^ 2 ≤ (1 / 10 * w) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))) 2
  nlinarith

open scoped Classical in
/-- **Step 2 (separation).** Two narrow arcs joined by a long top-`J` edge between interior
points face each other. -/
theorem sep_of_edge {A : Finset ℂ} {J : ℕ} {t t' : ℂ} (ht : ‖t‖ = 1) (ht' : ‖t'‖ = 1)
    {X Y : Finset ℂ} (hXA : X ⊆ A) (hYA : Y ⊆ A) (hX : IsArc t X) (hY : IsArc t' Y) {Δ : ℝ}
    (hΔ : ∀ z ∈ A, ∀ z' ∈ A, dist z z' ≤ Δ)
    (hwX : ∀ z ∈ X, ∀ z' ∈ X, |U t z' - U t z| ≤ Δ / 40)
    (hwY : ∀ z ∈ Y, ∀ z' ∈ Y, |U t' z' - U t' z| ≤ Δ / 40) {p q : ℂ} (hp : p ∈ X) (hq : q ∈ Y)
    (hpL : J ≤ #(X.filter fun z => U t z < U t p))
    (hpR : J ≤ #(X.filter fun z => U t p < U t z))
    (hqL : J ≤ #(Y.filter fun z => U t' z < U t' q))
    (hqR : J ≤ #(Y.filter fun z => U t' q < U t' z))
    (htop : dist p q ∈ topSet A J) (hlong : Δ / 2 ≤ dist p q) : Sep t t' X Y := by
  have hd : 0 < dist p q := pos_of_mem_distSet (topSet_subset A J htop)
  have hdΔ : dist p q ≤ Δ := hΔ p (hXA hp) q (hYA hq)
  have e1 : 4 / 5 * dist p q < V t q - V t p :=
    interior_edge ht hXA hX hp (hYA hq) hpL hpR htop
      fun z hz z' hz' => (hwX z hz z' hz').trans (by linarith)
  have e2 : 4 / 5 * dist q p < V t' p - V t' q :=
    interior_edge ht' hYA hY hq (hXA hp) hqL hqR (by rwa [dist_comm])
      fun z hz z' hz' => (hwY z hz z' hz').trans (by rw [dist_comm]; linarith)
  rw [dist_comm] at e2
  constructor
  · intro x hx y hy
    have a1 := (abs_le.1 ((abs_V_sub_le ht y q).trans (hY.dist_le ht' hwY hy hq))).1
    have a2 := (abs_le.1 ((hX.lip x hx p hp).trans
      (mul_le_mul_of_nonneg_left (hwX x hx p hp) (by norm_num)))).1
    have a3 := (abs_U_sub_le ht y x).trans (hΔ y (hYA hy) x (hXA hx))
    linarith
  · intro x hx y hy
    have a1 := (abs_le.1 ((abs_V_sub_le ht' x p).trans (hX.dist_le ht hwX hx hp))).1
    have a2 := (abs_le.1 ((hY.lip y hy q hq).trans
      (mul_le_mul_of_nonneg_left (hwY y hy q hq) (by norm_num)))).1
    have a3 := (abs_U_sub_le ht' x y).trans (hΔ x (hXA hx) y (hYA hy))
    linarith

end RareDistances.FewAux
