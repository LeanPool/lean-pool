/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Lemma 3.1 (No heavy circle), part 2: convexity of the curve `cos y = C + B cos x`.

`F B C x = arccos (C + B cos x)`. Its derivative is `B sin x / sin y > 0`, and

  `(B sin x / sin y)² = B² (1 - t²) / (1 - (C + B t)²)`,  `t = cos x`.

For `t₁ = cos x₁ > t₂ = cos x₂` the difference of the two values has the sign of
`Mpol B C t₁ t₂ = (1 - B² - C²)(t₁ + t₂) - 2BC(1 + t₁ t₂)`, the polar form of the numerator
`-BC + (1 - B² - C²) t - BC t²` of `f''`. Unless `(B, C) = (1, 0)`, there is an
`r` such that `Mpol` has a constant sign on `(-1, r)²` and on `(r, 1)²`; hence `F B C` is
strictly convex or strictly concave on each of the two pieces `cos x < r`, `cos x > r` of
its domain.
-/

@[expose] public section

namespace RareDistances.CircleAux

open Real

/-! ### The derivative of `arccos` -/

theorem sin_arccos_pos {u : ℝ} (h1 : -1 < u) (h2 : u < 1) : 0 < sin (arccos u) :=
  sin_pos_of_pos_of_lt_pi (arccos_pos.2 h2) (arccos_lt_pi.2 h1)

theorem hasDerivAt_arccos' {u : ℝ} (h1 : -1 < u) (h2 : u < 1) :
    HasDerivAt arccos (-(1 / sin (arccos u))) u := by
  have hpos := sin_arccos_pos h1 h2
  have hcos : HasDerivAt cos (-sin (arccos u)) (arccos u) := hasDerivAt_cos _
  have hev : ∀ᶠ y in nhds u, cos (arccos y) = y := by
    filter_upwards [Ioo_mem_nhds h1 h2] with y hy
    exact cos_arccos hy.1.le hy.2.le
  have key := HasDerivAt.of_local_left_inverse continuous_arccos.continuousAt hcos
    (neg_ne_zero.2 hpos.ne') hev
  convert key using 1
  rw [inv_neg, one_div]

/-! ### The function `F` -/

/-- `F B C x = arccos (C + B cos x)`: the function `y = f(x)` with `cos y = C + B cos x`. -/
noncomputable def F (B C x : ℝ) : ℝ := arccos (C + B * cos x)

theorem continuous_F (B C : ℝ) : Continuous (F B C) :=
  continuous_arccos.comp (continuous_const.add (continuous_const.mul continuous_cos))

theorem cos_F {B C x : ℝ} (h1 : -1 ≤ C + B * cos x) (h2 : C + B * cos x ≤ 1) :
    cos (F B C x) = C + B * cos x :=
  cos_arccos h1 h2

theorem sin_F_pos {B C x : ℝ} (h1 : -1 < C + B * cos x) (h2 : C + B * cos x < 1) :
    0 < sin (F B C x) :=
  sin_arccos_pos h1 h2

theorem sin_F_sq {B C x : ℝ} (h1 : -1 < C + B * cos x) (h2 : C + B * cos x < 1) :
    sin (F B C x) ^ 2 = 1 - (C + B * cos x) ^ 2 := by
  rw [sin_sq, cos_F h1.le h2.le]

theorem hasDerivAt_F {B C x : ℝ} (h1 : -1 < C + B * cos x) (h2 : C + B * cos x < 1) :
    HasDerivAt (F B C) (B * sin x / sin (F B C x)) x := by
  have hg : HasDerivAt (fun x => C + B * cos x) (B * -sin x) x :=
    ((hasDerivAt_cos x).const_mul B).const_add C
  have key : HasDerivAt (F B C) (-(1 / sin (arccos (C + B * cos x))) * (B * -sin x)) x :=
    (hasDerivAt_arccos' h1 h2).comp x hg
  have hpos : 0 < sin (arccos (C + B * cos x)) := sin_F_pos h1 h2
  convert key using 1
  unfold F
  field_simp

theorem deriv_F {B C x : ℝ} (h1 : -1 < C + B * cos x) (h2 : C + B * cos x < 1) :
    deriv (F B C) x = B * sin x / sin (F B C x) :=
  (hasDerivAt_F h1 h2).deriv

/-- The polar form of the numerator of `f''`. -/
def Mpol (B C t₁ t₂ : ℝ) : ℝ := (1 - B ^ 2 - C ^ 2) * (t₁ + t₂) - 2 * B * C * (1 + t₁ * t₂)

/-- Comparison of the squares of the derivative at two points. -/
theorem sq_cmp {B C t₁ t₂ : ℝ} :
    (1 - t₁ ^ 2) * (1 - (C + B * t₂) ^ 2) - (1 - t₂ ^ 2) * (1 - (C + B * t₁) ^ 2) =
      (t₂ - t₁) * Mpol B C t₁ t₂ := by
  unfold Mpol; ring

theorem cos_mem_Ioo {x : ℝ} (h0 : 0 < x) (hπ : x < π) : -1 < cos x ∧ cos x < 1 := by
  constructor
  · have := cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
    rwa [cos_pi] at this
  · have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le h0
    rwa [cos_zero] at this

/-- The key inequality on products of sines. -/
theorem sin_mul_lt {B C x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁' : x₁ < π) (hx₂ : 0 < x₂)
    (hx₂' : x₂ < π) (h12 : x₁ < x₂)
    (h1 : -1 < C + B * cos x₁) (h1' : C + B * cos x₁ < 1)
    (h2 : -1 < C + B * cos x₂) (h2' : C + B * cos x₂ < 1)
    (hM : 0 < Mpol B C (cos x₁) (cos x₂)) :
    sin x₁ * sin (F B C x₂) < sin x₂ * sin (F B C x₁) := by
  have hs1 := sin_pos_of_pos_of_lt_pi hx₁ hx₁'
  have hs2 := sin_pos_of_pos_of_lt_pi hx₂ hx₂'
  have hS1 := sin_F_pos h1 h1'
  have hS2 := sin_F_pos h2 h2'
  have hcos : cos x₂ < cos x₁ := cos_lt_cos_of_nonneg_of_le_pi hx₁.le hx₂'.le h12
  apply lt_of_pow_lt_pow_left₀ 2 (mul_pos hs2 hS1).le
  rw [mul_pow, mul_pow, sin_F_sq h1 h1', sin_F_sq h2 h2', sin_sq x₁, sin_sq x₂]
  have := sq_cmp (B := B) (C := C) (t₁ := cos x₁) (t₂ := cos x₂)
  have hneg : (cos x₂ - cos x₁) * Mpol B C (cos x₁) (cos x₂) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hM
  linarith

theorem sin_mul_gt {B C x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁' : x₁ < π) (hx₂ : 0 < x₂)
    (hx₂' : x₂ < π) (h12 : x₁ < x₂)
    (h1 : -1 < C + B * cos x₁) (h1' : C + B * cos x₁ < 1)
    (h2 : -1 < C + B * cos x₂) (h2' : C + B * cos x₂ < 1)
    (hM : Mpol B C (cos x₁) (cos x₂) < 0) :
    sin x₂ * sin (F B C x₁) < sin x₁ * sin (F B C x₂) := by
  have hs1 := sin_pos_of_pos_of_lt_pi hx₁ hx₁'
  have hs2 := sin_pos_of_pos_of_lt_pi hx₂ hx₂'
  have hS1 := sin_F_pos h1 h1'
  have hS2 := sin_F_pos h2 h2'
  have hcos : cos x₂ < cos x₁ := cos_lt_cos_of_nonneg_of_le_pi hx₁.le hx₂'.le h12
  apply lt_of_pow_lt_pow_left₀ 2 (mul_pos hs1 hS2).le
  rw [mul_pow, mul_pow, sin_F_sq h1 h1', sin_F_sq h2 h2', sin_sq x₁, sin_sq x₂]
  have := sq_cmp (B := B) (C := C) (t₁ := cos x₁) (t₂ := cos x₂)
  have hpos : 0 < (cos x₂ - cos x₁) * Mpol B C (cos x₁) (cos x₂) :=
    mul_pos_of_neg_of_neg (by linarith) hM
  linarith

theorem deriv_F_lt {B C x₁ x₂ : ℝ} (hB : 0 < B) (hx₁ : 0 < x₁) (hx₁' : x₁ < π) (hx₂ : 0 < x₂)
    (hx₂' : x₂ < π) (h12 : x₁ < x₂)
    (h1 : -1 < C + B * cos x₁) (h1' : C + B * cos x₁ < 1)
    (h2 : -1 < C + B * cos x₂) (h2' : C + B * cos x₂ < 1)
    (hM : 0 < Mpol B C (cos x₁) (cos x₂)) :
    deriv (F B C) x₁ < deriv (F B C) x₂ := by
  rw [deriv_F h1 h1', deriv_F h2 h2', div_lt_div_iff₀ (sin_F_pos h1 h1') (sin_F_pos h2 h2')]
  have := sin_mul_lt hx₁ hx₁' hx₂ hx₂' h12 h1 h1' h2 h2' hM
  have := mul_lt_mul_of_pos_left this hB
  linarith

theorem deriv_F_gt {B C x₁ x₂ : ℝ} (hB : 0 < B) (hx₁ : 0 < x₁) (hx₁' : x₁ < π) (hx₂ : 0 < x₂)
    (hx₂' : x₂ < π) (h12 : x₁ < x₂)
    (h1 : -1 < C + B * cos x₁) (h1' : C + B * cos x₁ < 1)
    (h2 : -1 < C + B * cos x₂) (h2' : C + B * cos x₂ < 1)
    (hM : Mpol B C (cos x₁) (cos x₂) < 0) :
    deriv (F B C) x₂ < deriv (F B C) x₁ := by
  rw [deriv_F h1 h1', deriv_F h2 h2', div_lt_div_iff₀ (sin_F_pos h2 h2') (sin_F_pos h1 h1')]
  have := sin_mul_gt hx₁ hx₁' hx₂ hx₂' h12 h1 h1' h2 h2' hM
  have := mul_lt_mul_of_pos_left this hB
  linarith

/-! ### The pieces -/

/-- The part of the open domain of `F B C` in `(0, π)` where `lo < cos x < hi`. -/
def piece (B C lo hi : ℝ) : Set ℝ :=
  {x | 0 < x ∧ x < π ∧ -1 < C + B * cos x ∧ C + B * cos x < 1 ∧ lo < cos x ∧ cos x < hi}

theorem convex_piece {B : ℝ} (hB : 0 < B) (C lo hi : ℝ) : Convex ℝ (piece B C lo hi) := by
  apply Set.OrdConnected.convex
  refine ⟨fun x hx y hy z hz => ?_⟩
  obtain ⟨hx0, hxπ, hx1, hx2, hx3, hx4⟩ := hx
  obtain ⟨hy0, hyπ, hy1, hy2, hy3, hy4⟩ := hy
  have hzx : cos z ≤ cos x :=
    cos_le_cos_of_nonneg_of_le_pi hx0.le (hz.2.trans hyπ.le) hz.1
  have hyz : cos y ≤ cos z :=
    cos_le_cos_of_nonneg_of_le_pi (hx0.le.trans hz.1) hyπ.le hz.2
  have e1 : B * cos z ≤ B * cos x := mul_le_mul_of_nonneg_left hzx hB.le
  have e2 : B * cos y ≤ B * cos z := mul_le_mul_of_nonneg_left hyz hB.le
  exact ⟨lt_of_lt_of_le hx0 hz.1, lt_of_le_of_lt hz.2 hyπ, by linarith, by linarith,
    by linarith, by linarith⟩

theorem strictConvexOn_F {B C lo hi : ℝ} (hB : 0 < B)
    (hM : ∀ t₁ t₂ : ℝ, -1 < t₁ → t₁ < 1 → -1 < t₂ → t₂ < 1 → lo < t₁ → t₁ < hi → lo < t₂ →
      t₂ < hi → 0 < Mpol B C t₁ t₂) :
    StrictConvexOn ℝ (piece B C lo hi) (F B C) := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_piece hB C lo hi)
    (continuous_F B C).continuousOn
  intro x₁ hx₁ x₂ hx₂ h12
  obtain ⟨hx0, hxπ, hx1, hx2, hx3, hx4⟩ := interior_subset hx₁
  obtain ⟨hy0, hyπ, hy1, hy2, hy3, hy4⟩ := interior_subset hx₂
  exact deriv_F_lt hB hx0 hxπ hy0 hyπ h12 hx1 hx2 hy1 hy2
    (hM _ _ (cos_mem_Ioo hx0 hxπ).1 (cos_mem_Ioo hx0 hxπ).2 (cos_mem_Ioo hy0 hyπ).1
      (cos_mem_Ioo hy0 hyπ).2 hx3 hx4 hy3 hy4)

theorem strictConcaveOn_F {B C lo hi : ℝ} (hB : 0 < B)
    (hM : ∀ t₁ t₂ : ℝ, -1 < t₁ → t₁ < 1 → -1 < t₂ → t₂ < 1 → lo < t₁ → t₁ < hi → lo < t₂ →
      t₂ < hi → Mpol B C t₁ t₂ < 0) :
    StrictConcaveOn ℝ (piece B C lo hi) (F B C) := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_piece hB C lo hi)
    (continuous_F B C).continuousOn
  intro x₁ hx₁ x₂ hx₂ h12
  obtain ⟨hx0, hxπ, hx1, hx2, hx3, hx4⟩ := interior_subset hx₁
  obtain ⟨hy0, hyπ, hy1, hy2, hy3, hy4⟩ := interior_subset hx₂
  exact deriv_F_gt hB hx0 hxπ hy0 hyπ h12 hx1 hx2 hy1 hy2
    (hM _ _ (cos_mem_Ioo hx0 hxπ).1 (cos_mem_Ioo hx0 hxπ).2 (cos_mem_Ioo hy0 hyπ).1
      (cos_mem_Ioo hy0 hyπ).2 hx3 hx4 hy3 hy4)

/-! ### The sign of the polar form -/

/-- `a (t₁ + t₂) - b (1 + t₁ t₂)`. -/
def Mab (a b t₁ t₂ : ℝ) : ℝ := a * (t₁ + t₂) - b * (1 + t₁ * t₂)

theorem Mpol_eq (B C t₁ t₂ : ℝ) : Mpol B C t₁ t₂ = Mab (1 - B ^ 2 - C ^ 2) (2 * B * C) t₁ t₂ :=
  rfl

/-- If `|a| ≤ b` then the form is negative on `(-1, 1)²`. -/
theorem Mab_neg_of_abs_le {a b t₁ t₂ : ℝ} (hb : 0 < b) (h1 : -b ≤ a) (h2 : a ≤ b)
    (ht₁ : -1 < t₁) (ht₁' : t₁ < 1) (ht₂ : -1 < t₂) (ht₂' : t₂ < 1) : Mab a b t₁ t₂ < 0 := by
  unfold Mab
  have e1 : 0 < (1 - t₁) * (1 - t₂) := mul_pos (by linarith) (by linarith)
  have e2 : 0 < (1 + t₁) * (1 + t₂) := mul_pos (by linarith) (by linarith)
  rcases le_total 0 (t₁ + t₂) with h | h
  · have e3 : a * (t₁ + t₂) ≤ b * (t₁ + t₂) := mul_le_mul_of_nonneg_right h2 h
    have e4 : 0 < b * ((1 - t₁) * (1 - t₂)) := mul_pos hb e1
    linarith
  · have e3 : (-b) * (-(t₁ + t₂)) ≤ a * (-(t₁ + t₂)) := by
      have := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ -(t₁ + t₂))
      linarith
    have e4 : 0 < b * ((1 + t₁) * (1 + t₂)) := mul_pos hb e2
    linarith

theorem Mab_neg (a b t₁ t₂ : ℝ) : Mab (-a) (-b) t₁ t₂ = -Mab a b t₁ t₂ := by
  unfold Mab; ring

/-- If `|a| ≤ |b|` and `b ≠ 0` then the form has a constant sign on `(-1, 1)²`. -/
theorem Mab_sign_of_abs_le {a b : ℝ} (hb : b ≠ 0) (hab : |a| ≤ |b|) :
    (∀ t₁ t₂ : ℝ, -1 < t₁ → t₁ < 1 → -1 < t₂ → t₂ < 1 → 0 < Mab a b t₁ t₂) ∨
    (∀ t₁ t₂ : ℝ, -1 < t₁ → t₁ < 1 → -1 < t₂ → t₂ < 1 → Mab a b t₁ t₂ < 0) := by
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · left
    intro t₁ t₂ h1 h1' h2 h2'
    rw [abs_of_neg hneg] at hab
    have := Mab_neg_of_abs_le (a := -a) (b := -b) (by linarith)
      (by linarith [neg_abs_le a, le_abs_self a]) (by linarith [neg_abs_le a, le_abs_self a])
      h1 h1' h2 h2'
    rw [Mab_neg] at this
    linarith
  · right
    intro t₁ t₂ h1 h1' h2 h2'
    rw [abs_of_pos hpos] at hab
    exact Mab_neg_of_abs_le hpos (by linarith [neg_abs_le a, le_abs_self a])
      (by linarith [neg_abs_le a, le_abs_self a]) h1 h1' h2 h2'

/-- The form in terms of a root `r` of `b (1 + r²) = 2 a r`. -/
theorem Mab_root {a b r t₁ t₂ : ℝ} (hr : b * (1 + r ^ 2) = 2 * a * r) :
    Mab a b t₁ t₂ * (1 + r ^ 2) =
      a * ((t₁ - r) * (1 - r * t₂) + (t₂ - r) * (1 - r * t₁)) := by
  unfold Mab
  linear_combination -(1 + t₁ * t₂) * hr

theorem one_sub_mul_pos {r t : ℝ} (hr : -1 < r) (hr' : r < 1) (ht : -1 < t) (ht' : t < 1) :
    0 < 1 - r * t := by
  have h1 : 0 < (1 - r) * (1 + t) := mul_pos (by linarith) (by linarith)
  have h2 : 0 < (1 + r) * (1 - t) := mul_pos (by linarith) (by linarith)
  linarith

/-- To the right of the root the form has the sign of `a`. -/
theorem Mab_right {a b r t₁ t₂ : ℝ} (ha : 0 < a) (hr : b * (1 + r ^ 2) = 2 * a * r)
    (hr1 : -1 < r) (hr2 : r < 1) (ht₁ : r < t₁) (ht₁' : t₁ < 1) (ht₂ : r < t₂) (ht₂' : t₂ < 1) :
    0 < Mab a b t₁ t₂ := by
  have h1 := one_sub_mul_pos hr1 hr2 (hr1.trans ht₂) ht₂'
  have h2 := one_sub_mul_pos hr1 hr2 (hr1.trans ht₁) ht₁'
  have h3 : 0 < (t₁ - r) * (1 - r * t₂) + (t₂ - r) * (1 - r * t₁) :=
    add_pos (mul_pos (sub_pos.2 ht₁) h1) (mul_pos (sub_pos.2 ht₂) h2)
  have h4 : 0 < Mab a b t₁ t₂ * (1 + r ^ 2) := by
    rw [Mab_root hr]; exact mul_pos ha h3
  have h5 : (0 : ℝ) < 1 + r ^ 2 := by positivity
  by_contra hcon
  have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) h5.le
  linarith

/-- To the left of the root the form has the sign of `-a`. -/
theorem Mab_left {a b r t₁ t₂ : ℝ} (ha : 0 < a) (hr : b * (1 + r ^ 2) = 2 * a * r)
    (hr1 : -1 < r) (hr2 : r < 1) (ht₁ : -1 < t₁) (ht₁' : t₁ < r) (ht₂ : -1 < t₂) (ht₂' : t₂ < r) :
    Mab a b t₁ t₂ < 0 := by
  have h1 := one_sub_mul_pos hr1 hr2 ht₂ (ht₂'.trans hr2)
  have h2 := one_sub_mul_pos hr1 hr2 ht₁ (ht₁'.trans hr2)
  have h3 : (t₁ - r) * (1 - r * t₂) + (t₂ - r) * (1 - r * t₁) < 0 :=
    add_neg (mul_neg_of_neg_of_pos (sub_neg.2 ht₁') h1) (mul_neg_of_neg_of_pos (sub_neg.2 ht₂') h2)
  have h4 : Mab a b t₁ t₂ * (1 + r ^ 2) < 0 := by
    rw [Mab_root hr]; exact mul_neg_of_pos_of_neg ha h3
  have h5 : (0 : ℝ) < 1 + r ^ 2 := by positivity
  by_contra hcon
  have := mul_nonneg (not_lt.1 hcon) h5.le
  linarith

/-- A root of `b (1 + r²) = 2 a r` in `(-1, 1)` when `|b| < a`. -/
theorem exists_root {a b : ℝ} (h1 : -a < b) (h2 : b < a) :
    ∃ r : ℝ, -1 < r ∧ r < 1 ∧ b * (1 + r ^ 2) = 2 * a * r := by
  have ha : 0 < a := by linarith
  have hnn : 0 ≤ a ^ 2 - b ^ 2 := by nlinarith
  have hs := sq_sqrt hnn
  have hs0 := sqrt_nonneg (a ^ 2 - b ^ 2)
  set s := √(a ^ 2 - b ^ 2) with hsdef
  have hden : 0 < a + s := by linarith
  refine ⟨b / (a + s), ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hden]; linarith
  · rw [div_lt_iff₀ hden]; linarith
  · field_simp
    linear_combination b * hs

/-- **The sign pattern of the polar form.** Unless `a = b = 0`, there is an `r` such that
the form has a constant sign on `(-1, r)²` and a constant sign on `(r, 1)²`. -/
theorem Mab_split {a b : ℝ} (hab : ¬ (a = 0 ∧ b = 0)) :
    ∃ r : ℝ,
      ((∀ t₁ t₂ : ℝ, -1 < t₁ → t₁ < 1 → -1 < t₂ → t₂ < 1 → t₁ < r → t₂ < r →
          0 < Mab a b t₁ t₂) ∨
        (∀ t₁ t₂ : ℝ, -1 < t₁ → t₁ < 1 → -1 < t₂ → t₂ < 1 → t₁ < r → t₂ < r →
          Mab a b t₁ t₂ < 0)) ∧
      ((∀ t₁ t₂ : ℝ, -1 < t₁ → t₁ < 1 → -1 < t₂ → t₂ < 1 → r < t₁ → r < t₂ →
          0 < Mab a b t₁ t₂) ∨
        (∀ t₁ t₂ : ℝ, -1 < t₁ → t₁ < 1 → -1 < t₂ → t₂ < 1 → r < t₁ → r < t₂ →
          Mab a b t₁ t₂ < 0)) := by
  rcases le_or_gt |a| |b| with hle | hlt
  · have hb : b ≠ 0 := by
      intro hb
      rw [hb, abs_zero] at hle
      exact hab ⟨abs_nonpos_iff.1 hle, hb⟩
    refine ⟨0, ?_, ?_⟩
    · rcases Mab_sign_of_abs_le hb hle with h | h
      · exact Or.inl fun t₁ t₂ h1 h1' h2 h2' _ _ => h t₁ t₂ h1 h1' h2 h2'
      · exact Or.inr fun t₁ t₂ h1 h1' h2 h2' _ _ => h t₁ t₂ h1 h1' h2 h2'
    · rcases Mab_sign_of_abs_le hb hle with h | h
      · exact Or.inl fun t₁ t₂ h1 h1' h2 h2' _ _ => h t₁ t₂ h1 h1' h2 h2'
      · exact Or.inr fun t₁ t₂ h1 h1' h2 h2' _ _ => h t₁ t₂ h1 h1' h2 h2'
  · rcases lt_or_ge 0 a with ha | ha
    · rw [abs_of_pos ha] at hlt
      obtain ⟨r, hr1, hr2, hr⟩ := exists_root (a := a) (b := b)
        (by linarith [neg_abs_le b]) (by linarith [le_abs_self b])
      refine ⟨r, Or.inr ?_, Or.inl ?_⟩
      · intro t₁ t₂ h1 _ h2 _ h3 h4
        exact Mab_left ha hr hr1 hr2 h1 h3 h2 h4
      · intro t₁ t₂ _ h1' _ h2' h3 h4
        exact Mab_right ha hr hr1 hr2 h3 h1' h4 h2'
    · have ha' : a < 0 := by
        rcases eq_or_lt_of_le ha with h | h
        · rw [h, abs_zero] at hlt
          exact absurd hlt (not_lt.2 (abs_nonneg b))
        · exact h
      rw [abs_of_neg ha'] at hlt
      obtain ⟨r, hr1, hr2, hr⟩ := exists_root (a := -a) (b := -b)
        (by linarith [le_abs_self b]) (by linarith [neg_abs_le b])
      refine ⟨r, Or.inl ?_, Or.inr ?_⟩
      · intro t₁ t₂ h1 _ h2 _ h3 h4
        have := Mab_left (by linarith : 0 < -a) hr hr1 hr2 h1 h3 h2 h4
        rw [Mab_neg] at this
        linarith
      · intro t₁ t₂ _ h1' _ h2' h3 h4
        have := Mab_right (by linarith : 0 < -a) hr hr1 hr2 h3 h1' h4 h2'
        rw [Mab_neg] at this
        linarith

/-- **Convexity of `cos y = C + B cos x`.** Unless `(B, C) = (1, 0)`, there is an `r` such
that `F B C` is strictly convex or strictly concave on each of the two pieces `cos x < r`
and `r < cos x` of its open domain in `(0, π)`. -/
theorem exists_split {B C : ℝ} (hB : 0 < B) (hdeg : ¬ (B = 1 ∧ C = 0)) :
    ∃ r : ℝ,
      (StrictConvexOn ℝ (piece B C (-2) r) (F B C) ∨
        StrictConcaveOn ℝ (piece B C (-2) r) (F B C)) ∧
      (StrictConvexOn ℝ (piece B C r 2) (F B C) ∨
        StrictConcaveOn ℝ (piece B C r 2) (F B C)) := by
  have hab : ¬ (1 - B ^ 2 - C ^ 2 = 0 ∧ 2 * B * C = 0) := by
    rintro ⟨h1, h2⟩
    have hC : C = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · linarith [(mul_eq_zero.1 h).resolve_left (by norm_num)]
      · exact h
    rw [hC] at h1
    have hB1 : (B - 1) * (B + 1) = 0 := by ring_nf; ring_nf at h1; linarith
    rcases mul_eq_zero.1 hB1 with h | h
    · exact hdeg ⟨by linarith, hC⟩
    · linarith
  obtain ⟨r, hL, hR⟩ := Mab_split hab
  refine ⟨r, ?_, ?_⟩
  · rcases hL with h | h
    · exact Or.inl (strictConvexOn_F hB fun t₁ t₂ h1 h1' h2 h2' _ h3 _ h4 =>
        h t₁ t₂ h1 h1' h2 h2' h3 h4)
    · exact Or.inr (strictConcaveOn_F hB fun t₁ t₂ h1 h1' h2 h2' _ h3 _ h4 =>
        h t₁ t₂ h1 h1' h2 h2' h3 h4)
  · rcases hR with h | h
    · exact Or.inl (strictConvexOn_F hB fun t₁ t₂ h1 h1' h2 h2' h3 _ h4 _ =>
        h t₁ t₂ h1 h1' h2 h2' h3 h4)
    · exact Or.inr (strictConcaveOn_F hB fun t₁ t₂ h1 h1' h2 h2' h3 _ h4 _ =>
        h t₁ t₂ h1 h1' h2 h2' h3 h4)

end RareDistances.CircleAux
