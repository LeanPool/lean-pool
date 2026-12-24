/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FieldAt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Deterministic geometry of a composed field with parabolic shape

Input to landscape.tex, Corollary 10.2 (cited there from Dauvergne–Ortmann–Virág,
arXiv:1812.00309v7, Theorem 1.7 and Lemma 13.2). Everything here is deterministic.

`IsComposedParabolic K` collects the two sample-path properties of the directed landscape that the
geodesic argument uses: attained metric composition (DOV Definition 10.1, III) and a locally
uniform, linearly growing error in the parabolic shape (from DOV Corollary 10.7). `IsMidpoint`
says that the two-step sum through `(z, r)` attains `K(x, s; y, t)`.

* `IsMidpoint.trans_right`, `IsMidpoint.trans_left`: midpoints compose;
* `exists_abs_le_of_le_add_one`: near-midpoints are bounded, uniformly in the time;
* `exists_sq_sub_le`: near-midpoints at a small time distance from an endpoint are close to it,
  `(z - v)² ≤ B (r' - r)`.
-/

public section

open Set

namespace KPZIdentification.Geodesics

open KPZDirectedLandscape

/-- The two-step sum of `K` through `(z, r)` attains `K(x, s; y, t)`. -/
@[expose] def IsMidpoint (K : Field) {s r t : ℝ} (hsr : s < r) (hrt : r < t) (x y z : ℝ) : Prop :=
  fieldAt K s t (hsr.trans hrt) x y = fieldAt K s r hsr x z + fieldAt K r t hrt z y

/-- Attained metric composition at all points, and the parabolic shape with an error growing
linearly in space, uniformly over times in each compact interval. -/
structure IsComposedParabolic (K : Field) : Prop where
  /-- The reverse triangle inequality. -/
  add_le : ∀ {s r t : ℝ} (hsr : s < r) (hrt : r < t) (x y z : ℝ),
    fieldAt K s r hsr x z + fieldAt K r t hrt z y ≤ fieldAt K s t (hsr.trans hrt) x y
  /-- The two-step maximum is attained. -/
  exists_midpoint : ∀ {s r t : ℝ} (hsr : s < r) (hrt : r < t) (x y : ℝ),
    ∃ z, IsMidpoint K hsr hrt x y z
  /-- The parabolic shape. -/
  shape : ∀ T : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (s t : ℝ) (h : s < t), |s| ≤ T → |t| ≤ T → ∀ x y : ℝ,
    |fieldAt K s t h x y + (x - y) ^ 2 / (t - s)| ≤ C * (1 + |x| + |y|)

variable {K : Field} {s r r' t x y z v : ℝ}

/-- Midpoints compose to the right: a midpoint `v` at time `r'` between a midpoint `(z, r)` and
the terminal point is a midpoint of the whole pair, and `z` is one between `(x, s)` and
`(v, r')`. -/
theorem IsMidpoint.trans_right (hK : IsComposedParabolic K) {hsr : s < r} {hrr' : r < r'}
    {hr't : r' < t} (hz : IsMidpoint K hsr (hrr'.trans hr't) x y z)
    (hv : IsMidpoint K hrr' hr't z y v) :
    IsMidpoint K (hsr.trans hrr') hr't x y v ∧ IsMidpoint K hsr hrr' x v z := by
  have h1 := hK.add_le hsr hrr' x v z
  have h2 := hK.add_le (hsr.trans hrr') hr't x y v
  unfold IsMidpoint at *
  constructor <;> linarith

/-- Midpoints compose to the left: a midpoint `v` at time `r` between the initial point and a
midpoint `(z, r')` is a midpoint of the whole pair, and `z` is one between `(v, r)` and
`(y, t)`. -/
theorem IsMidpoint.trans_left (hK : IsComposedParabolic K) {hsr : s < r} {hrr' : r < r'}
    {hr't : r' < t} (hz : IsMidpoint K (hsr.trans hrr') hr't x y z)
    (hv : IsMidpoint K hsr hrr' x z v) :
    IsMidpoint K hsr (hrr'.trans hr't) x y v ∧ IsMidpoint K hrr' hr't v y z := by
  have h1 := hK.add_le hrr' hr't v y z
  have h2 := hK.add_le hsr (hrr'.trans hr't) x y v
  unfold IsMidpoint at *
  constructor <;> linarith

/-- Points whose two-step sum is within `1` of the maximum are bounded, uniformly over all
intermediate times. -/
theorem exists_abs_le_of_le_add_one (hK : IsComposedParabolic K) (hst : s < t) (x y : ℝ) :
    ∃ M : ℝ, |x| ≤ M ∧ |y| ≤ M ∧ ∀ (r : ℝ) (hsr : s < r) (hrt : r < t) (z : ℝ),
      fieldAt K s t hst x y ≤ fieldAt K s r hsr x z + fieldAt K r t hrt z y + 1 → |z| ≤ M := by
  obtain ⟨C, hC, hshape⟩ := hK.shape (max |s| |t|)
  set V := fieldAt K s t hst x y
  set a := (t - s) * (C * (2 + |x| + |y|) + 1 + |V|) with ha
  set b := (t - s) * (2 * C) + 2 * |x| with hb
  have hL : 0 < t - s := sub_pos.2 hst
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  refine ⟨a + b + 1 + |x| + |y|, by linarith [abs_nonneg y], by linarith [abs_nonneg x],
    fun r hsr hrt z hz => ?_⟩
  have hr : |r| ≤ max |s| |t| := abs_le_max_abs_abs hsr.le hrt.le
  have h1 := (abs_le.1 (hshape s r hsr (le_max_left _ _) hr x z)).2
  have h2 := (abs_le.1 (hshape r t hrt hr (le_max_right _ _) z y)).2
  have h3 : 0 ≤ (z - y) ^ 2 / (t - r) := div_nonneg (sq_nonneg _) (sub_pos.2 hrt).le
  have h4 : (x - z) ^ 2 / (t - s) ≤ (x - z) ^ 2 / (r - s) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.2 hsr) (by linarith)
  have h5 : (x - z) ^ 2 / (t - s) ≤ C * (2 + |x| + |y|) + 1 + |V| + 2 * C * |z| := by
    have := neg_abs_le V
    nlinarith
  rw [div_le_iff₀ hL] at h5
  have h6 : |z| * |z| ≤ a + b * |z| := by
    have h7 : x * z ≤ |x| * |z| := by rw [← abs_mul]; exact le_abs_self _
    have h8 : |z| * |z| = z * z := abs_mul_abs_self z
    nlinarith [sq_nonneg x]
  by_contra hlt
  rw [not_le] at hlt
  have h9 : a + b + 1 < |z| := by linarith [abs_nonneg x, abs_nonneg y]
  nlinarith

/-- Near-midpoints close in time to an endpoint are close in space to it: on bounded sets of
points and of times, and for pairs at time distance at least `η`, a two-step sum within `1` of
the maximum forces `(z - v)² ≤ B (r' - r)` for the first step, and the same for the second. -/
theorem exists_sq_sub_le (hK : IsComposedParabolic K) (T M : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 4 * M ^ 2 / η ≤ B ∧ ∀ (s r t : ℝ) (hsr : s < r) (hrt : r < t), |s| ≤ T → |t| ≤ T →
      η ≤ t - s → ∀ x y z : ℝ, |x| ≤ M → |y| ≤ M → |z| ≤ M →
      fieldAt K s t (hsr.trans hrt) x y ≤ fieldAt K s r hsr x z + fieldAt K r t hrt z y + 1 →
      (x - z) ^ 2 ≤ B * (r - s) ∧ (z - y) ^ 2 ≤ B * (t - r) := by
  obtain ⟨C, hC, hshape⟩ := hK.shape T
  refine ⟨max 0 (3 * (C * (1 + 2 * M)) + 1) + 4 * M ^ 2 / η,
    le_add_of_nonneg_left (le_max_left _ _), ?_⟩
  intro s r t hsr hrt hs ht hst x y z hx hy hz hle
  have hr : |r| ≤ T := (abs_le_max_abs_abs hsr.le hrt.le).trans (max_le hs ht)
  have e1 : C * (1 + |x| + |z|) ≤ C * (1 + 2 * M) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  have e2 : C * (1 + |z| + |y|) ≤ C * (1 + 2 * M) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  have e3 : C * (1 + |x| + |y|) ≤ C * (1 + 2 * M) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  have h1 := (abs_le.1 (hshape s r hsr hs hr x z)).2
  have h2 := (abs_le.1 (hshape r t hrt hr ht z y)).2
  have h3 := (abs_le.1 (hshape s t (hsr.trans hrt) hs ht x y)).1
  have h4 : 0 ≤ (z - y) ^ 2 / (t - r) := div_nonneg (sq_nonneg _) (sub_pos.2 hrt).le
  have h5 : 0 ≤ (x - z) ^ 2 / (r - s) := div_nonneg (sq_nonneg _) (sub_pos.2 hsr).le
  have h6 : (x - y) ^ 2 / (t - s) ≤ 4 * M ^ 2 / η := by
    have hM : 0 ≤ M := (abs_nonneg x).trans hx
    have h7 : |x - y| ≤ 2 * M := (abs_sub x y).trans (by linarith)
    have h8 : (x - y) ^ 2 ≤ 4 * M ^ 2 := by
      rw [← sq_abs (x - y)]
      nlinarith [abs_nonneg (x - y)]
    exact div_le_div₀ (by positivity) h8 hη hst
  have h9 := le_max_right 0 (3 * (C * (1 + 2 * M)) + 1)
  constructor
  · rw [← div_le_iff₀ (sub_pos.2 hsr)]
    linarith
  · rw [← div_le_iff₀ (sub_pos.2 hrt)]
    linarith

end KPZIdentification.Geodesics

end
