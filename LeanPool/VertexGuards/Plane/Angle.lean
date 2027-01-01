/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Peel
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-! # Angles

Mathlib has no inner product on `ℝ × ℝ`. So the plane is read as `ℂ`, and angles are defined by
`Complex.arg`. `angl v q r` is the angle at `v` from the direction of `q` counterclockwise to the
direction of `r`, in radians. -/

@[expose] public section

open Filter Topology Real

namespace VertexGuards

/-- the vector from `v` to `x`, as a complex number -/
noncomputable def vec (v x : Pt) : ℂ := ⟨x.1 - v.1, x.2 - v.2⟩

theorem vec_ne {v x : Pt} (h : v ≠ x) : vec v x ≠ 0 := by
  intro e
  have h1 : x.1 - v.1 = 0 := congrArg Complex.re e
  have h2 : x.2 - v.2 = 0 := congrArg Complex.im e
  exact h (Prod.ext (by linarith) (by linarith))

theorem vec_swap (v x : Pt) : vec x v = - vec v x := by
  apply Complex.ext <;> simp [vec]

/-- the angle at `v` from `q` counterclockwise to `r` -/
noncomputable def angl (v q r : Pt) : ℝ := Complex.arg (vec v r / vec v q)

theorem im_div (v q r : Pt) : (vec v r / vec v q).im = ccw v q r / Complex.normSq (vec v q) := by
  rw [Complex.div_im]
  simp only [vec, ccw]
  ring

theorem im_pos_iff {v q : Pt} (h : v ≠ q) (r : Pt) : 0 < (vec v r / vec v q).im ↔ 0 < ccw v q r :=
  by
  rw [im_div]
  have := Complex.normSq_pos.2 (vec_ne h)
  exact div_pos_iff_of_pos_right this

theorem angl_mem {v q r : Pt} (h : 0 < ccw v q r) : 0 < angl v q r ∧ angl v q r < π := by
  have h1 := (im_pos_iff (ne_of_ccw h.ne').1 r).2 h
  constructor
  · refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h1.le) fun e => ?_
    have := (Complex.arg_eq_zero_iff.1 e.symm).2
    exact h1.ne' this
  · exact Complex.arg_lt_pi_iff.2 (.inr h1.ne')

/-- modulo 360 degrees the angle is a difference of directions -/
theorem angl_coe {v q r : Pt} (hq : v ≠ q) (hr : v ≠ r) : (angl v q r : Real.Angle) =
    (vec v r).arg - (vec v q).arg := Complex.arg_div_coe_angle (vec_ne hr) (vec_ne hq)

theorem eq_of_coe {x y : ℝ} (h : (x : Real.Angle) = y) (h1 : x - y < 2 * π) (h2 : -(2 * π) < x -
  y) :
    x = y := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have hp := Real.pi_pos
  have h3 : (k : ℝ) < 1 := by by_contra h4; nlinarith [not_lt.1 h4]
  have h4 : (-1 : ℝ) < k := by by_contra h4; nlinarith [not_lt.1 h4]
  have h5 : k = 0 := by
    have : k < 1 := by exact_mod_cast h3
    have : -1 < k := by exact_mod_cast h4
    omega
  rw [h5] at hk; simp at hk; linarith

/-- the three angles of a triangle add up to 180 degrees -/
theorem angl_sum {a b c : Pt} (h : 0 < ccw a b c) : angl a b c + angl b c a + angl c a b = π := by
  have h2 : 0 < ccw b c a := by rw [ccw_rot]; exact h
  have h3 : 0 < ccw c a b := by rw [ccw_rot']; exact h
  obtain ⟨n1, n2, n3⟩ := ne_of_ccw h.ne'
  have hp := Real.pi_pos
  have m1 := angl_mem h
  have m2 := angl_mem h2
  have m3 := angl_mem h3
  refine eq_of_coe ?_ (by linarith [m1.2, m2.2, m3.2]) (by linarith [m1.1, m2.1, m3.1])
  rw [Real.Angle.coe_add, Real.Angle.coe_add, angl_coe n1 n3.symm, angl_coe n2 n1.symm,
    angl_coe n3 n2.symm]
  have k : ∀ x y : Pt, x ≠ y → ((vec y x).arg : Real.Angle) = (vec x y).arg + π := fun x y hxy => by
    rw [vec_swap x y, Complex.arg_neg_coe_angle (vec_ne hxy)]
  rw [k a b n1, k b c n2, k c a n3]
  have h4 := Real.Angle.coe_pi_add_coe_pi
  have h5 : ((π : ℝ) : Real.Angle) + π + π = π := by rw [h4, zero_add]
  refine Eq.trans ?_ h5
  abel

theorem quot_mul {v q r s : Pt} (hr : v ≠ r) :
    (vec v r / vec v q) * (vec v s / vec v r) = vec v s / vec v q := by
  have := vec_ne hr
  field_simp

/-- two neighboring angles together are less than 180 degrees exactly if the outer side of the
second lies on the left of that of the first -/
theorem angl_lt {v q r s : Pt} (h1 : 0 < ccw v q r) (h2 : 0 < ccw v r s) :
    angl v q r + angl v r s < π ↔ 0 < ccw v q s := by
  have hq := (ne_of_ccw h1.ne').1
  have hr := (ne_of_ccw h2.ne').1
  have m1 := angl_mem h1
  have m2 := angl_mem h2
  rw [← im_pos_iff hq, ← quot_mul hr]
  have e : ((vec v r / vec v q) * (vec v s / vec v r)).im =
      ‖vec v r / vec v q‖ * ‖vec v s / vec v r‖ * Real.sin (angl v q r + angl v r s) := by
    rw [Real.sin_add, Complex.mul_im, ← Complex.norm_mul_cos_arg (vec v r / vec v q),
      ← Complex.norm_mul_cos_arg (vec v s / vec v r), ← Complex.norm_mul_sin_arg (vec v r / vec v
        q),
      ← Complex.norm_mul_sin_arg (vec v s / vec v r)]
    simp only [angl]; ring
  have hn : 0 < ‖vec v r / vec v q‖ * ‖vec v s / vec v r‖ := by
    have hs := (ne_of_ccw h2.ne').2.2.symm
    exact mul_pos (norm_pos_iff.2 (div_ne_zero (vec_ne hr) (vec_ne hq)))
      (norm_pos_iff.2 (div_ne_zero (vec_ne hs) (vec_ne hr)))
  rw [e, mul_pos_iff_of_pos_left hn]
  constructor
  · intro h; exact Real.sin_pos_of_pos_of_lt_pi (by linarith [m1.1, m2.1]) h
  · intro h
    by_contra h3
    push Not at h3
    have h4 : 0 ≤ Real.sin (angl v q r + angl v r s - π) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [m1.2, m2.2])
    rw [Real.sin_sub_pi] at h4
    linarith

theorem angl_add {v q r s : Pt} (h1 : 0 < ccw v q r) (h2 : 0 < ccw v r s) (h3 : 0 < ccw v q s) :
    angl v q s = angl v q r + angl v r s := by
  have hq := (ne_of_ccw h1.ne').1
  have hr := (ne_of_ccw h2.ne').1
  have hs := (ne_of_ccw h2.ne').2.2.symm
  have m1 := angl_mem h1
  have m2 := angl_mem h2
  have m3 := angl_mem h3
  have m4 := (angl_lt h1 h2).2 h3
  refine eq_of_coe ?_ (by linarith [m1.1, m2.1, m3.2]) (by linarith [m3.1])
  rw [Real.Angle.coe_add, angl_coe hq hs, angl_coe hq hr, angl_coe hr hs]
  abel

/-- the direction of `q` seen from `v`, as an angle in `(-π, π]` measured from the direction
opposite to `e` -/
noncomputable def dir (v e q : Pt) : ℝ := Complex.arg (vec v q / - vec v e)

/-- **If `e` does not lie in the closed sector, its angle is a difference of two such directions.**
-/
theorem angl_cut {v q r e : Pt} (h : 0 < ccw v q r) (he : v ≠ e)
    (hout : ¬ (0 ≤ ccw v q e ∧ 0 ≤ ccw v e r)) : angl v q r = dir v e r - dir v e q := by
  have hq := (ne_of_ccw h.ne').1
  have hr := (ne_of_ccw h.ne').2.2.symm
  have m := angl_mem h
  have hp := Real.pi_pos
  have he' : - vec v e ≠ 0 := neg_ne_zero.2 (vec_ne he)
  have im : ∀ x, (vec v x / - vec v e).im = - (ccw v e x / Complex.normSq (vec v e)) := by
    intro x; rw [div_neg, Complex.neg_im, im_div]
  have hN := Complex.normSq_pos.2 (vec_ne he)
  have b1 := Complex.arg_le_pi (vec v r / - vec v e)
  have b2 := Complex.neg_pi_lt_arg (vec v r / - vec v e)
  have b3 := Complex.arg_le_pi (vec v q / - vec v e)
  have b4 := Complex.neg_pi_lt_arg (vec v q / - vec v e)
  have hco : ((angl v q r : ℝ) : Real.Angle) = ((dir v e r - dir v e q : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_sub, dir, dir, angl_coe hq hr, Complex.arg_div_coe_angle (vec_ne hr) he',
      Complex.arg_div_coe_angle (vec_ne hq) he']
    abel
  by_cases hd : angl v q r - (dir v e r - dir v e q) < 2 * π
  · exact eq_of_coe hco hd (by simp only [dir]; linarith [m.1])
  · exfalso
    push Not at hd
    simp only [dir] at hd
    apply hout
    constructor
    · -- the direction of `q` has a positive value
      have h1 : 0 ≤ Complex.arg (vec v q / - vec v e) := by linarith [m.2]
      have h2 := Complex.arg_nonneg_iff.1 h1
      rw [im] at h2
      have h3 : ccw v e q ≤ 0 := by
        by_contra h4
        have := div_pos (not_le.1 h4) hN
        linarith
      have h4 : ccw v q e = - ccw v e q := by simp only [ccw]; ring
      rw [h4]; linarith
    · have h1 : Complex.arg (vec v r / - vec v e) < 0 := by linarith [m.2]
      have h2 := Complex.arg_neg_iff.1 h1
      rw [im] at h2
      by_contra h4
      have := div_neg_of_neg_of_pos (not_le.1 h4) hN
      linarith

/-- near the corner `v`, the closed sector lies in the closed triangle -/
theorem cone_near {v q r : Pt} (h : 0 < ccw v q r) :
    ∀ᶠ y in 𝓝 v, 0 ≤ ccw v q y → 0 ≤ ccw v y r → y ∈ CTri v q r := by
  have h1 : 0 < ccw q r v := by rw [ccw_rot]; exact h
  filter_upwards [(isOpen_lt continuous_const (continuous_ccw q r)).eventually_mem h1] with y hy
    h2 h3
  have hy : 0 < ccw q r y := hy
  exact ⟨h2, hy.le, by rw [ccw_rot']; exact h3⟩

end VertexGuards
