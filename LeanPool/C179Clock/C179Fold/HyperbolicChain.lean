/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.ClockTrace
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! DRE8 §2 with actual Poincaré distances, for the axis-normalized translation
z ↦ r z. There is no on-axis assumption on either port. -/

@[expose] public section

namespace A62U5.Verify
open scoped UpperHalfPlane
noncomputable section

/-- Dilation of an upper-half-plane point by a positive real factor. -/
def scalePt (s : ℝ) (hs : 0 < s) (v : ℍ) : ℍ :=
  ⟨⟨s*v.re, s*v.im⟩, mul_pos hs v.im_pos⟩

/-- The coefficient of the dilation factor in the hyperbolic distance cosh. -/
def plusCoeff (u v : ℍ) := (v.re^2 + v.im^2)/(2*u.im*v.im)
/-- The coefficient of the inverse dilation factor in the hyperbolic distance cosh. -/
def minusCoeff (u v : ℍ) := (u.re^2 + u.im^2)/(2*u.im*v.im)
/-- The dilation-independent term in the hyperbolic distance cosh. -/
def transverse (u v : ℍ) := -(u.re*v.re)/(u.im*v.im)

theorem plusCoeff_pos (u v : ℍ) : 0 < plusCoeff u v := by
  have := u.im_pos; have := v.im_pos
  unfold plusCoeff; positivity

theorem minusCoeff_pos (u v : ℍ) : 0 < minusCoeff u v := by
  have := u.im_pos; have := v.im_pos
  unfold minusCoeff; positivity

theorem scale_cosh_distance (u v : ℍ) {s : ℝ} (hs : 0 < s) :
    Real.cosh (dist u (scalePt s hs v)) =
       plusCoeff u v*s + minusCoeff u v*s⁻¹ + transverse u v := by
  rw [UpperHalfPlane.cosh_dist']
  change ((u.re-s*v.re)^2 + u.im^2 + (s*v.im)^2)/(2*u.im*(s*v.im)) = _
  unfold plusCoeff minusCoeff transverse
  field_simp [u.im_ne_zero,v.im_ne_zero,hs.ne']; ring

/-- Distance from the first port to the second port after `k` dilations. -/
def wind (r : ℝ) (hr : 0 < r) (u v : ℍ) (k : ℕ) : ℝ :=
  dist u (scalePt (r^k) (pow_pos hr _) v)

theorem wind_boost {r : ℝ} (hr : 0 < r) (u v : ℍ) (k : ℕ) :
    Real.cosh (wind r hr u v k) =
      boost (plusCoeff u v) (minusCoeff u v) (transverse u v) r r⁻¹ k := by
  simpa [wind,boost,inv_pow] using scale_cosh_distance u v (pow_pos hr k)

theorem wind_fourpoint {r : ℝ} (hr : 0 < r) (u v : ℍ) (k : ℕ) :
    Real.cosh (wind r hr u v (k+3)) - Real.cosh (wind r hr u v k) =
      (1+r+r⁻¹)*(Real.cosh (wind r hr u v (k+2)) - Real.cosh (wind r hr u v (k+1))) := by
  simp_rw [wind_boost]
  apply boost_fourpoint
  exact mul_inv_cancel₀ hr.ne'

theorem boost_strict_of_first {a b r s : ℝ} (eta : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hs : 0 < s) (hr1 : r ≠ 1)
    (h0 : boost a b eta r s 0 < boost a b eta r s 1) :
    StrictMono (boost a b eta r s) := by
  apply strictMono_nat_of_lt_succ
  intro k; induction k with
  | zero => exact h0
  | succ k ih =>
    have hpos : 0 < a*r^k*(r-1)^2 :=
      mul_pos (mul_pos ha (pow_pos hr k)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hr1))
    have hnn : 0 ≤ b*s^k*(s-1)^2 := by positivity
    simp only [boost,pow_succ] at ih ⊢
    nlinarith [hpos,hnn]

theorem reciprocal_gt_two {r : ℝ} (hr : 1 < r) : 2 < r+r⁻¹ := by
  have h : 0 < r := by linarith
  have he : r*(r+r⁻¹-2) = (r-1)^2 := by
    field_simp [h.ne']; ring
  have hp : 0 < (r-1)^2 := sq_pos_of_pos (sub_pos.mpr hr)
  have := pos_of_mul_pos_right (he ▸ hp) h.le
  linarith

/-- The orientation is selected after fixing the actual ports. All subsequent
distances for that orientation are strictly increasing. -/
theorem wind_monotone_direction {r : ℝ} (hr : 1 < r) (u v : ℍ) :
    let h : 0<r := by linarith
    StrictMono (wind r h u v) ∨ StrictMono (wind r⁻¹ (inv_pos.mpr h) u v) := by
  dsimp only
  have h : 0<r := by linarith
  have hs := inv_pos.mpr h
  let a := plusCoeff u v; let b := minusCoeff u v; let t := transverse u v
  have ha := plusCoeff_pos u v; have hb := minusCoeff_pos u v
  have hab : 0 < (a+b)*(r+r⁻¹-2) :=
    mul_pos (add_pos ha hb) (sub_pos.mpr (reciprocal_gt_two hr))
  have firsts : boost a b t r r⁻¹ 0 < boost a b t r r⁻¹ 1 ∨
      boost a b t r⁻¹ r 0 < boost a b t r⁻¹ r 1 := by
    simp only [boost, pow_zero, pow_one, mul_one, add_lt_add_iff_right]
    by_contra! h'; nlinarith
  have liftM {s : ℝ} (hs : 0<s) (hm : StrictMono (boost a b t s s⁻¹)) :
      StrictMono (wind s hs u v) := by
    intro i j hij
    have h' := hm hij
    change boost (plusCoeff u v) (minusCoeff u v) (transverse u v) s s⁻¹ i <
      boost (plusCoeff u v) (minusCoeff u v) (transverse u v) s s⁻¹ j at h'
    rw [←wind_boost hs,←wind_boost hs] at h'
    simpa only [Real.cosh_lt_cosh,abs_of_nonneg (dist_nonneg : 0 ≤ dist _ _),wind] using h'
  rcases firsts with hf | hr'
  · exact Or.inl (liftM h (boost_strict_of_first t ha hb h hs hr.ne' hf))
  · apply Or.inr; apply liftM hs; rw [inv_inv]
    apply boost_strict_of_first t ha hb hs h _ hr'
    exact fun he => hr.ne' (inv_eq_one.mp he)

end


end A62U5.Verify
