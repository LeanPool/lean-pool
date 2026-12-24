/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Translate
public import LeanPool.LiebPermanentalDominance.LiebAll.Gaussian.Mixture
import Mathlib.Tactic.FieldSimp

/-! # Linearizing the phase bound one factor at a time -/

public section
namespace Lieb.Shift
open Real Finset Matrix
open scoped ComplexConjugate

/-- An affine lower factor and a controlled radial defect for a specified shift. -/
structure Witness (u : ℝ) where
  /-- The interpolation parameter of the witness inequality. -/
  t : ℝ
  /-- The positive constant of the affine radial factor. -/
  a : ℝ
  /-- The nonnegative slope of the affine radial factor. -/
  b : ℝ
  /-- The radial defect admitted by the squared-factor inequality. -/
  d : ℝ → ℝ
  ht : 0 ≤ t
  hu : t ≤ 1
  ha : 0 < a
  hb : 0 ≤ b
  bounded : ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r → ‖d r‖ ≤ C
  radial : Gaussian.Radial d
  check (r : ℝ) (hr : 0 ≤ r) : ∃ F : ℝ, 0 < F ∧
    F + t^2*r*u/F ≤ 1-t+t*(r+u) ∧ d r ≤ (a+b*r) - (a+b*r)^2/F

variable {u : ℝ}

/-- The affine radial factor evaluated at squared radius r. -/
@[expose] noncomputable def Witness.G (p : Witness u) (r : ℝ) := p.a + p.b*r
/-- The share of the slope in the affine factor at unit squared radius. -/
@[expose] noncomputable def Witness.prob (p : Witness u) := p.b / p.G 1

theorem Witness.pos (p : Witness u) {r : ℝ} (hr : 0 ≤ r) : 0 < p.G r :=
  add_pos_of_pos_of_nonneg p.ha (mul_nonneg p.hb hr)

theorem Witness.prob_mem (p : Witness u) : 0 ≤ p.prob ∧ p.prob ≤ 1 := by
  exact ⟨div_nonneg p.hb (p.pos zero_le_one).le, div_le_one_of_le₀
    (by simp [G, p.ha.le]) (p.pos zero_le_one).le⟩

theorem Witness.normalize (p : Witness u) (r : ℝ) :
    p.G 1 * (1-p.prob+p.prob*r) = p.G r := by
  rw [prob, mul_add, mul_sub, mul_one, mul_div_cancel₀ _ (p.pos zero_le_one).ne',
    ← mul_assoc, mul_div_cancel₀ _ (p.pos zero_le_one).ne']
  simp [G]

theorem factor_lower {F t : ℝ} (hf : 0 < F) (x y : ℂ)
    (hh : F + t ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 / F ≤ 1 - t + t * (‖x‖ ^ 2 + ‖y‖ ^ 2)) :
    ∃ ρ : ℂ, ∀ z : ℂ, ‖z‖ = 1 → F * ‖1+ρ*z‖^2 ≤ 1-t+t*‖x+z*y‖^2 := by
  refine ⟨((t/F:ℝ):ℂ) * (conj x*y), fun z hz => ?_⟩
  rw [expand_norm, expand_norm x, map_one, one_mul, norm_one, norm_mul, norm_mul, norm_mul,
    Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, hz, mul_one, norm_mul, hz, one_mul,
    mul_pow, sq_abs, mul_pow, mul_assoc ((t/F:ℝ):ℂ), mul_right_comm (conj x) y,
    mul_assoc (conj x), Complex.re_ofReal_mul]
  have he : F * (1^2 + (t/F)^2*(‖x‖^2*‖y‖^2) + 2*(t/F*(conj x*(z*y)).re)) =
      F + t^2*‖x‖^2*‖y‖^2/F + 2*t*(conj x*(z*y)).re := by field_simp
  rw [he]
  linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem linearize (G F d : ι → ℝ) (hg : ∀ i, 0 < G i) (hf : ∀ i, 0 < F i)
    (hd : ∀ i, d i ≤ G i - (G i) ^ 2 / F i) :
    (∏ i, G i) + ∑ i, (∏ j ∈ univ.erase i, G j) * d i ≤ ∏ i, F i := by
  have hl (i) : d i / G i ≤ log (F i/G i) := by
    have h := log_le_sub_one_of_pos (div_pos (hg i) (hf i))
    rw [log_div (hg i).ne' (hf i).ne'] at h
    rw [log_div (hf i).ne' (hg i).ne']
    refine le_trans ?_ (show 1-G i/F i ≤ log (F i)-log (G i) by linarith)
    exact (div_le_div_of_nonneg_right (hd i) (hg i).le).trans_eq
      (by have := hg i; have := hf i; field_simp)
  have hsum := (add_one_le_exp (∑ i, d i / G i)).trans
    (exp_le_exp.mpr (sum_le_sum (s := univ) fun i _ => hl i))
  rw [exp_sum] at hsum
  simp_rw [fun i => exp_log (div_pos (hf i) (hg i))] at hsum
  have hprod := prod_pos (s := univ) fun i _ => hg i
  have h := mul_le_mul_of_nonneg_left hsum hprod.le
  rw [prod_div_distrib, mul_div_cancel₀ _ hprod.ne', mul_add, mul_one, add_comm, mul_sum] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase univ G (mem_univ i)]
  have := hg i
  field_simp

end Lieb.Shift
