/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Log

/-! # Time and normal derivatives including the one-sided limits at the spine -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
variable {x y : Page d}

/-- The time derivative of the logarithm of the page kernel at positive time. -/
def timeScore (d N : ℕ) (same : Bool) (t r s D : ℝ) :=
  -dim d / (2*t) + (D + gap same r s ^ 2) / (4*t^2) - adjust N same (r*s/t) * (r*s/t^2)

/-- The derivative of the logarithmic page kernel in its second normal coordinate. -/
def normalScore (N : ℕ) (same : Bool) (t r s : ℝ) :=
  -gap same r s / (2*t) + adjust N same (r*s/t) * (r/t)

theorem time_deriv (same : Bool) (p : 2 ≤ N) (h : 0 < t) (a : 0 ≤ x.2) (b : 0 ≤ y.2) :
    HasDerivAt (fun u => log (page N same u x y))
      (timeScore d N same t x.2 y.2 (‖y.1-x.1‖^2)) t := by
  have j := log_chain d same p h (div_nonneg (mul_nonneg a b) h.le)
    (hasDerivAt_id' t) (hasDerivAt_const t (‖y.1-x.1‖^2 + gap same x.2 y.2 ^ 2))
    ((hasDerivAt_const t (x.2*y.2)).div (hasDerivAt_id' t) h.ne')
  apply j.congr_deriv
  unfold timeScore
  ring

theorem gap_deriv (same : Bool) (r s : ℝ) : HasDerivAt (gap same r) 1 s := by
  cases same
  · exact (hasDerivAt_id' s).add_const r
  exact (hasDerivAt_id' s).sub_const r

theorem normal_deriv (same : Bool) (p : 2 ≤ N) (h : 0 < t) (a : 0 ≤ x.2) (b : 0 ≤ y.2) :
    HasDerivAt (fun s => log (page N same t x (y.1,s)))
      (normalScore N same t x.2 y.2) y.2 := by
  have j := log_chain d same p (u := y.2) (V := fun s => x.2*s/t) (τ := fun _ => t) h (div_nonneg
    (mul_nonneg a b) h.le)
    (hasDerivAt_const y.2 t) (((gap_deriv same x.2 y.2).pow 2).const_add (‖y.1-x.1‖^2))
    (((hasDerivAt_id' y.2).const_mul x.2).div_const t)
  apply j.congr_deriv
  unfold normalScore
  field_simp
  ring

end
end LiYau.Book
