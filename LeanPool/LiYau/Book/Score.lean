/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Tangential

/-! # Exact Li–Yau expression from derivatives on the open pages -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
variable {x y : Page d}

/-- Sum of the squared tangential and normal derivatives on a page. -/
def energy (f : Page d → ℝ) (y : Page d) : ℝ :=
  ‖fderiv ℝ (fun w : Base d => f (w,y.2)) y.1‖^2 + deriv (fun s => f (y.1,s)) y.2 ^ 2

/-- The explicit residual comparing the logarithmic time and gradient terms. -/
def score (d N : ℕ) (same : Bool) (δ t r s D : ℝ) :=
  dim d * δ/2 - (δ-1) * (D + gap same r s ^ 2) / (4*t) +
    adjust N same (r*s/t) * (1+adjust N same (r*s/t)) * r^2/t +
    (δ-1) * adjust N same (r*s/t) * (r*s/t)

theorem score_eq (d N : ℕ) (same : Bool) (δ r s D : ℝ) (h : 0 < t) :
    t*(D/(4*t^2) + normalScore N same t r s ^ 2 - δ*timeScore d N same t r s D) =
      score d N same δ t r s D := by
  cases same <;> simp [timeScore,normalScore,score,adjust,gap] <;> field_simp <;> ring

theorem time_quotient (same : Bool) (p : 2 ≤ N) (h : 0 < t) (a : 0 ≤ x.2) (b : 0 ≤ y.2) :
    deriv (fun u => page N same u x y) t / page N same t x y =
      timeScore d N same t x.2 y.2 (‖y.1-x.1‖^2) := by
  have l := (time_deriv same p h a b).exp
  have e : (fun u => page N same u x y) =ᶠ[𝓝 t] fun u => exp (log (page N same u x y)) := by
    filter_upwards [lt_mem_nhds h] with u hu
    exact (exp_log (page_pos p hu same a b)).symm
  rw [(l.congr_of_eventuallyEq e).deriv,exp_log (page_pos p h same a b),
    mul_div_cancel_left₀ _ (page_pos p h same a b).ne']

theorem criterion (same : Bool) (p : 2 ≤ N) (h : 0 < t) (a : 0 ≤ x.2) (b : 0 ≤ y.2) :
    energy (fun z => log (page N same t x z)) y ≤
        δ * (deriv (fun u => page N same u x y) t / page N same t x y) + A/t ↔
      score d N same δ t x.2 y.2 (‖y.1-x.1‖^2) ≤ A := by
  rw [energy,tangential_sq same p h a b,(normal_deriv same p h a b).deriv,
    time_quotient same p h a b,← score_eq _ _ _ _ _ _ _ h,add_comm (δ * _),← sub_le_iff_le_add,
    le_div_iff₀ h,mul_comm _ t]

end
end LiYau.Book
