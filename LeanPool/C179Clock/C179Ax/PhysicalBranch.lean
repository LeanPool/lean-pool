/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Physical Branch

Support for the physical clock synchronization theorem. -/

public section
namespace C179Ax.PhysicalBranch
open Set Polynomial
variable {P Q : ℝ[X]}

private theorem strict_ray (p : ℝ[X]) (hd : ∀ x, 0 ≤ x → 0 < p.derivative.eval x) :
    StrictMonoOn (fun x=>p.eval x) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) (fun x _ => (p.hasDerivAt
    x).continuousAt.continuousWithinAt)
  intro x hx
  rw [(p.hasDerivAt x).deriv]
  exact hd x (interior_subset hx)

/-- The rational line passes through the selected *physical* pair, hence its
slope is positive. Every other physical match lies on the same branch, including
the possibility that the candidate affine expression was initially negative.
No derivative sign outside the physical nonnegative ray is assumed. -/
theorem all_matches {r : ℚ} {x₀ y₀ : ℝ} (hx₀ : 0 ≤ x₀) (hy₀ : 0 ≤ y₀)
    (hdP : ∀ t, 0 ≤ t → 0 < P.derivative.eval t) (hdQ : ∀ t, 0 ≤ t → 0 < Q.derivative.eval t)
    (line : P = Q.comp (C (r : ℝ) * X + C (y₀ - (r : ℝ) * x₀))) :
    0<r ∧ ∀ a b:ℝ,0≤a → 0≤b → P.eval a=Q.eval b → b=(r:ℝ)*a+(y₀-(r:ℝ)*x₀) := by
  let s : ℝ := r
  let h := y₀-s*x₀
  have contact : s*x₀+h=y₀ := by dsimp [h];ring
  have ev (t:ℝ) : P.eval t=Q.eval (s*t+h) := by rw [line];simp [s,h]
  have ds : P.derivative.eval x₀=s*Q.derivative.eval y₀ := by
    rw [line,derivative_comp,eval_mul,eval_comp]
    have dlin : (C s*X+C h).derivative.eval x₀=s := by simp
    have value : (C s*X+C h).eval x₀=y₀ := by simpa only [eval_add,eval_mul,eval_C,eval_X] using
      contact
    rw [show (C (r:ℝ)*X+C (y₀-(r:ℝ)*x₀))=C s*X+C h from rfl,dlin,value]
  have pos : 0<s := (mul_pos_iff_of_pos_right (hdQ y₀ hy₀)).mp (ds ▸ hdP x₀ hx₀)
  refine ⟨Rat.cast_pos.mp (show (0:ℝ)<(r:ℝ) from pos),?_⟩
  intro a b ha hb matchEq
  have addpos : 0≤s*a+h := by
    by_contra! negative
    have lt : a < -h/s := (lt_div_iff₀ pos).mpr (by nlinarith)
    have zero : s*(-h/s)+h=0 := by field_simp [pos.ne']; ring
    have rise := strict_ray P hdP ha (ha.trans lt.le) lt
    change P.eval a < P.eval (-h/s) at rise
    rw [ev (-h/s),zero,matchEq] at rise
    exact (not_lt_of_ge ((strict_ray Q hdQ).monotoneOn (by simp) hb hb)) rise
  exact (strict_ray Q hdQ).injOn hb addpos (matchEq.symm.trans (ev a))

end C179Ax.PhysicalBranch
