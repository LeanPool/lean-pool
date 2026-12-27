/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Port of the MIT-licensed upstream proof by G. D. Partin. -/
module

public import LeanPool.C19YoungInterference.Geometry

/-! # Propagation of the detected channel through the C19 spring -/
@[expose] public section

namespace YoungInterference

noncomputable section
open scoped BigOperators Topology
open Filter Native Stage1Native

variable {N : ℕ} [NeZero N]

/-- Measured stencil symbol for the chosen directional receiver. -/
def detectorSymbol (w : Character (Torus N)) : ℂ :=
  2 * ∑ v : C19Neighbor,
    (c19Weight v : ℂ) * (1 - w (Multiplicative.ofAdd (-shift 0 v)))

private theorem component_laplacian (w : Character (Torus N)) (u : Layer N) (j : Fin 3) :
    detect w (fun x => (2 * laplace u x j : ℂ)) =
      detectorSymbol w * detect w (fun x => (u x j : ℂ)) := by
  have hs (x : Torus N) (v : C19Neighbor) : shift x v = x - (-shift 0 v) := by
    ext i
    simp [shift, Pi.sub_apply, Pi.neg_apply]
  have hd (v : C19Neighbor) :
      detect w (fun x => (u x j : ℂ) - (u (shift x v) j : ℂ)) =
        (1 - w (Multiplicative.ofAdd (-shift 0 v))) *
          detect w (fun x => (u x j : ℂ)) := by
    rw [detect_sub, show (fun x => (u (shift x v) j : ℂ)) =
      translate (-shift 0 v) (fun x => (u x j : ℂ)) by
        funext x
        rw [translate, ← hs], detect_translate]
    ring
  rw [detect_mul, detectorSymbol, mul_assoc, Finset.sum_mul]
  congr 1
  simp only [laplace, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub]
  conv_lhs =>
    unfold detect
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [mul_assoc, ← hd]
  exact detect_mul w _ _

/-- Each channel follows one recurrence through every tangent layer. This
checks propagation under the action's actual stencil after the two layers of
source preparation have ended. -/
theorem receiver_recurrence (w : Character (Torus N)) (h : ℝ) (p q : Layer N) (n : ℕ) :
    single w h p q (n + 2) =
      (2 - (h : ℂ) ^ 2 * detectorSymbol w) * single w h p q (n + 1) - single w h p q n := by
  unfold single
  rw [tangent]
  simp only [linearStep, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  rw [detect_sub, detect_sub, detect_mul, detect_mul, component_laplacian]
  ring

/-- An isolated transverse lattice preparation gives a nonzero single-source
coefficient for every directional character at the launch layer. -/
def pointLaunch : Layer N :=
  fun x j => if x = 0 ∧ j = 1 then 1 else 0

theorem single_point_at_launch (w : Character (Torus N)) (h : ℝ) :
    single w h 0 pointLaunch 1 = 1 := by
  simp [single, tangent, detect, pointLaunch, apply_ite Complex.ofReal, mul_ite]

/-- The same launch yields a nonzero detected coefficient after at least one
native update for sufficiently small positive time steps. This rules out
vacuous fringe contrast due to a zero single-source coefficient. -/
theorem single_point_after_update (w : Character (Torus N)) (h : ℝ)
    (hsmall : ‖(h : ℂ) ^ 2 * detectorSymbol w‖ < 2) :
    single w h 0 pointLaunch 2 ≠ 0 := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, receiver_recurrence, single_point_at_launch,
    show single w h 0 (pointLaunch : Layer N) 0 = 0 by simp [single, tangent, detect],
    mul_one, sub_zero]
  intro hz
  have he : (h : ℂ) ^ 2 * detectorSymbol w = 2 := (sub_eq_zero.mp hz).symm
  rw [he] at hsmall
  norm_num at hsmall

end
end YoungInterference
