/-
Copyright (c) 2026 JD Jones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JD Jones
-/
module

public import LeanPool.PlanarMidpoint.Algebra
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-!
# Exact tangent-kernel certificates

Polynomial combinations of the obstruction rows isolate the first two tangent
coordinates. Interchanging the planar axes gives the remaining two.
-/

@[expose] public section

namespace PlanarMidpoint


/-- Interchanging the planar axes reverses the cubic coefficients and the derivative slots.
The two quartic components are interchanged and their coefficients are reversed. -/
private theorem kernel_reverse {a b c d : ℝ} {z : Fin 8 → ℝ}
    (h : Algebra.Kernel a b c d z) : Algebra.Kernel d c b a (z ∘ Fin.rev) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  change Algebra.Kernel d c b a ![z 7, z 6, z 5, z 4, z 3, z 2, z 1, z 0]
  delta Algebra.Kernel
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h9
  · linear_combination h8
  · linear_combination h7
  · linear_combination h6
  · linear_combination h5
  · linear_combination h4
  · linear_combination h3
  · linear_combination h2
  · linear_combination h1
  · linear_combination h0

private theorem tangent_coordinate_eq_zero {radius multiplier coordinate : ℝ}
    (hr : radius ≠ 0) (hm : multiplier ≠ 0)
    (h : multiplier * (radius ^ 4 * coordinate) = 0) : coordinate = 0 :=
  (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hm)).resolve_left (pow_ne_zero 4 hr)

/-- The derivative array of a pure-cube tangent, with denominators cleared. -/
def qTangentArray (s t : ℝ) (w : Fin 4 → ℝ) : Fin 8 → ℝ :=
  ![(s ^ 4 + 3 * s ^ 2 * t ^ 2) * w 0 + (-2 * s ^ 3 * t) * w 1,
    (2 * s * t ^ 3) * w 0 + (s ^ 4 - s ^ 2 * t ^ 2) * w 1,
    (-s ^ 2 * t ^ 2 + t ^ 4) * w 0 + (2 * s ^ 3 * t) * w 1,
    (-2 * s * t ^ 3) * w 0 + (3 * s ^ 2 * t ^ 2 + t ^ 4) * w 1,
    (s ^ 4 + 3 * s ^ 2 * t ^ 2) * w 2 + (-2 * s ^ 3 * t) * w 3,
    (2 * s * t ^ 3) * w 2 + (s ^ 4 - s ^ 2 * t ^ 2) * w 3,
    (-s ^ 2 * t ^ 2 + t ^ 4) * w 2 + (2 * s ^ 3 * t) * w 3,
    (-2 * s * t ^ 3) * w 2 + (3 * s ^ 2 * t ^ 2 + t ^ 4) * w 3]

private theorem qTangentArray_reverse (s t : ℝ) (w : Fin 4 → ℝ) :
    qTangentArray t s (w ∘ Fin.rev) = qTangentArray s t w ∘ Fin.rev := by
  funext i
  fin_cases i <;> simp [qTangentArray, Function.comp_apply, Fin.rev] <;> ring1

private theorem q_tangent_first_two (s t : ℝ) (w : Fin 4 → ℝ)
    (hρ : s ^ 2 + t ^ 2 ≠ 0)
    (h : Algebra.Kernel (s ^ 3) (s ^ 2 * t) (s * t ^ 2) (t ^ 3) (qTangentArray s t w)) :
    w 0 = 0 ∧ w 1 = 0 := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  norm_num [qTangentArray] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have coordinateZero : 36 * ((s ^ 2 + t ^ 2) ^ 4 * w 0) = 0 := by
    linear_combination (12 * s) * h0 + (84 * t) * h1 + (-18 * s) * h2 + (-9 * t) * h3 + (252 *
        s) * h4 + (-204 * t) * h5 + (28 * t) * h7 + (-93 * s) * h8
  have coordinateOne : 36 * ((s ^ 2 + t ^ 2) ^ 4 * w 1) = 0 := by
    linear_combination (-24 * t) * h0 + (88 * t) * h2 + (-93 * s) * h3 + (180 * t) * h4 + (36 *
        s) * h5 + (-111 * t) * h6 + (52 * s) * h7 + (-18 * t) * h8 + (-96 * s) * h9
  exact ⟨tangent_coordinate_eq_zero hρ (by norm_num) coordinateZero,
    tangent_coordinate_eq_zero hρ (by norm_num) coordinateOne⟩

theorem q_tangent_kernel (s t : ℝ) (w : Fin 4 → ℝ)
    (hρ : s ^ 2 + t ^ 2 ≠ 0)
    (h : Algebra.Kernel (s ^ 3) (s ^ 2 * t) (s * t ^ 2) (t ^ 3) (qTangentArray s t w)) :
    w = 0 := by
  have front := q_tangent_first_two s t w hρ h
  have back := q_tangent_first_two t s (w ∘ Fin.rev) (by rwa [add_comm]) (by
    rw [qTangentArray_reverse, mul_comm (t ^ 2) s, mul_comm t (s ^ 2)]
    exact kernel_reverse h)
  funext i
  fin_cases i
  · exact front.1
  · exact front.2
  · exact back.2
  · exact back.1

/-- The derivative array of a second-graph tangent, with denominators cleared. -/
def rTangentArray (s t : ℝ) (w : Fin 4 → ℝ) : Fin 8 → ℝ :=
  ![(-3 * s ^ 2 * t ^ 2 + 3 * t ^ 4) * w 0 + (6 * s ^ 3 * t) * w 1,
    (-6 * s * t ^ 3) * w 0 + (-2 * s ^ 4 + 5 * s ^ 2 * t ^ 2 + t ^ 4) * w 1,
    (s ^ 4 + 5 * s ^ 2 * t ^ 2 - 2 * t ^ 4) * w 0 + (-6 * s ^ 3 * t) * w 1,
    (6 * s * t ^ 3) * w 0 + (3 * s ^ 4 - 3 * s ^ 2 * t ^ 2) * w 1,
    (-3 * s ^ 2 * t ^ 2 + 3 * t ^ 4) * w 2 + (6 * s ^ 3 * t) * w 3,
    (-6 * s * t ^ 3) * w 2 + (-2 * s ^ 4 + 5 * s ^ 2 * t ^ 2 + t ^ 4) * w 3,
    (s ^ 4 + 5 * s ^ 2 * t ^ 2 - 2 * t ^ 4) * w 2 + (-6 * s ^ 3 * t) * w 3,
    (6 * s * t ^ 3) * w 2 + (3 * s ^ 4 - 3 * s ^ 2 * t ^ 2) * w 3]

private theorem rTangentArray_reverse (s t : ℝ) (w : Fin 4 → ℝ) :
    rTangentArray t s (w ∘ Fin.rev) = rTangentArray s t w ∘ Fin.rev := by
  funext i
  fin_cases i <;> simp [rTangentArray, Function.comp_apply, Fin.rev] <;> ring1

private theorem r_tangent_first_two (s t : ℝ) (w : Fin 4 → ℝ)
    (hρ : s ^ 2 + t ^ 2 ≠ 0)
    (h : Algebra.Kernel (3 * s * t ^ 2) (-2 * s ^ 2 * t + t ^ 3) (s ^ 3 - 2 * s * t ^ 2) (3 * s ^
        2 * t) (rTangentArray s t w)) :
    w 0 = 0 ∧ w 1 = 0 := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  norm_num [rTangentArray] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have coordinateZero : 349236 * ((s ^ 2 + t ^ 2) ^ 4 * w 0) = 0 := by
    linear_combination (198044 * s) * h0 + (-14059 * t) * h1 + (108436 * s) * h2 + (82684 * t) *
        h3 + (65600 * s) * h4 + (28576 * t) * h5 + (-79741 * s) * h6 + (-75082 * t) * h7 +
        (17002 * s) * h8 + (-92096 * t) * h9
  have coordinateOne : 843660 * ((s ^ 2 + t ^ 2) ^ 4 * w 1) = 0 := by
    linear_combination (378568 * t) * h0 + (-25705 * s) * h1 + (33086 * t) * h2 + (208000 * s) *
        h3 + (754768 * t) * h4 + (425152 * s) * h5 + (178570 * t) * h6 + (-57166 * s) * h7 +
        (-55135 * t) * h8 + (166672 * s) * h9
  exact ⟨tangent_coordinate_eq_zero hρ (by norm_num) coordinateZero,
    tangent_coordinate_eq_zero hρ (by norm_num) coordinateOne⟩

theorem r_tangent_kernel (s t : ℝ) (w : Fin 4 → ℝ)
    (hρ : s ^ 2 + t ^ 2 ≠ 0)
    (h : Algebra.Kernel (3 * s * t ^ 2) (-2 * s ^ 2 * t + t ^ 3) (s ^ 3 - 2 * s * t ^ 2) (3 * s ^
        2 * t) (rTangentArray s t w)) :
    w = 0 := by
  have front := r_tangent_first_two s t w hρ h
  have back := r_tangent_first_two t s (w ∘ Fin.rev) (by rwa [add_comm]) (by
    rw [rTangentArray_reverse,
      show 3 * t * s ^ 2 = 3 * s ^ 2 * t by ring1,
      show -2 * t ^ 2 * s + s ^ 3 = s ^ 3 - 2 * s * t ^ 2 by ring1,
      show t ^ 3 - 2 * t * s ^ 2 = -2 * s ^ 2 * t + t ^ 3 by ring1,
      show 3 * t ^ 2 * s = 3 * s * t ^ 2 by ring1]
    exact kernel_reverse h)
  funext i
  fin_cases i
  · exact front.1
  · exact front.2
  · exact back.2
  · exact back.1

end PlanarMidpoint
