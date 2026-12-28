/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Port of the MIT-licensed upstream proof by G. D. Partin. -/
module

public import LeanPool.C19YoungInterference.Amplitude
public import LeanPool.C19YoungInterference.CenteredEnergy
public import LeanPool.C19Core.Extensions.CoarseGraining.LongWaveEquations
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Native C19 spring form on a periodic optical lattice -/

@[expose] public section

namespace YoungInterference.Spring

noncomputable section
open Native Amplitude Stage1Native
open scoped BigOperators RealInnerProductSpace

variable {N : ℕ} [NeZero N]
/-- Real square-summable scalar fields on the finite periodic lattice. -/
abbrev Grid (N : ℕ) := EuclideanSpace ℝ (Torus N)

/-- The site permutation induced by one periodic neighbor translation. -/
def shiftPerm (v : C19Neighbor) : Equiv.Perm (Torus N) :=
  Equiv.addRight (shift 0 v)

omit [NeZero N] in
theorem shiftPerm_apply (v : C19Neighbor) (x : Torus N) :
    shiftPerm v x = shift x v := by
  funext j
  simp [shiftPerm, shift, Equiv.addRight]

theorem shift_sum (v : C19Neighbor) (f : Torus N → ℝ) :
    ∑ x, f (shift x v) = ∑ x, f x := by
  simp_rw [← shiftPerm_apply]
  exact Fintype.sum_equiv (shiftPerm v) (fun x => f (shiftPerm v x)) f (fun _ => rfl)

omit [NeZero N] in
theorem back_shift (x : Torus N) (v : C19Neighbor) :
    shift (shift x v) (c19Reverse v) = x := by
  funext j
  simp [shift, c19_reverse_coord]

private theorem reverse_invol (v : C19Neighbor) : c19Reverse (c19Reverse v) = v := by
  fin_cases v <;> rfl

private theorem reverse_weight (v : C19Neighbor) : c19Weight (c19Reverse v) = c19Weight v := by
  fin_cases v <;> rfl

private theorem weight_total : ∑ v : C19Neighbor, c19Weight v = 24 := by
  exact C19Core.CoarseGraining.weights_sum

/-- Time-step-scaled positive spring operator on the finite grid. -/
def operator (h : ℝ) : Grid N →ₗ[ℝ] Grid N where
  toFun u := WithLp.toLp 2 (fun x => h ^ 2 * (2 * scalarLap u x))
  map_add' u v := by
    apply PiLp.ext
    intro x
    change h ^ 2 * (2 * scalarLap (fun y => u y + v y) x) =
      h ^ 2 * (2 * scalarLap u x) + h ^ 2 * (2 * scalarLap v x)
    unfold scalarLap
    have hh (d : C19Neighbor) : c19Weight d *
        (u x + v x - (u (shift x d) + v (shift x d))) =
        c19Weight d * (u x - u (shift x d)) + c19Weight d * (v x - v (shift x d)) := by ring
    simp_rw [hh, Finset.sum_add_distrib]
    ring
  map_smul' k u := by
    apply PiLp.ext
    intro x
    change h ^ 2 * (2 * scalarLap (fun y => k * u y) x) = k * (h ^ 2 * (2 * scalarLap u x))
    unfold scalarLap
    have hh (d : C19Neighbor) : c19Weight d * (k * u x - k * u (shift x d)) =
        k * (c19Weight d * (u x - u (shift x d))) := by ring
    simp_rw [hh, ← Finset.mul_sum]
    ring

omit [NeZero N] in
@[simp] theorem operator_apply (h : ℝ) (u : Grid N) (x : Torus N) :
    operator h u x = h ^ 2 * (2 * scalarLap u x) := rfl

private theorem reversed_pairing (f g : Scalar N) :
    (∑ v : C19Neighbor, ∑ x, c19Weight v * (f (shift x v) * (g (shift x v) - g x))) =
      ∑ v : C19Neighbor, ∑ x, c19Weight v * (f x * (g x - g (shift x v))) := by
  let rev : Equiv.Perm C19Neighbor := ⟨c19Reverse,c19Reverse,reverse_invol,reverse_invol⟩
  trans ∑ v : C19Neighbor, ∑ x, c19Weight (c19Reverse v) *
    (f x * (g x - g (shift x (c19Reverse v))))
  · apply Finset.sum_congr rfl
    intro v _
    rw [reverse_weight]
    simpa only [back_shift] using (shift_sum v (fun x =>
      c19Weight v * (f x * (g x - g (shift x (c19Reverse v))))))
  · exact Fintype.sum_equiv rev _ _ (fun _ => rfl)

theorem spring_form (h : ℝ) (u v : Grid N) :
    ⟪u, operator h v⟫ =
      h ^ 2 * ∑ d : C19Neighbor, ∑ x,
        c19Weight d * ((u x - u (shift x d)) * (v x - v (shift x d))) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, operator_apply, scalarLap]
  let term := fun (d : C19Neighbor) x => c19Weight d * (u x * (v x - v (shift x d)))
  have hleft :
      (∑ x, h ^ 2 * (2 * ∑ d : C19Neighbor, c19Weight d * (v x - v (shift x d))) * u x) =
        h ^ 2 * (2 * ∑ d : C19Neighbor, ∑ x, term d x) := by
    simp only [Finset.mul_sum, Finset.sum_mul, term]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hright :
      (∑ d : C19Neighbor, ∑ x, c19Weight d *
        ((u x - u (shift x d)) * (v x - v (shift x d)))) =
        2 * ∑ d : C19Neighbor, ∑ x, term d x := by
    have he (d : C19Neighbor) (x : Torus N) :
        c19Weight d * ((u x - u (shift x d)) * (v x - v (shift x d))) =
          term d x + c19Weight d * (u (shift x d) * (v (shift x d) - v x)) := by
      dsimp [term]
      ring
    simp_rw [he, Finset.sum_add_distrib, reversed_pairing]
    change _ + _ = _
    ring
  exact hleft.trans (congrArg (fun x : ℝ => h ^ 2 * x) hright.symm)

theorem symmetric (h : ℝ) : Centered.symmetric (operator (N := N) h) := by
  intro u v
  simp only [spring_form]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem nonnegative (h : ℝ) (u : Grid N) : 0 ≤ ⟪u, operator h u⟫ := by
  rw [spring_form]
  refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun d _ =>
    Finset.sum_nonneg (fun x _ => mul_nonneg (c19_weight_positive d).le ?_)))
  exact mul_self_nonneg _

theorem upper (h : ℝ) (u : Grid N) : ⟪u, operator h u⟫ ≤ (96 * h ^ 2) * ‖u‖ ^ 2 := by
  have hu : ∑ x, (u x) ^ 2 = ‖u‖ ^ 2 := by
    exact (EuclideanSpace.real_norm_sq_eq u).symm
  have hd (d : C19Neighbor) :
      (∑ x, c19Weight d * ((u x - u (shift x d)) * (u x - u (shift x d)))) ≤
        c19Weight d * (4 * ‖u‖ ^ 2) := by
    rw [← hu, Finset.mul_sum, Finset.mul_sum]
    calc
      _ ≤ ∑ x, c19Weight d * (2 * (u x) ^ 2 + 2 * (u (shift x d)) ^ 2) := by
        apply Finset.sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (c19_weight_positive d).le
        nlinarith [sq_nonneg (u x + u (shift x d))]
      _ = _ := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
        simp_rw [shift_sum d (fun x => (u x) ^ 2)]
        ring
  rw [spring_form]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun d _ => hd d)) (sq_nonneg h)).trans
  rw [← Finset.sum_mul, weight_total]
  ring_nf
  exact le_rfl

/-- A centered residual with identical initial layers has no exponential
refinement penalty. The resulting norm is on the three-dimensional grid. -/
theorem stable_residual (h R : ℝ) (hCFL : 96 * h ^ 2 ≤ 3) (hR : 0 ≤ R)
    (u r : ℕ → Grid N) (h₀ : u 0 = 0) (h₁ : u 1 = 0)
    (hstep : ∀ n, (u (n + 2) - u (n + 1)) - (u (n + 1) - u n) =
      r n - operator h (u (n + 1))) (hres : ∀ n, ‖r n‖ ≤ R) (n : ℕ) :
    ‖u (n + 1)‖ ≤ 2 * (n : ℝ) * (n + 1) * R := by
  have hupper (x : Grid N) : ⟪x, operator h x⟫ ≤ 4 * (1 - (1 / 2 : ℝ) ^ 2) * ‖x‖ ^ 2 := by
    calc
      _ ≤ (96 * h ^ 2) * ‖x‖ ^ 2 := upper h x
      _ ≤ 3 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hCFL (sq_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ (n : ℝ) * (n + 1) * R / (2 * (1 / 2 : ℝ) ^ 2) :=
      Centered.accumulated_error (V := Grid N) (operator (N := N) h) (symmetric h) (1 / 2) R
        (by norm_num) hR (nonnegative h) hupper u r h₀ h₁ hstep hres n
    _ = _ := by ring

end
end YoungInterference.Spring
