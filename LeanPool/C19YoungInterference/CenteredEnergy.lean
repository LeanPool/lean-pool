/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Port of the MIT-licensed upstream proof by G. D. Partin. -/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! # Forced stability of a centered self-adjoint update -/

@[expose] public section

namespace YoungInterference.Centered

noncomputable section
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Here A includes the squared native time step. -/
def energy (A : V →ₗ[ℝ] V) (a b : V) : ℝ :=
  ‖b - a‖ ^ 2 + ⟪b, A a⟫

/-- Self-adjointness in the real inner product. -/
def symmetric (A : V →ₗ[ℝ] V) : Prop :=
  ∀ x y, ⟪x, A y⟫ = ⟪y, A x⟫

private theorem energy_rewrite (A : V →ₗ[ℝ] V) (hs : symmetric A) (a b : V) :
    energy A a b = ‖b - a‖ ^ 2 - ⟪b - a, A (b - a)⟫/4 + ⟪b + a, A (b + a)⟫/4 := by
  simp only [energy, map_sub, map_add, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, hs a b]
  ring

theorem coercive (A : V →ₗ[ℝ] V) (hs : symmetric A) (η : ℝ)
    (hpos : ∀ x, 0 ≤ ⟪x, A x⟫)
    (hCFL : ∀ x, ⟪x, A x⟫ ≤ 4 * (1 - η ^ 2) * ‖x‖ ^ 2) (a b : V) :
    η ^ 2 * ‖b - a‖ ^ 2 ≤ energy A a b := by
  rw [energy_rewrite A hs]
  nlinarith [hpos (b + a), hCFL (b - a)]

theorem energy_step (A : V →ₗ[ℝ] V) (hs : symmetric A) (a b c r : V)
    (h : (c - b) - (b - a) = r - A b) :
    energy A b c - energy A a b = ⟪c - a, r⟫ := by
  have hkin (u v : V) : ‖u‖ ^ 2 - ‖v‖ ^ 2 = ⟪u + v, u - v⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_sub_right, real_inner_comm u v]
    ring
  have hsum : (c - b) + (b - a) = c - a := by abel
  have hp : ⟪c, A b⟫ - ⟪b, A a⟫ = ⟪c - a, A b⟫ := by
    rw [inner_sub_left, hs b a]
  unfold energy
  calc
    _ = (‖c - b‖ ^ 2 - ‖b - a‖ ^ 2) + (⟪c, A b⟫ - ⟪b, A a⟫) := by ring
    _ = _ := by rw [hkin, hsum, h, hp, inner_sub_right]; ring

theorem velocity_control (A : V →ₗ[ℝ] V) (hs : symmetric A) (η : ℝ) (hη : 0 < η)
    (hpos : ∀ x, 0 ≤ ⟪x, A x⟫)
    (hCFL : ∀ x, ⟪x, A x⟫ ≤ 4 * (1 - η ^ 2) * ‖x‖ ^ 2) (a b : V) :
    ‖b - a‖ ≤ Real.sqrt (energy A a b) / η := by
  have hco := coercive A hs η hpos hCFL a b
  have he : 0 ≤ energy A a b := (by positivity : 0 ≤ η ^ 2 * ‖b - a‖ ^ 2).trans hco
  rw [le_div_iff₀ hη]
  have hh := Real.sq_sqrt he
  nlinarith [Real.sqrt_nonneg (energy A a b), norm_nonneg (b - a),
    mul_nonneg hη.le (norm_nonneg (b - a))]

/-- One forcing step grows the square root of the energy by at most the
scaled norm of its residual. -/
theorem sqrt_energy_step (A : V →ₗ[ℝ] V) (hs : symmetric A) (η : ℝ) (hη : 0 < η)
    (hpos : ∀ x, 0 ≤ ⟪x, A x⟫)
    (hCFL : ∀ x, ⟪x, A x⟫ ≤ 4 * (1 - η ^ 2) * ‖x‖ ^ 2) (a b c r : V)
    (h : (c - b) - (b - a) = r - A b) :
    Real.sqrt (energy A b c) ≤ Real.sqrt (energy A a b) + ‖r‖ / η := by
  let x := Real.sqrt (energy A b c)
  let y := Real.sqrt (energy A a b)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hsq₁ : x ^ 2 = energy A b c := Real.sq_sqrt
    ((by positivity : 0 ≤ η ^ 2 * ‖c - b‖ ^ 2).trans (coercive A hs η hpos hCFL b c))
  have hsq₀ : y ^ 2 = energy A a b := Real.sq_sqrt
    ((by positivity : 0 ≤ η ^ 2 * ‖b - a‖ ^ 2).trans (coercive A hs η hpos hCFL a b))
  have hsum : ‖c - a‖ ≤ (x + y) / η := by
    rw [show c - a = (c - b) + (b - a) by abel, add_div]
    exact (norm_add_le _ _).trans (add_le_add
      (velocity_control A hs η hη hpos hCFL b c)
      (velocity_control A hs η hη hpos hCFL a b))
  have he : x ^ 2 - y ^ 2 ≤ (x + y) * (‖r‖ / η) := by
    rw [hsq₁, hsq₀, energy_step A hs a b c r h]
    calc
      _ ≤ ‖c - a‖ * ‖r‖ := real_inner_le_norm _ _
      _ ≤ ((x + y) / η) * ‖r‖ := mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
      _ = _ := by ring
  rcases eq_or_lt_of_le (add_nonneg hx hy) with hzero | hsum_pos
  · change x ≤ y + ‖r‖ / η
    linarith [div_nonneg (norm_nonneg r) hη.le]
  · have hmul : (x - y) * (x + y) ≤ (‖r‖ / η) * (x + y) := by nlinarith
    have hb := le_of_mul_le_mul_right hmul hsum_pos
    change x ≤ y + ‖r‖ / η
    linarith

/-- Uniform finite-time stability for two matched initial layers. The error
is bounded by the discrete residual accumulated twice in time. -/
theorem accumulated_error (A : V →ₗ[ℝ] V) (hs : symmetric A) (η R : ℝ)
    (hη : 0 < η) (_hR : 0 ≤ R)
    (hpos : ∀ x, 0 ≤ ⟪x, A x⟫)
    (hCFL : ∀ x, ⟪x, A x⟫ ≤ 4 * (1 - η ^ 2) * ‖x‖ ^ 2)
    (u r : ℕ → V) (h₀ : u 0 = 0) (h₁ : u 1 = 0)
    (hstep : ∀ n, (u (n + 2) - u (n + 1)) - (u (n + 1) - u n) = r n - A (u (n + 1)))
    (hres : ∀ n, ‖r n‖ ≤ R) (n : ℕ) :
    ‖u (n + 1)‖ ≤ (n : ℝ) * (n + 1) * R / (2 * η ^ 2) := by
  have hE (j : ℕ) : Real.sqrt (energy A (u j) (u (j + 1))) ≤ (j : ℝ) * R / η := by
    induction j with
    | zero => simp [h₀, h₁, energy]
    | succ j hj =>
      have he := sqrt_energy_step A hs η hη hpos hCFL (u j) (u (j + 1))
        (u (j + 2)) (r j) (hstep j)
      change Real.sqrt (energy A (u (j + 1)) (u (j + 2))) ≤ _
      push_cast
      calc
        _ ≤ (j : ℝ) * R / η + R / η := he.trans (add_le_add hj
          (div_le_div_of_nonneg_right (hres j) hη.le))
        _ = _ := by ring
  induction n with
  | zero => simp [h₁]
  | succ n hn =>
    have hv := velocity_control A hs η hη hpos hCFL (u (n + 1)) (u (n + 2))
    change ‖u (n + 2)‖ ≤ _
    have htriangle : ‖u (n + 2)‖ ≤ ‖u (n + 1)‖ + ‖u (n + 2) - u (n + 1)‖ := by
      conv_lhs => rw [show u (n + 2) = u (n + 1) + (u (n + 2) - u (n + 1)) by abel]
      exact norm_add_le _ _
    calc
      _ ≤ (n : ℝ) * (n + 1) * R / (2 * η ^ 2) + ((n + 1 : ℕ) : ℝ) * R / η / η :=
        htriangle.trans (add_le_add hn (hv.trans (div_le_div_of_nonneg_right (hE (n + 1)) hη.le)))
      _ = _ := by push_cast; ring

end
end YoungInterference.Centered
