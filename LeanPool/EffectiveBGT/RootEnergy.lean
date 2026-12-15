/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootFixed

/-! Variational comparison at two speeds and the matrix energy identity. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Spectral Equiv Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → ℝ} {a b τ : ℝ}

theorem cross_jump (R : Law (Perm ι)) (rs : R.Symm) (f m : ι → ℝ) :
    R.avg (fun s => jump f s ⬝ᵥ jump m s) = -2 * (m ⬝ᵥ R.meanVec (jump f)) := by
  let U : Moves R ι := ⟨id⟩
  apply U.cross rs f m
  intro s _
  change shift s *ᵥ shift s⁻¹ *ᵥ f = f
  rw [← shift_comp, mul_inv_cancel, shift_id]

theorem cross_energy (R : Law (Perm ι)) (rs : R.Symm) (f m : ι → ℝ)
    {p : ℝ} (pos : 0 < p) :
    -4 * a ^ 2 * (m ⬝ᵥ R.meanVec (jump f)) ≤ p * energy a R f + p⁻¹ * energy a R m := by
  have y (s : Perm ι) :
      2 * (jump f s ⬝ᵥ jump m s) ≤ p * len (jump f s) ^ 2 + p⁻¹ * len (jump m s) ^ 2 := by
    have d := (abs_le.mp (dot_le (jump f s) (jump m s))).2
    apply le_of_mul_le_mul_left _ pos
    rw [mul_add, ← mul_assoc p p⁻¹, mul_inv_cancel₀ pos.ne']
    linarith only [mul_le_mul_of_nonneg_left d pos.le,
      sq_nonneg (p * len (jump f s) - len (jump m s))]
  have e := R.mono (fun x _ => y x)
  rw [R.mul, R.add, R.mul, R.mul, cross_jump R rs] at e
  unfold energy
  linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg a)]

namespace System
variable (M : System v a b τ)

theorem ep : 0 ≤ M.E := energy_nn _ _ _
theorem fp : 0 ≤ M.F := energy_nn _ _ _

theorem force_vec :
    M.f - v = (2 : ℝ) • (a ^ 2 • M.R.meanVec (jump M.f) + b ^ 2 • M.S.meanVec (jump M.f)) :=
  funext M.force

theorem force_dot (m : ι → ℝ) :
    m ⬝ᵥ (M.f - v) =
      2 * (a ^ 2 * (m ⬝ᵥ M.R.meanVec (jump M.f)) + b ^ 2 * (m ⬝ᵥ M.S.meanVec (jump M.f))) := by
  rw [M.force_vec, dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_smul]
  rfl

theorem work : M.f ⬝ᵥ (M.f - v) = -(M.E + M.F) := by
  have r := cross_jump M.R M.rs M.f M.f
  have s := cross_jump M.S M.ss M.f M.f
  simp only [dot_self] at r s
  rw [M.force_dot, E, F, energy, energy, r, s]
  ring

theorem compare (m : ι → ℝ) {p : ℝ} (pos : 0 < p) :
    M.J ≤ len (m - v) ^ 2 + (p - 1) * M.E + p⁻¹ * energy a M.R m + energy b M.S m := by
  have e := sq_nonneg (len ((m - v) - (M.f - v)))
  rw [len_sub_sq, sub_dotProduct] at e
  have w := dot_self (M.f - v)
  rw [sub_dotProduct, M.work] at w
  have q := M.force_dot m
  have r := cross_energy (a := a) M.R M.rs M.f m pos
  have s := cross_energy (a := b) M.S M.ss M.f m (one_pos : (0 : ℝ) < 1)
  rw [inv_one] at s
  unfold J E F at *
  linarith only [e, w, q, r, s]

theorem minimize (m : ι → ℝ) :
    M.J ≤ len (m - v) ^ 2 + energy a M.R m + energy b M.S m := by
  simpa using M.compare m (one_pos : (0 : ℝ)<1)

end System

/-! Pair the entrywise stationary equation with a fixed test matrix.
The same identity with a rank-one test will control the exponential. -/

/-- Pair a fixed test matrix with the matrix whose energy is being evaluated. -/
def eval (A B : Matrix ι ι ℝ) := Law.pairing A B

omit [DecidableEq ι] in
theorem eval_mean (A : Matrix ι ι ℝ) (P : Law (Perm ι))
    (F : Perm ι → Matrix ι ι ℝ) :
    eval A (Matrix.of fun i j => P.avg (fun s => F s i j)) = P.avg (fun s => eval A (F s)) := by
  simp only [eval, Law.pairing, Matrix.of_apply, P.sum, P.mul]

omit [DecidableEq ι] in
theorem eval_outer (A : Matrix ι ι ℝ) (y : ι → ℝ) :
    eval A (Matrix.of fun i j => y i * y j) = form A y := by
  unfold eval Law.pairing form
  simp only [Matrix.of_apply, dotProduct, mulVec, mul_sum]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq ι] in
theorem eval_flip (A B : Matrix ι ι ℝ) : eval A B = eval B A := by
  unfold eval Law.pairing
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

namespace System
variable (M : System v a b τ)

theorem field_eval (A : Matrix ι ι ℝ) :
    eval A M.Q = a ^ 2 * M.R.avg (fun s => form A (jump M.f s)) +
      τ * (a ^ 2 * M.R.avg (fun s => eval A (rot M.Q s) - eval A M.Q) +
           b ^ 2 * M.S.avg (fun s => eval A (rot M.Q s) - eval A M.Q)) := by
  conv_lhs =>
    rw [eval, Law.pairing]
    arg 2; ext i; arg 2; ext j
    rw [M.field i j]
  simp_rw [← eval_outer]
  simp only [eval, Law.pairing, Matrix.of_apply, Law.sum, Law.sub, Law.const, mul_sum,
    mul_add, mul_sub, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [Law.mul]
  ring

theorem field_form (w : ι → ℝ) :
    form M.Q w = a ^ 2 * M.R.avg (fun s => (w ⬝ᵥ jump M.f s) ^ 2) +
      τ * (a ^ 2 * M.R.avg (fun s => form (rot M.Q s) w - form M.Q w) +
           b ^ 2 * M.S.avg (fun s => form (rot M.Q s) w - form M.Q w)) := by
  let B : Matrix ι ι ℝ := Matrix.of fun i j => w i * w j
  have flat (A : Matrix ι ι ℝ) : eval B A = form A w :=
    (eval_flip _ _).trans (eval_outer _ _)
  have simple (z : ι → ℝ) : form B z = (w ⬝ᵥ z) ^ 2 := by
    simp only [form, B, dotProduct, mulVec, Matrix.of_apply, sq, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simpa only [flat, simple] using M.field_eval B

theorem identity : mass M.Q + τ / 2 * M.leak = M.hit := by
  have p := M.field_eval M.Q
  have e (s : Perm ι) : eval M.Q (rot M.Q s) - eval M.Q M.Q = -1 / 2 * turn M.Q s := by
    rw [turn, Law.shift_energy, eval, eval, Law.pairing_self, rot]
    ring
  simp only [e, Law.mul] at p
  rw [eval, Law.pairing_self] at p
  unfold leak hit
  linarith only [p]

theorem leak_nn : 0 ≤ M.leak :=
  add_nonneg (mul_nonneg (sq_nonneg _) (M.R.ge fun _ _ => turn_nn _ _))
    (mul_nonneg (sq_nonneg _) (M.S.ge fun _ _ => turn_nn _ _))

theorem mass_le (tp : 0 ≤ τ) : mass M.Q ≤ M.hit :=
  le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) M.leak_nn)) M.identity.le

theorem hit_nn (tp : 0 ≤ τ) : 0 ≤ M.hit :=
  le_trans (by unfold mass; positivity) (M.mass_le tp)

theorem hit_le {p : ℝ} (pp : 0 ≤ p) (bd : mass M.Q ≤ p ^ 2) : M.hit ≤ p * M.E := by
  rw [hit, E, energy, mul_left_comm, ← M.R.mul p]
  exact mul_le_mul_of_nonneg_left
    (M.R.mono fun _ _ => (le_abs_self _).trans (form_bound pp bd _)) (sq_nonneg _)

theorem mass_le_one (tp : 0 ≤ τ) (small : M.E ≤ 1) : mass M.Q ≤ 1 := by
  have nn : 0 ≤ mass M.Q := by unfold mass; positivity
  have p := Real.sqrt_nonneg (mass M.Q)
  have e := Real.sq_sqrt nn
  have b := (M.mass_le tp).trans ((M.hit_le p e.ge).trans (mul_le_of_le_one_right p small))
  nlinarith only [p, e, b]

end System
end BGT.Root
