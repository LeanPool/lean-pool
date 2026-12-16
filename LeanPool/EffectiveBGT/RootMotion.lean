/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootWeights

/-! Displacements and quadratic forms for genuine permutations. The
permutations need agree with local translations only on a smaller set. -/

@[expose] public noncomputable section
namespace BGT.Root
open Finset Matrix Spectral Walks Equiv

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The change in a vector after applying a permutation. -/
def jump (f : ι → ℝ) (s : Perm ι) := shift s *ᵥ f - f

theorem shift_comp (g s : Perm ι) (f : ι → ℝ) :
    shift (g * s) *ᵥ f = shift g *ᵥ shift s *ᵥ f := by
  funext i
  simp only [Local.Paths.shift_apply]
  rfl

@[simp] theorem shift_id (f : ι → ℝ) : shift (1 : Perm ι) *ᵥ f = f := by
  funext i
  simp [Local.Paths.shift_apply, Equiv.Perm.one_def]

@[simp] theorem jump_id (f : ι → ℝ) : jump f 1 = 0 := by simp [jump]

theorem jump_mul (f : ι → ℝ) (g s : Perm ι) :
    jump f (g * s) = jump f g + shift g *ᵥ jump f s := by
  rw [jump, jump, jump, shift_comp, mulVec_sub]
  abel

theorem jump_triangle (f : ι → ℝ) (g s : Perm ι) :
    len (jump f (g * s)) ≤ len (jump f g) + len (jump f s) := by
  rw [jump_mul]
  exact (len_add _ _).trans_eq (by rw [moved_len])

@[simp] theorem jump_inv (f : ι → ℝ) (s : Perm ι) :
    len (jump f s⁻¹) = len (jump f s) := by
  have b := jump_mul f s s⁻¹
  rw [mul_inv_cancel, jump_id, eq_comm, add_eq_zero_iff_eq_neg] at b
  rw [b, len_neg, moved_len]

theorem jump_pair (f : ι → ℝ) (g s : Perm ι) :
    len (jump f (g⁻¹ * s)) = len (shift s *ᵥ f - shift g *ᵥ f) := by
  rw [← moved_len g (jump _ _), jump, mulVec_sub, ← shift_comp, mul_inv_cancel_left]

theorem change_vector (f v : ι → ℝ) (g : Perm ι) :
    len (jump v g) ≤ len (jump f g) + 2 * len (f - v) := by
  have p := len_chain (shift g *ᵥ v) (shift g *ᵥ f) v
  rw [← mulVec_sub, moved_len, len_comm v f] at p
  unfold jump
  linarith only [p, len_chain (shift g *ᵥ f) f v]

/-- The mean squared change of the vector, multiplied by the speed parameter squared. -/
def energy (a : ℝ) (R : Law (Perm ι)) (f : ι → ℝ) :=
  a ^ 2 * R.avg fun s => len (jump f s) ^ 2

theorem energy_nn (a : ℝ) (R : Law (Perm ι)) (f : ι → ℝ) : 0 ≤ energy a R f :=
  mul_nonneg (sq_nonneg _) (R.ge fun _ _ => sq_nonneg _)

/-- The squared Frobenius norm of the commutator of the permutation matrix and `Q`. -/
def turn (Q : Matrix ι ι ℝ) (s : Perm ι) := mass (shift s * Q - Q * shift s)

theorem turn_nn (Q : Matrix ι ι ℝ) (s : Perm ι) : 0 ≤ turn Q s := by
  unfold turn mass
  positivity

/-- The matrix whose rows and columns have both been permuted. -/
def rot (Q : Matrix ι ι ℝ) (s : Perm ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => Q (s.symm i) (s.symm j)

theorem turn_eq (Q : Matrix ι ι ℝ) (s : Perm ι) : turn Q s = mass (rot Q s - Q) := by
  rw [turn, shift_diff, mass]
  conv_rhs => rw [← Equiv.sum_comp s (fun i => ∑ j, ((rot Q s - Q) i j) ^ 2)]
  apply sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp s (fun j => ((rot Q s - Q) (s i) j) ^ 2)]
  simp [rot]

/-- The quadratic form represented by the matrix. -/
def form (Q : Matrix ι ι ℝ) (v : ι → ℝ) := v ⬝ᵥ Q *ᵥ v

omit [DecidableEq ι] in
theorem form_bound {Q : Matrix ι ι ℝ} {a : ℝ} (ap : 0 ≤ a)
    (bd : mass Q ≤ a ^ 2) (v : ι → ℝ) : |form Q v| ≤ a * len v ^ 2 :=
  (dot_le _ _).trans ((mul_le_mul_of_nonneg_left
    (op_len ap (op_of_mass bd) v) (len_nn v)).trans_eq (by ring))

omit [DecidableEq ι] in
theorem form_unit {Q : Matrix ι ι ℝ} {a : ℝ} (ap : 0 ≤ a)
    (bd : mass Q ≤ a ^ 2) {v : ι → ℝ} (h : len v ≤ 1) : |form Q v| ≤ a :=
  (form_bound ap bd v).trans (mul_le_of_le_one_right ap
    (by simpa using pow_le_pow_left₀ (len_nn _) h 2))

theorem form_rot (Q : Matrix ι ι ℝ) (s : Perm ι) (v : ι → ℝ) :
    form (rot Q s) v = form Q (shift s.symm *ᵥ v) := by
  have act : shift s.symm *ᵥ v = fun i => v (s i) := by funext; simp [Local.Paths.shift_apply]
  rw [act]
  simp only [form, dotProduct, mulVec, rot, Matrix.of_apply]
  rw [← Equiv.sum_comp s (fun i => v i * ∑ j, Q (s.symm i) (s.symm j) * v j)]
  apply sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp s (fun j => Q (s.symm (s i)) (s.symm j) * v j)]
  simp

theorem turn_form (Q : Matrix ι ι ℝ) (s : Perm ι) {v : ι → ℝ} (h : len v ≤ 1) :
    (form (rot Q s) v - form Q v) ^ 2 ≤ turn Q s := by
  have le := form_unit (Q := rot Q s - Q) (Real.sqrt_nonneg (turn Q s))
    (by rw [Real.sq_sqrt (turn_nn _ _), turn_eq]) h
  simp only [form, sub_mulVec, dotProduct_sub] at le
  exact (sq_le_sq.mpr (le.trans (le_abs_self _))).trans_eq (Real.sq_sqrt (turn_nn _ _))

/-- The score for an active step, including projected displacement and the matrix commutator. -/
def activeScore (a τ : ℝ) (f : ι → ℝ) (Q : Matrix ι ι ℝ) (s : Perm ι) :=
  a ^ 2 * (len (jump f s) ^ 2 - form Q (jump f s) / 4 + τ * turn Q s / 16)

/-- The score for a base step, combining displacement with the matrix commutator. -/
def baseScore (b τ : ℝ) (f : ι → ℝ) (Q : Matrix ι ι ℝ) (s : Perm ι) :=
  b ^ 2 * (len (jump f s) ^ 2 + τ * turn Q s / 16)

/-- Two laws, one on the steps being refined and one on the fixed
conjugators. The covariance is transported by both walks. -/
structure System (v : ι → ℝ) (a b τ : ℝ) where
  /-- The law of the active permutations. -/
  R : Law (Perm ι)
  /-- The law of the base permutations. -/
  S : Law (Perm ι)
  rs : R.Symm
  ss : S.Symm
  /-- The vector solving the coupled variational equations. -/
  f : ι → ℝ
  /-- The symmetric matrix solving the quadratic equation of the variational model. -/
  Q : Matrix ι ι ℝ
  sym : Q.IsHermitian
  force : ∀ i, f i - v i =
    2 * (a ^ 2 * R.avg (fun s => jump f s i) + b ^ 2 * S.avg (fun s => jump f s i))
  field : ∀ i j, Q i j = a ^ 2 * R.avg (fun s => jump f s i * jump f s j) +
    τ * (a ^ 2 * R.avg (fun s => rot Q s i j - Q i j) +
         b ^ 2 * S.avg (fun s => rot Q s i j - Q i j))

namespace System
variable {v : ι → ℝ} {a b τ : ℝ} (M : System v a b τ)

/-- The energy of the active step law. -/
def E := energy a M.R M.f
/-- The energy of the base step law. -/
def F := energy b M.S M.f
/-- The combined variational objective for the two-speed model. -/
def J := len (M.f - v) ^ 2 + M.E + M.F
/-- The expected quadratic response of active displacements. -/
def hit := a ^ 2 * M.R.avg fun s => form M.Q (jump M.f s)
/-- The combined commutator mass of the active and base laws. -/
def leak := a ^ 2 * M.R.avg (turn M.Q) + b ^ 2 * M.S.avg (turn M.Q)

/-- The condition that all paired scores in each law are close to the corresponding mean score. -/
def Balanced (ε : ℝ) : Prop :=
  (∀ s ∈ M.R.dom, pairScore (activeScore a τ M.f M.Q) s ≤
    M.R.avg (activeScore a τ M.f M.Q) + ε) ∧
  ∀ s ∈ M.S.dom, pairScore (baseScore b τ M.f M.Q) s ≤ M.S.avg (baseScore b τ M.f M.Q) + ε

end System
end BGT.Root
