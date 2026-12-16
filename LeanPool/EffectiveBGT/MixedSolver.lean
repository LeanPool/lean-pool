/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.MixedMetric

/-! A finite Neumann iteration for the regularized Dirichlet problem.
The residual is bounded without using any spectral lower bound. -/

@[expose] public noncomputable section
namespace BGT.Walks.Moves
open Finset Matrix Spectral

variable {G ι : Type} [Fintype ι] [DecidableEq ι] {P : Law G}
variable (U : Moves P ι) (v : ι → ℝ) {c : ℝ} {n : ℕ}

/-- The mean of a vector after applying a step permutation. -/
def transfer (f : ι → ℝ) := P.meanVec (fun s => U.move s f)

/-- The finite iteration for the regularized quadratic minimization problem. -/
def solve (c : ℝ) : ℕ → ι → ℝ
  | 0 => 0
  | i + 1 => (1 + 2 * c)⁻¹ • (v + (2 * c) • U.transfer (solve c i))

/-- The gradient of the regularized objective, divided by two. -/
def gradient (c : ℝ) (f : ι → ℝ) := f - v - (2 * c) • U.drift f

/-- The squared distance to the target plus the weighted mean step energy. -/
def objective (c : ℝ) (f : ι → ℝ) := len (f - v) ^ 2 + c * U.en f

theorem transfer_len (f : ι → ℝ) : len (U.transfer f) ≤ len f :=
  P.len_mean_le fun s _ => (U.move_len s f).le

theorem transfer_sub (f g : ι → ℝ) : U.transfer (f - g) = U.transfer f - U.transfer g := by
  simp only [transfer, move, mulVec_sub, P.mean_sub]

theorem transfer_smul (t : ℝ) (f : ι → ℝ) : U.transfer (t • f) = t • U.transfer f := by
  simp only [transfer, move, mulVec_smul, P.mean_smul]

theorem drift_eq (f : ι → ℝ) : U.drift f = U.transfer f - f := by
  rw [drift, show U.jump f = (fun x => U.move x f - f) from rfl, P.mean_sub, P.mean_const]
  rfl

theorem gradient_eq (cp : 0 < c) (n : ℕ) :
    U.gradient v c (U.solve v c n) = (1 + 2 * c) • (U.solve v c n - U.solve v c (n + 1)) := by
  rw [gradient, U.drift_eq, solve, smul_sub, smul_sub, smul_inv_smul₀ (by positivity)]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem gradient_step (cp : 0 < c) (n : ℕ) :
    U.gradient v c (U.solve v c (n + 1)) =
      (2 * c / (1 + 2 * c)) • U.transfer (U.gradient v c (U.solve v c n)) := by
  rw [U.gradient_eq v cp, U.gradient_eq v cp, U.transfer_smul, U.transfer_sub,
    ← SemigroupAction.mul_smul, div_mul_cancel₀ _ (by positivity)]
  rw [solve, solve]
  rw [← smul_sub, smul_inv_smul₀ (by positivity), add_sub_add_left_eq_sub, smul_sub, solve]

theorem residual (cp : 0 < c) (norm : len v = 1) (n : ℕ) :
    len (U.gradient v c (U.solve v c n)) ≤ (2 * c / (1 + 2 * c)) ^ n := by
  induction n with
  | zero =>
    have e : U.drift 0 = 0 := by
      rw [U.drift_eq]
      simp only [transfer, move, mulVec_zero, P.mean_const, sub_zero]
    rw [solve, gradient, e, smul_zero, sub_zero, zero_sub, len_neg, norm, pow_zero]
  | succ n ih =>
    rw [U.gradient_step v cp, len_scale _ (by positivity), pow_succ']
    exact mul_le_mul_of_nonneg_left ((U.transfer_len _).trans ih) (by positivity)

theorem residual_small (cp : 0 < c) (norm : len v = 1) {r : ℝ} (rp : 0 < r)
    (bound : 2 * c ≤ (n : ℝ) * r) :
    len (U.gradient v c (U.solve v c n)) ≤ r := by
  have p := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (2 * c) by
    exact le_trans (show (-2 : ℝ) ≤ 0 by norm_num) (by positivity)) n
  have k : 1 + 1 / (2 * c) = (1 + 2 * c) / (2 * c) := by field_simp; ring
  rw [k] at p
  apply (U.residual v cp norm n).trans
  rw [← inv_div, inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
  have e : 1 ≤ ((n : ℝ) * (1 / (2 * c))) * r := by
    field_simp
    linarith
  rw [mul_comm r]
  exact e.trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left zero_le_one).trans p) rp.le)

theorem drift_from_gradient (c : ℝ) (cp : 0 < c) (f : ι → ℝ) :
    2 * c * len (U.drift f) ≤ len (f - v) + len (U.gradient v c f) := by
  rw [← len_scale _ (by positivity), show (2 * c) • U.drift f =
    (f - v) - U.gradient v c f by unfold gradient; abel]
  exact len_sub _ _

variable [Group G]

theorem cross (sym : P.Symm) (f g : ι → ℝ)
    (inv : ∀ s ∈ P.dom, U.move s (U.move s⁻¹ f) = f) :
    P.avg (fun s => U.jump f s ⬝ᵥ U.jump g s) = -2 * (g ⬝ᵥ U.drift f) := by
  have eq : P.avg (fun s => U.jump f s ⬝ᵥ U.jump g s) =
      P.avg (fun s => - (g ⬝ᵥ U.jump f s) - g ⬝ᵥ U.jump f s⁻¹) :=
    P.congr fun s hs => U.jump_dot f g (inv _ hs)
  rw [eq, P.sub, P.neg, sym (fun x => g ⬝ᵥ U.jump f x), ← P.dot_mean, drift]
  ring

theorem compare (cp : 0 < c) (sym : P.Symm) (f g : ι → ℝ)
    (inv : ∀ s ∈ P.dom, U.move s (U.move s⁻¹ f) = f) :
    U.objective v c f ≤ U.objective v c g + len (U.gradient v c f) ^ 2 := by
  let w := g - f
  have eq : g = f + w := by unfold w; abel
  have en : U.en g = U.en f + U.en w - 4 * (w ⬝ᵥ U.drift f) := by
    have e (x : G) : U.jump g x = U.jump f x + U.jump w x := by
      rw [eq]
      simpa using U.jump_add f w 1 x
    unfold Moves.en
    simp only [e, len_add_sq, P.add, P.mul, U.cross sym _ _ inv]
    ring
  have val : len (g - v) ^ 2 = len (f - v) ^ 2 + len w ^ 2 + 2 * (w ⬝ᵥ (f - v)) := by
    rw [show g - v = (f - v) + w by unfold w; abel, len_add_sq, dotProduct_comm]
  have dot : w ⬝ᵥ U.gradient v c f = w ⬝ᵥ (f - v) - 2 * c * (w ⬝ᵥ U.drift f) := by
    rw [gradient, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have n := sq_nonneg (len (w + U.gradient v c f))
  rw [len_add_sq, dot] at n
  unfold objective
  rw [val, en]
  linarith only [n, mul_nonneg cp.le (U.en_nonneg w)]

end BGT.Walks.Moves
