/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootVariation

/-! A covariance correction absorbs the scalar variance of an active
step. The bound is uniform over the positions of the testing vector. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Spectral Equiv Finset Real

theorem exp_pair {x y : ℝ} (p : |x| ≤ 1 / 2) (q : |y| ≤ 1 / 2) :
    (exp (x + y) - 1) + (exp (-x) - 1) ≤ y + 3 * x ^ 2 + 2 * y ^ 2 := by
  have a : |x + y| ≤ 1 := (abs_add_le _ _).trans (by linarith)
  have b : |-x| ≤ 1 := by rw [abs_neg]; linarith
  linarith only [(abs_le.mp (abs_exp_sub_one_sub_id_le a)).2,
    (abs_le.mp (abs_exp_sub_one_sub_id_le b)).2, sq_nonneg (x - y)]

theorem exp_single {y : ℝ} (q : |y| ≤ 1 / 2) :
    exp y - 1 ≤ y + 2 * y ^ 2 := by simpa using exp_pair (x := 0) (by norm_num) q

namespace System

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v w : ι → ℝ} {a b τ θ p : ℝ}
  (M : System v a b τ) (g : Perm ι) (z : ι → ℝ)

/-- The linear test with its quadratic correction under permutation. -/
def tilt (θ : ℝ) (w : ι → ℝ) : Test ι := fun h x =>
  θ * (w ⬝ᵥ x) + 4 * θ ^ 2 * τ * form (rot M.Q h) w

/-- The change in the quadratic part of the tilted test under a permutation. -/
def correction (θ : ℝ) (w : ι → ℝ) (s : Perm ι) :=
  4 * θ ^ 2 * τ * (form (rot M.Q s) w - form M.Q w)

omit [Fintype ι] [DecidableEq ι] in
theorem rot_mul (Q : Matrix ι ι ℝ) (x y : Perm ι) : rot Q (x * y) = rot (rot Q y) x := rfl

theorem tilt_active (θ : ℝ) (w : ι → ℝ) (s : Perm ι) :
    M.tilt θ w (g * s) (z + M.step g s) - M.tilt θ w g z =
    θ * ((shift g.symm *ᵥ w) ⬝ᵥ jump M.f s) + M.correction θ (shift g.symm *ᵥ w) s := by
  rw [tilt, tilt, correction, rot_mul, form_rot, form_rot M.Q g, dotProduct_add, step,
    dotProduct_comm w (shift g *ᵥ _), moved_adj, dotProduct_comm (jump _ _)]
  ring

theorem tilt_opposite (θ : ℝ) (w : ι → ℝ) (s : Perm ι) :
    M.tilt θ w g (z - M.step g s) - M.tilt θ w g z =
    -(θ * ((shift g.symm *ᵥ w) ⬝ᵥ jump M.f s)) := by
  rw [tilt, tilt, dotProduct_sub, step, dotProduct_comm w (shift g *ᵥ _), moved_adj,
    dotProduct_comm (jump _ _)]
  ring

theorem tilt_base (θ : ℝ) (w : ι → ℝ) (s : Perm ι) :
    M.tilt θ w (g * s) z - M.tilt θ w g z = M.correction θ (shift g.symm *ᵥ w) s := by
  rw [tilt, tilt, correction, rot_mul, form_rot, form_rot M.Q g]
  ring

theorem correction_small (tp : 0 ≤ τ) (bd : mass M.Q ≤ 1)
    (tiny : 16 * θ ^ 2 * τ ≤ 1) (hw : len w ≤ 1) (s : Perm ι) :
    |M.correction θ w s| ≤ 1 / 2 := by
  have m : mass M.Q ≤ (1 : ℝ) ^ 2 := by simpa using bd
  have b := abs_sub (form (rot M.Q s) w) (form M.Q w)
  rw [form_rot] at b
  have d := b.trans (add_le_add (form_unit zero_le_one m (by rw [moved_len]; exact hw))
    (form_unit zero_le_one m hw))
  rw [correction, form_rot, abs_mul, abs_of_nonneg (show 0 ≤ 4 * θ ^ 2 * τ by positivity)]
  exact (mul_le_mul_of_nonneg_left d (by positivity)).trans (by linarith)

theorem correction_sq (θ : ℝ) (hw : len w ≤ 1) (s : Perm ι) :
    2 * (M.correction θ w s) ^ 2 ≤ 32 * θ ^ 4 * τ ^ 2 * turn M.Q s := by
  rw [correction, mul_pow]
  linarith only [mul_le_mul_of_nonneg_left (turn_form M.Q s hw)
    (show 0 ≤ θ ^ 4 * τ ^ 2 by positivity)]

theorem correction_avg (θ : ℝ) (w : ι → ℝ) :
    a ^ 2 * M.R.avg (M.correction θ w) + b ^ 2 * M.S.avg (M.correction θ w) =
    4 * θ ^ 2 * (form M.Q w - a ^ 2 * M.R.avg (fun s => (w ⬝ᵥ jump M.f s) ^ 2)) := by
  unfold correction
  rw [Law.mul, Law.mul]
  linarith only [congrArg (fun y : ℝ => 4 * θ ^ 2 * y) (M.field_form w)]

/-- The exponential ratio to the fixed reference test value. -/
def ratio (F : Test ι) : Test ι := fun h x => exp (F h x - F g z)

theorem lap_tilt_raw (tp : 0 ≤ τ) (hp : 0 ≤ θ) (bd : mass M.Q ≤ 1)
    (tiny : 16 * θ ^ 2 * τ ≤ 1) (short : ∀ s ∈ M.R.dom, θ * len (jump M.f s) ≤ 1 / 2)
    (hw : len w ≤ 1) :
    M.lap g z (ratio g z (M.tilt θ w)) ≤
      4 * θ ^ 2 * form (rot M.Q g) w + 32 * θ ^ 4 * τ ^ 2 * M.leak := by
  let u := shift g.symm *ᵥ w
  have hu : len u ≤ 1 := (moved_len _ _).le.trans hw
  let c := M.correction θ u
  let r := ratio g z (M.tilt θ w)
  have one : r g z = 1 := by simp [r, ratio]
  have active (s) (hs : s ∈ M.R.dom) :
      r (g * s) (z + M.step g s) - r g z + (r g (z - M.step g s) - r g z) ≤
        c s + (3 * θ ^ 2) * (u ⬝ᵥ jump M.f s) ^ 2 + (32 * θ ^ 4 * τ ^ 2) * turn M.Q s := by
    have d : |θ * (u ⬝ᵥ jump M.f s)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hp]
      exact (mul_le_mul_of_nonneg_left ((dot_le _ _).trans
        (mul_le_of_le_one_left (len_nn _) hu)) hp).trans (short s hs)
    rw [one]
    unfold r ratio
    rw [M.tilt_active, M.tilt_opposite]
    refine (exp_pair d (M.correction_small tp bd tiny hu s)).trans ?_
    rw [mul_pow, mul_assoc 3]
    exact add_le_add le_rfl (M.correction_sq θ hu s)
  have base (t) (_ : t ∈ M.S.dom) :
      r (g * t) z - r g z ≤ c t + (32 * θ ^ 4 * τ ^ 2) * turn M.Q t := by
    rw [one]
    unfold r ratio
    rw [M.tilt_base]
    exact (exp_single (M.correction_small tp bd tiny hu t)).trans
      (add_le_add le_rfl (M.correction_sq θ hu t))
  apply (add_le_add (mul_le_mul_of_nonneg_left (M.R.mono active) (sq_nonneg a))
    (mul_le_mul_of_nonneg_left (M.S.mono base) (sq_nonneg b))).trans
  simp only [Law.add, Law.mul, form_rot, leak]
  have nn := M.R.ge (f := fun s => (u ⬝ᵥ jump M.f s) ^ 2) (fun _ _ => sq_nonneg _)
  change _ ≤ 4 * θ ^ 2 * form M.Q u + _
  unfold c
  linarith only [M.correction_avg θ u, mul_nonneg (mul_nonneg (sq_nonneg θ) (sq_nonneg a)) nn]

theorem lap_tilt (tp : 0 ≤ τ) (hp : 0 ≤ θ) (pp : 0 ≤ p) (p1 : p ≤ 1)
    (bd : mass M.Q ≤ p ^ 2) (hit : M.hit ≤ 1)
    (tiny : 16 * θ ^ 2 * τ ≤ 1) (short : ∀ s ∈ M.R.dom, θ * len (jump M.f s) ≤ 1 / 2)
    (hw : len w ≤ 1) :
    M.lap g z (ratio g z (M.tilt θ w)) ≤ 4 * θ ^ 2 * p + 64 * θ ^ 4 * τ := by
  have m : mass M.Q ≤ 1 := bd.trans (by nlinarith)
  apply (M.lap_tilt_raw g z tp hp m tiny short hw).trans
  rw [form_rot]
  have e : τ * M.leak ≤ 2 := by
    have n : 0 ≤ mass M.Q := by unfold mass; positivity
    linarith only [n, M.identity, hit]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (form_unit pp bd (by rw [moved_len]; exact hw))) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ θ ^ 4 * τ by positivity)]

end System
end BGT.Root
