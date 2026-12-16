/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootExponential

/-! A logarithmic envelope over a finite set of directions. -/

@[expose] public noncomputable section
namespace BGT.Root.System
open Matrix Walks Spectral Equiv Finset Real

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {v w : ι → ℝ} {a b τ θ p : ℝ}
  (M : System v a b τ) (g : Perm ι) (z : ι → ℝ)

/-- The sum of exponentials of the indexed test functions. -/
def partition (I : Finset J) (F : J → Test ι) : Test ι := fun h y =>
  ∑ i ∈ I, exp (F i h y)

variable {I : Finset J} (F : J → Test ι)

omit [Fintype ι] [DecidableEq ι] in
theorem partition_pos (hI : I.Nonempty) : 0 < partition I F g z :=
  sum_pos (fun _ _ => exp_pos _) hI

omit [Fintype ι] [DecidableEq ι] in
theorem tangent (hI : I.Nonempty) (h : Perm ι) (x : ι → ℝ) :
    log (partition I F h x) - log (partition I F g z) ≤
      (partition I F g z)⁻¹ * partition I F h x - (partition I F g z)⁻¹ * partition I F g z := by
  have p := partition_pos g z F hI
  have q := partition_pos h x F hI
  rw [← log_div q.ne' p.ne', inv_mul_cancel₀ p.ne', ← div_eq_inv_mul]
  exact log_le_sub_one_of_pos (div_pos q p)

theorem lap_log_le (hI : I.Nonempty) :
    M.lap g z (fun h x => log (partition I F h x)) ≤
      (partition I F g z)⁻¹ * M.lap g z (partition I F) := by
  rw [← M.lap_mul]
  exact M.lap_le _ _ (fun _ _ => add_le_add (tangent _ _ _ hI _ _) (tangent _ _ _ hI _ _))
    (fun _ _ => tangent _ _ _ hI _ _)

theorem lap_log (hI : I.Nonempty) {c : ℝ}
    (bnd : ∀ i ∈ I, M.lap g z (ratio g z (F i)) ≤ c) :
    M.lap g z (fun h x => log (partition I F h x)) ≤ c := by
  have e : partition I F = (fun h x => ∑ i ∈ I, exp (F i g z) * ratio g z (F i) h x) := by
    funext h x
    unfold partition
    apply sum_congr rfl
    intro i _
    rw [ratio, ← exp_add, add_sub_cancel]
  apply (M.lap_log_le g z F hI).trans
  rw [inv_mul_le_iff₀ (partition_pos g z F hI)]
  conv_lhs => rw [e, M.lap_sum]
  conv_rhs => rw [partition, sum_mul]
  apply sum_le_sum
  intro i hi
  rw [M.lap_mul]
  exact mul_le_mul_of_nonneg_left (bnd _ hi) (exp_pos _).le

/-- The normalized log-sum-exp of the tilted tests. -/
def envelope (θ : ℝ) (W : Finset (ι → ℝ)) : Test ι :=
  fun h x => θ⁻¹ * log (partition W (M.tilt θ) h x)

variable {W : Finset (ι → ℝ)}

theorem envelope_change (ne : W.Nonempty) (unit : ∀ w ∈ W, len w ≤ 1)
    (tp : 0 ≤ τ) (hp : 0 < θ) (pp : 0 ≤ p) (p1 : p ≤ 1)
    (bd : mass M.Q ≤ p ^ 2) (hit : M.hit ≤ 1)
    (tiny : 16 * θ ^ 2 * τ ≤ 1) (short : ∀ s ∈ M.R.dom, θ * len (jump M.f s) ≤ 1 / 2) :
    M.lap g z (M.envelope θ W) ≤ 4 * θ * p + 64 * θ ^ 3 * τ := by
  unfold envelope
  rw [M.lap_mul]
  have e := M.lap_log g z (M.tilt θ) ne (fun w hw =>
    M.lap_tilt g z tp hp.le pp p1 bd hit tiny short (unit w hw))
  exact (mul_le_mul_of_nonneg_left e (by positivity)).trans_eq (by field_simp)

theorem envelope_start (ne : W.Nonempty) (unit : ∀ w ∈ W, len w ≤ 1)
    (tp : 0 ≤ τ) (hp : 0 < θ) (bd : mass M.Q ≤ 1) :
    M.envelope θ W 1 0 ≤ θ⁻¹ * log W.card + 4 * θ * τ := by
  have wp := card_pos.mpr ne
  have bound : partition W (M.tilt θ) 1 0 ≤ W.card * exp (4 * θ ^ 2 * τ) := by
    apply le_trans (b := ∑ _ ∈ W, exp (4 * θ ^ 2 * τ))
    · apply sum_le_sum
      intro w hw
      rw [tilt, dotProduct_zero, mul_zero, zero_add, form_rot, exp_le_exp]
      apply mul_le_of_le_one_right (by positivity)
      exact (le_abs_self _).trans (form_unit zero_le_one (by simpa using bd)
        ((moved_len _ _).le.trans (unit _ hw)))
    rw [sum_const, nsmul_eq_mul]
  have le := log_le_log (partition_pos _ _ _ ne) bound
  rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at le
  apply (mul_le_mul_of_nonneg_left le (inv_pos.mpr hp).le).trans
  rw [mul_add]
  exact add_le_add le_rfl (by field_simp; exact le_rfl)

theorem envelope_lower (tp : 0 ≤ τ) (hp : 0 < θ) (bd : mass M.Q ≤ 1)
    (hw : w ∈ W) (unit : len w ≤ 1) :
    w ⬝ᵥ z - 4 * θ * τ ≤ M.envelope θ W g z := by
  have m : exp (M.tilt θ w g z) ≤ partition W (M.tilt θ) g z :=
    single_le_sum (f := fun u => exp (M.tilt θ u g z)) (fun _ _ => (exp_pos _).le) hw
  have e := log_le_log (exp_pos _) m
  rw [log_exp, tilt, form_rot] at e
  have d := (abs_le.mp (form_unit zero_le_one (by simpa using bd : mass M.Q ≤ (1 : ℝ) ^ 2)
    ((moved_len g.symm w).le.trans unit))).1
  rw [envelope, le_inv_mul_iff₀ hp]
  linarith only [e, mul_le_mul_of_nonneg_left d (show 0 ≤ θ ^ 2 * τ by positivity)]

theorem envelope_cont (θ : ℝ) (ne : W.Nonempty) :
    Continuous (fun x => M.envelope θ W g x) := by
  apply continuous_const.mul
  refine Continuous.log ?_ (fun _ => (partition_pos _ _ _ ne).ne')
  apply continuous_finsetSum
  intro w _
  apply Real.continuous_exp.comp
  unfold tilt dotProduct
  exact (continuous_const.mul (continuous_finsetSum _
    (fun i _ => continuous_const.mul (continuous_apply i)))).add continuous_const

end BGT.Root.System
