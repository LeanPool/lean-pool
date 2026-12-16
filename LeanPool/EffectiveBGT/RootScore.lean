/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootEnergy

/-! The covariance reward pays for both commutator penalties. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Spectral Equiv Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → ℝ} {a b τ ε : ℝ}

/-- The uniform objective is bounded simultaneously on both alphabets. -/
def Feasible (v : ι → ℝ) (a b : ℝ) (H T : Finset (Perm ι)) (f : ι → ℝ) (c : ℝ) : Prop :=
  ∀ s ∈ H, ∀ t ∈ T,
    len (f - v) ^ 2 + a ^ 2 * len (jump f s) ^ 2 + b ^ 2 * len (jump f t) ^ 2 ≤ c

namespace System
variable (M : System v a b τ) {s t : Perm ι}

theorem feasible_avg {m : ι → ℝ} {c : ℝ} (h : Feasible v a b M.R.dom M.S.dom m c) :
    len (m - v) ^ 2 + energy a M.R m + energy b M.S m ≤ c := by
  have p := M.R.le (f := fun s => M.S.avg fun t =>
    len (m - v) ^ 2 + a ^ 2 * len (jump m s) ^ 2 + b ^ 2 * len (jump m t) ^ 2)
    fun s hs => M.S.le (h s hs)
  simpa only [Law.add, Law.const, Law.mul, energy] using p

theorem feasible_energy {m : ι → ℝ} {c : ℝ}
    (h : Feasible v a b M.R.dom M.S.dom m c) : M.J ≤ c :=
  (M.minimize m).trans (M.feasible_avg h)

theorem joint : M.R.avg (activeScore a τ M.f M.Q) + M.S.avg (baseScore b τ M.f M.Q) ≤
    M.E + M.F - M.hit / 8 := by
  have e := M.identity
  have p : 0 ≤ mass M.Q := by unfold mass; positivity
  unfold activeScore baseScore E F energy
  simp only [Law.mul, Law.add, Law.sub, Law.div]
  unfold hit leak at *
  linarith only [e, p]

theorem active_avg (tp : 0 ≤ τ) : M.R.avg (activeScore a τ M.f M.Q) ≤ M.E := by
  have d : M.F ≤ M.S.avg (baseScore b τ M.f M.Q) := by
    unfold F energy baseScore
    rw [M.S.mul]
    exact mul_le_mul_of_nonneg_left (M.S.mono fun _ _ =>
      le_add_of_nonneg_right (div_nonneg (mul_nonneg tp (turn_nn _ _)) (by norm_num))) (sq_nonneg _)
  linarith only [M.joint, M.hit_nn tp, d]

theorem joint_point (bal : M.Balanced ε) (hs : s ∈ M.R.dom) (ht : t ∈ M.S.dom) :
    len (M.f - v) ^ 2 + pairScore (activeScore a τ M.f M.Q) s +
      pairScore (baseScore b τ M.f M.Q) t ≤ M.J - M.hit / 8 + 2 * ε := by
  unfold J
  linarith only [M.joint, bal.1 s hs, bal.2 t ht]

theorem score_active (tp : 0 ≤ τ) (small : M.E ≤ 1) (s : Perm ι) :
    a ^ 2 * len (jump M.f s) ^ 2 / 2 + τ * a ^ 2 * turn M.Q s / 32 ≤
      pairScore (activeScore a τ M.f M.Q) s := by
  have bd := M.mass_le_one tp small
  have l (y) : form M.Q (jump M.f y) ≤ len (jump M.f y) ^ 2 := by
    simpa using (le_abs_self _).trans (form_bound (by norm_num : (0 : ℝ) ≤ 1)
      (by simpa using bd : mass M.Q ≤ (1 : ℝ) ^ 2) (jump M.f y))
  have p := l s⁻¹
  rw [jump_inv] at p
  rw [pairScore, activeScore, activeScore, jump_inv]
  linarith only [mul_le_mul_of_nonneg_left (l s) (sq_nonneg a),
    mul_le_mul_of_nonneg_left p (sq_nonneg a),
    mul_nonneg (sq_nonneg a) (sq_nonneg (len (jump M.f s))),
    mul_nonneg (mul_nonneg tp (sq_nonneg a)) (turn_nn M.Q s⁻¹)]

theorem score_base (tp : 0 ≤ τ) (t : Perm ι) :
    b ^ 2 * len (jump M.f t) ^ 2 + τ * b ^ 2 * turn M.Q t / 32 ≤ pairScore (baseScore b τ M.f M.Q)
        t := by
  rw [pairScore, baseScore, baseScore, jump_inv]
  linarith only [mul_nonneg (mul_nonneg tp (sq_nonneg b)) (turn_nn M.Q t⁻¹)]

theorem turn_nn_scaled (tp : 0 ≤ τ) (t : Perm ι) (d : ℝ) :
    0 ≤ τ * d ^ 2 * turn M.Q t / 32 :=
  div_nonneg (mul_nonneg (mul_nonneg tp (sq_nonneg _)) (turn_nn _ _)) (by norm_num)

theorem base_lower (tp : 0 ≤ τ) (t : Perm ι) :
    b ^ 2 * len (jump M.f t) ^ 2 ≤ pairScore (baseScore b τ M.f M.Q) t :=
  le_trans (le_add_of_nonneg_right (M.turn_nn_scaled tp t b)) (M.score_base tp t)

theorem energy_small (j : M.J ≤ 1) : M.E ≤ 1 := by
  unfold J at j
  linarith only [sq_nonneg (len (M.f - v)), M.fp, j]

theorem pair_bounds (bal : M.Balanced ε) (tp : 0 ≤ τ) (j : M.J ≤ 1)
    (hs : s ∈ M.R.dom) (ht : t ∈ M.S.dom) :
    a ^ 2 * len (jump M.f s) ^ 2 / 2 + τ * a ^ 2 * turn M.Q s / 32 +
      (b ^ 2 * len (jump M.f t) ^ 2 + τ * b ^ 2 * turn M.Q t / 32) ≤ M.J + 2 * ε := by
  linarith only [M.joint_point bal hs ht, M.score_active tp (M.energy_small j) s,
    M.score_base tp t, sq_nonneg (len (M.f - v)), M.hit_nn tp]

theorem uniform_active (bal : M.Balanced ε) (tp : 0 ≤ τ) (j : M.J ≤ 1) (hs : s ∈ M.R.dom) :
    a ^ 2 * len (jump M.f s) ^ 2 / 2 + τ * a ^ 2 * turn M.Q s / 32 ≤ M.J + 2 * ε := by
  obtain ⟨t, ht⟩ := M.S.nonempty
  linarith only [M.pair_bounds bal tp j hs ht, M.turn_nn_scaled tp t b,
    mul_nonneg (sq_nonneg b) (sq_nonneg (len (jump M.f t)))]

theorem uniform_base (bal : M.Balanced ε) (tp : 0 ≤ τ) (j : M.J ≤ 1) (ht : t ∈ M.S.dom) :
    b ^ 2 * len (jump M.f t) ^ 2 + τ * b ^ 2 * turn M.Q t / 32 ≤ M.J + 2 * ε := by
  obtain ⟨s, hs⟩ := M.R.nonempty
  linarith only [M.pair_bounds bal tp j hs ht, M.turn_nn_scaled tp s a,
    mul_nonneg (sq_nonneg a) (sq_nonneg (len (jump M.f s)))]

theorem stop (bal : M.Balanced ε) (tp : 0 ≤ τ) (j : M.J ≤ 1) :
    Feasible v a b M.R.dom M.S.dom M.f (M.J + M.E + 3 * ε) := by
  intro s hs t ht
  linarith only [M.joint_point bal hs ht, M.score_active tp (M.energy_small j) s,
    M.turn_nn_scaled tp s a, M.base_lower tp t, M.active_avg tp, bal.1 s hs, M.hit_nn tp]

theorem improve (bal : M.Balanced ε) (tp : 0 ≤ τ) {H : Finset (Perm ι)}
    (sub : H ⊆ M.R.dom) {d : ℝ}
    (quiet : ∀ s ∈ H, a ^ 2 * form M.Q (jump M.f s) ≤ d) (inv : ∀ s ∈ H, s⁻¹ ∈ H) :
    Feasible v a b H M.S.dom M.f (M.J - M.hit / 8 + 2 * ε + d / 4) := by
  intro s hs t ht
  have p := M.joint_point bal (sub hs) ht
  rw [pairScore, activeScore, activeScore, jump_inv] at p
  linarith only [p, M.base_lower tp t, M.turn_nn_scaled tp s a, M.turn_nn_scaled tp s⁻¹ a,
    quiet _ hs, quiet _ (inv _ hs)]

end System
end BGT.Root
