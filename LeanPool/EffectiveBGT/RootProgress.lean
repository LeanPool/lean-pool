/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootBudget

/-! A comparison with the previous speed and a uniform bound on the
jumps and commutators of the balanced minimizer. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Spectral Equiv Finset Gap

variable {ι : Type} [Fintype ι] [DecidableEq ι] {u : ℕ} {a b c τ ε : ℝ}
  {H K T : Finset (Perm ι)} {v f m : ι → ℝ} {Q : Matrix ι ι ℝ}

theorem Feasible.mono (h : Feasible v a b H T f c) {d : ℝ} (le : c ≤ d) :
    Feasible v a b H T f d := fun s hs t ht => (h s hs t ht).trans le

theorem Feasible.sub (h : Feasible v a b H T f c) (inc : K ⊆ H) :
    Feasible v a b K T f c := fun s hs => h s (inc hs)

theorem Feasible.double (h : Feasible v (a / 2) b H T f c) :
    Feasible v a b H T f (4 * c) := by
  intro s hs t ht
  linarith only [h _ hs _ ht, sq_nonneg (len (f - v)), mul_nonneg (sq_nonneg b)
    (sq_nonneg (len (jump f t)))]

theorem Tight.small (h : Tight f Q a τ H) {k : ℝ} (ak : k ≤ a)
    {s : Perm ι} (hs : s ∈ H) : k * len (jump f s) ≤ 1 :=
  (mul_le_mul_of_nonneg_right ak (len_nn _)).trans (h.bound _ hs)

theorem Tight.tenth (h : Tight f Q a τ H) (ak : 10 ≤ a)
    (s : Perm ι) (hs : s ∈ H) : len (jump f s) ≤ 1 / 10 := by
  linarith only [h.small ak hs]

namespace System
variable (M : System v a b τ)

theorem half (h : Feasible v (a / 2) b M.R.dom M.S.dom m c) :
    M.J ≤ c + 3 * M.E := by
  have p := M.R.le (f := fun s => M.S.avg fun t =>
    len (m - v) ^ 2 + (a / 2) ^ 2 * len (jump m s) ^ 2 + b ^ 2 * len (jump m t) ^ 2)
    fun s hs => M.S.le (h s hs)
  simp only [Law.add, Law.const, Law.mul] at p
  have e := M.compare m (by norm_num : (0 : ℝ) < 4)
  unfold energy at e
  linarith only [p, e]

theorem tight (bal : M.Balanced ε) (tp : 0 ≤ τ) (ep : 0 ≤ ε) (j : M.J + 2 * ε ≤ 1 / 2) :
    Tight M.f M.Q a τ M.R.dom ∧ Tight M.f M.Q b τ M.S.dom := by
  have cap : M.J ≤ 1 := by linarith only [j, ep]
  constructor
  · have active (s) (hs : s ∈ M.R.dom) := (M.uniform_active bal tp cap hs).trans j
    constructor
    · intro s hs
      apply le_of_sq_le_sq _ zero_le_one
      linarith only [active s hs, M.turn_nn_scaled tp s a]
    intro s hs
    linarith only [active s hs, mul_nonneg (sq_nonneg a) (sq_nonneg (len (jump M.f s)))]
  have base (t) (ht : t ∈ M.S.dom) := (M.uniform_base bal tp cap ht).trans j
  constructor
  · intro t ht
    apply le_of_sq_le_sq _ zero_le_one
    linarith only [base t ht, M.turn_nn_scaled tp t b]
  intro t ht
  linarith only [base t ht, mul_nonneg (sq_nonneg b) (sq_nonneg (len (jump M.f t)))]

theorem norm_le (unit : len v = 1) (j : M.J ≤ 1) : len M.f ≤ 2 := by
  unfold J at j
  have h : len (M.f - v) ≤ 1 := le_of_sq_le_sq (by linarith only [j, M.ep, M.fp]) zero_le_one
  linarith only [h, len_diff M.f v, unit]

variable (L : System v a ((u : ℝ) ^ 1700) (ρ u ^ 500))

theorem reached (h : Size u) (ab : (u : ℝ) ^ 1700 ≤ a)
    (N : Net v L.R.dom L.S.dom (ρ u ^ 20) ((u : ℝ) ^ 100))
    (bal : L.Balanced (ρ u ^ 315)) (j : L.J ≤ 8 * ρ u ^ 10)
    (prev : Feasible v (a / 2) ((u : ℝ) ^ 1700) L.R.dom L.S.dom m c)
    (low : L.hit ≤ (ρ u ^ 155) ^ 2) :
    Feasible v a ((u : ℝ) ^ 1700) L.R.dom L.S.dom L.f (c + ρ u ^ 11) := by
  have rp := h.rp
  have up := h.up
  have small : L.J + 2 * ρ u ^ 315 ≤ 1 / 2 := (add_le_add j le_rfl).trans h.cheap
  obtain ⟨act, base⟩ := L.tight bal (by positivity) (by positivity) small
  have cap : L.J ≤ 1 := by linarith only [small, pow_nonneg rp.le 315]
  have short (s) (hs : s ∈ L.R.dom) : (u : ℝ) ^ 125 * len (jump L.f s) ≤ 1 / 2 := by
    linarith only [act.small (h.slower.trans ab) hs]
  have e := L.signal N rp h.small j (by positivity) (pow_pos up 125) (by positivity)
    (pow_le_one₀ rp.le h.rn) h.tiny_tilt h.net_cost h.rate
    (act.tenth (h.slow.trans ab)) (base.tenth h.slow) short low
  apply (L.stop bal (by positivity) cap).mono
  linarith only [L.half prev, e, h.tiny (by decide : 11 < 14), h.mono (by decide : 14 ≤ 315),
    pow_nonneg rp.le 14]

end System
end BGT.Root
