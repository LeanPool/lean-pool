/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.RotatingEnergy

/-! # Continuation from the initial energy link -/

@[expose] public section

namespace C19SchrodingerPoisson

/-- A one-step work bound may involve the energies of both adjacent links.
    If it is available whenever the old link is in the admissible range,
    a small timestep absorbs the new-link term. Induction then places
    every link in the range using only the initial energy and source
    budget. There is no premise that all links are already small. -/
theorem slow_time_energy_bootstrap (E : ℕ → ℝ) {δ c f T R : ℝ} {N : ℕ}
    (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hf : 0 ≤ f) (hsmall : c * δ ≤ 1 / 2)
    (hT : (N : ℝ) * δ ≤ T) (hinit : 0 ≤ E 0)
    (hbudget : (E 0 + 2 * f * T) * Real.exp (4 * c * T) ≤ R)
    (hwork : ∀ n < N, E n ≤ R →
      E (n + 1) - E n ≤ c * δ * (E n + E (n + 1)) + δ * f) :
    ∀ n ≤ N, E n ≤ (E 0 + 2 * f * ((n : ℝ) * δ)) * Real.exp (4 * c * ((n : ℝ) * δ)) ∧ E n ≤ R := by
  have ht (n : ℕ) (hn : n ≤ N) : (n : ℝ) * δ ≤ T :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hδ).trans hT
  have hbudget_at (n : ℕ) (hn : n ≤ N) :
      (E 0 + 2 * f * ((n : ℝ) * δ)) * Real.exp (4 * c * ((n : ℝ) * δ)) ≤ R := by
    refine (mul_le_mul ?_ ?_ (Real.exp_nonneg _) (by
      have hT₀ : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg _) hδ).trans hT
      positivity)).trans hbudget
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ht n hn) (by positivity))
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht n hn) (by positivity))
  intro n
  induction n with
  | zero =>
    intro hn
    refine ⟨?_, ?_⟩
    · simp
    · simpa using hbudget_at 0 hn
  | succ n ih =>
    intro hn
    have hlt : n < N := by omega
    have hprev := ih hlt.le
    let a := c * δ
    have ha : 0 ≤ a := mul_nonneg hc hδ
    have hhalf : a ≤ 1 / 2 := hsmall
    have hr : 0 < 1 - a := by linarith only [hhalf]
    have hstep := hwork n hlt hprev.2
    change E (n + 1) - E n ≤ a * (E n + E (n + 1)) + δ * f at hstep
    let Xprev := max (E n) 0
    have hXprev : 0 ≤ Xprev := le_max_right _ _
    have hlinear : E (n + 1) ≤ (1 + 4 * a) * Xprev + 2 * δ * f := by
      apply le_of_mul_le_mul_left ?_ hr
      have h0 : (1 - a) * E (n + 1) ≤ (1 + a) * Xprev + δ * f := by
        have hmul := mul_le_mul_of_nonneg_left (le_max_left (E n) 0)
          (show 0 ≤ 1 + a by positivity)
        exact (show (1 - a) * E (n + 1) ≤ (1 + a) * E n + δ * f by linarith only [hstep]).trans
          (add_le_add hmul le_rfl)
      have hx := mul_nonneg (mul_nonneg (show 0 ≤ 2 * a by positivity)
        (show 0 ≤ 1 - 2 * a by linarith only [hhalf])) hXprev
      have hy := mul_nonneg (show 0 ≤ 1 - 2 * a by linarith only [hhalf]) (mul_nonneg hδ hf)
      exact h0.trans (by nlinarith only [hx, hy])
    have hrate : 1 + 4 * a ≤ Real.exp (4 * a) := by
      linarith only [Real.add_one_le_exp (4 * a)]
    let X := E 0 + 2 * f * ((n : ℝ) * δ)
    let Y := 4 * c * ((n : ℝ) * δ)
    have hX : 0 ≤ X := by dsimp [X]; positivity
    have hprev' : Xprev ≤ X * Real.exp Y :=
      max_le hprev.1 (mul_nonneg hX (Real.exp_nonneg _))
    have hY : 0 ≤ Y := by dsimp [Y]; positivity
    have heY : 1 ≤ Real.exp (Y + 4 * a) := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show 0 ≤ Y + 4 * a by positivity)
    have heq : 4 * c * ((↑(n + 1) : ℝ) * δ) = Y + 4 * a := by
      dsimp [Y, a]
      push_cast
      ring
    have hnext : E (n + 1) ≤ (E 0 + 2 * f * ((↑(n + 1) : ℝ) * δ)) * Real.exp (4 * c * ((↑(n + 1) :
      ℝ) * δ)) := by
      calc
        E (n + 1) ≤ (1 + 4 * a) * Xprev + 2 * δ * f := hlinear
        _ ≤ Real.exp (4 * a) * (X * Real.exp Y) + 2 * δ * f :=
          add_le_add (mul_le_mul hrate hprev' hXprev (Real.exp_nonneg _)) le_rfl
        _ = X * Real.exp (Y + 4 * a) + 2 * δ * f := by rw [Real.exp_add]; ring
        _ ≤ X * Real.exp (Y + 4 * a) + (2 * δ * f) * Real.exp (Y + 4 * a) := by
          exact add_le_add (le_refl _) (by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left heY (by positivity : 0 ≤ 2 * δ *
              f))
        _ = _ := by
          rw [heq]
          dsimp [X]
          push_cast
          ring
    exact ⟨hnext, hnext.trans (hbudget_at (n + 1) hn)⟩

end C19SchrodingerPoisson
