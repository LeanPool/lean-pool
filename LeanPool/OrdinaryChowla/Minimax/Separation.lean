/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sparse separation by projected updates

Every failed approximation supplies one new witness. After m updates,
comparison with any fixed global word gives a regret bound with initial
cost one. Taking m at least 4/τ² gives a uniform separating margin τ/2.
This produces an actual finite mixture in the original witness class.
-/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Chowla.Minimax
open Levels Entropy Entropy.Row

variable {N m : ℕ} {W : Waves} {C : Block N} {T : Set (Block N)} {τ : ℝ}

/-- Pointwise average with respect to the uniform law on the indexing set. -/
def blend (f : Fin m → Block N) : Block N :=
  fun n => cav (uniformLaw _) fun i => f i n

theorem blend_bound (hm : 0 < m) {f : Fin m → Block N}
    (hf : ∀ i n, ‖f i n‖ ≤ 1) (n : Fin N) : ‖blend f n‖ ≤ 1 := by
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact norm_cav_le uniformLaw_nonneg (sum_uniformLaw _) fun i => hf i n

theorem blend_pair (f : Fin m → Block N) (x : Block N) :
    (pair x (blend f)).re = (∑ i, (pair x (f i)).re) / m := by
  unfold blend
  rw [pair_cav_right x (uniformLaw _) f]
  simp only [cav, uniformLaw, Fintype.card_fin, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← mul_sum]
  rw [div_eq_inv_mul]

private theorem update (C : Block N) {w : Block N} {c a : Word}
    (hw : energy w ≤ 1) (he : τ ≤ (pair (C - front N c) w).re) {s : ℝ} (hs : 0 < s) :
    energy (front N c + s • w - front N a) +
      2 * s * (τ - (pair (C - front N a) w).re) ≤ energy (front N c - front N a) + s ^ 2 := by
  rw [add_sub_right_comm, energy_step]
  have h := mul_le_mul_of_nonneg_left he hs.le
  simp only [pair_sub, Complex.sub_re] at h ⊢
  linarith only [h, mul_le_mul_of_nonneg_left hw (sq_nonneg s)]

private theorem accumulate (hN : 0 < N)
    (hT : ∀ w ∈ T, ∀ n, ‖w n‖ ≤ 1)
    (hsep : ∀ c ∈ W.hull, ∃ w ∈ T, τ ≤ (pair (C - front N c) w).re)
    {s : ℝ} (hs : 0 < s) (m : ℕ) :
    ∃ (f : Fin m → Block N) (c : Word), (∀ i, f i ∈ T) ∧ c ∈ W.hull ∧
      ∀ a ∈ W.hull,
        energy (front N c - front N a) +
          2 * s * (m * τ - ∑ i, (pair (C - front N a) (f i)).re) ≤ 1 + m * s ^ 2 := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0, 0, fun i => Fin.elim0 i, W.hull_zero, ?_⟩
    intro a ha
    have h : front N (0 : Word) = 0 := rfl
    rw [energy_comm, h, sub_zero]
    simpa using (energy_bound hN (x := front N a) fun i => Waves.hull_bound ha i.val)
  | succ m ih =>
    obtain ⟨f, c, hf, hc, hreg⟩ := ih
    obtain ⟨w, hw, he⟩ := hsep c hc
    obtain ⟨c', hc', hproj⟩ := project W (front N c + s • w)
    refine ⟨Fin.cons (α := fun _ => Block N) w f, c', ?_, hc', ?_⟩
    · intro i
      exact Fin.cases hw hf i
    intro a ha
    have h := update C (a := a) (energy_bound hN (hT w hw)) he hs
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Nat.cast_succ]
    linarith only [hreg a ha, hproj a ha, h]

/-- A uniform mixture of m original witnesses, repeated witnesses allowed. -/
theorem separate (hN : 0 < N) (hτ : 0 < τ) (hm : 4 ≤ (m : ℝ) * τ ^ 2)
    (hT : ∀ w ∈ T, ∀ n, ‖w n‖ ≤ 1)
    (hsep : ∀ c ∈ W.hull, ∃ w ∈ T, τ ≤ (pair (C - front N c) w).re) :
    ∃ f : Fin m → Block N, (∀ i, f i ∈ T) ∧
      ∀ a ∈ W.hull, τ / 2 ≤ (pair (C - front N a) (blend f)).re := by
  have hm' : (0 : ℝ) < m := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hm)
    (sq_nonneg _)
  obtain ⟨f, c, hf, _, hr⟩ := accumulate hN hT hsep (show 0 < τ / 2 by positivity) m
  refine ⟨f, hf, ?_⟩
  intro a ha
  rw [blend_pair, le_div_iff₀ hm']
  apply le_of_mul_le_mul_left _ hτ
  linarith only [hr a ha, hm, energy_nonneg (front N c - front N a)]

end Chowla.Minimax
