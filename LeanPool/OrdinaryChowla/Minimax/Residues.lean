/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Witness
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact disintegration into prime lines

The lengths here are those of the actual lines in the half-open interval.
This avoids an endpoint error when the prime does not divide the length.
-/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate BigOperators
namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise

variable {N p : ℕ} {P : Finset ℕ}

/-- Extend a finite block by zero beyond its last position. -/
def pad (x : Block N) : Word := fun n => if hn : n < N then x ⟨n, hn⟩ else 0

@[simp] theorem pad_apply (x : Block N) (i : Fin N) : pad x i.val = x i := by
  simp [pad]

/-- Number of indices below `N` in the residue class of `b` modulo `p`. -/
def length (N : ℕ) (b : Fin p) : ℕ := (N + (p - b.val - 1)) / p

lemma lt_length {b : Fin p} {i : ℕ} : i < length N b ↔ b.val + p * i < N := by
  have hp : 0 < p := Nat.zero_lt_of_lt b.isLt
  rw [length, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le hp, Nat.succ_mul, mul_comm i]
  omega

lemma length_pos (h : p ≤ N) (b : Fin p) : 0 < length N b := by
  rw [lt_length, mul_zero, add_zero]
  exact b.isLt.trans_le h

/-- Fraction of the block occupied by this residue class. -/
def mass (N : ℕ) (b : Fin p) : ℝ := length N b / (N : ℝ)

theorem mass_nonneg (N : ℕ) (b : Fin p) : 0 ≤ mass N b := by
  unfold mass
  positivity

theorem mass_le (hp : p ≤ N) (b : Fin p) : mass N b ≤ 2 / (p : ℝ) := by
  have hp' : 0 < p := Nat.zero_lt_of_lt b.isLt
  have hN : 0 < N := hp'.trans_le hp
  rw [mass, div_le_div_iff₀ (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hp')]
  have h : length N b * p ≤ 2 * N :=
    (Nat.div_mul_le_self _ _).trans (by omega)
  exact_mod_cast h

theorem sum_residues (hp : 0 < p) (N : ℕ) (F : ℕ → ℝ) :
    ∑ n ∈ range N, F n = ∑ b : Fin p, ∑ i ∈ range (length N b), F (b.val + p * i) := by
  let r (u : (_b : Fin p) × ℕ) := u.1.val + p * u.2
  rw [← sum_sigma univ (fun b : Fin p => range (length N b)) (fun u => F (r u))]
  refine sum_nbij' (fun n => ⟨⟨n%p, Nat.mod_lt n hp⟩, n / p⟩) r ?_ ?_ ?_ ?_ ?_
  · intro n hn
    refine mem_sigma.mpr ⟨mem_univ _, mem_range.mpr (lt_length.mpr ?_)⟩
    change n%p + p * (n / p) < N
    rwa [Nat.mod_add_div, ← mem_range]
  · rintro ⟨b, i⟩ h
    exact mem_range.mpr (lt_length.mp (mem_range.mp (mem_sigma.mp h).2))
  · intro n _
    exact Nat.mod_add_div _ _
  · rintro ⟨b, i⟩ _
    have h₁ : (b.val + p * i)%p = b.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
    have h₂ : (b.val + p * i) / p = i := by
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt b.isLt, zero_add]
    exact Sigma.ext (Fin.ext h₁) (heq_of_eq h₂)
  · intro n _
    change F n = F (n%p + p * (n / p))
    rw [Nat.mod_add_div]

theorem sum_mass (hp : 0 < p) (hN : 0 < N) : ∑ b : Fin p, mass N b = 1 := by
  have he := sum_residues hp N (fun _ => (1 : ℝ))
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at he
  simp only [mass, ← sum_div, ← he, div_self (show (N : ℝ) ≠ 0 by positivity)]

/-- Real pairing with a global test, in the local probability normalization. -/
def line (b : Fin p) (x : Word) (g : Block N) : ℝ :=
  𝔼 i ∈ range (length N b), (x i * conj (pad g (b.val + p * i))).re

theorem line_le_one (h : p ≤ N) (b : Fin p) {x : Word} {g : Block N}
    (hx : ∀ i, ‖x i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) : line b x g ≤ 1 := by
  refine expect_le (nonempty_range_iff.mpr (length_pos h b).ne') fun i hi => ?_
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, pad, dite_eq_left (lt_length.mp (mem_range.mp hi))]
  exact (mul_le_mul (hx i) (hg _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem pair_lines (hp : 0 < p) (v g : Block N) (x : Fin p → Word)
    (hx : ∀ b : Fin p, ∀ i : Fin N, i.val % p = b.val → v i = x b (i.val / p)) :
    (pair v g).re = ∑ b : Fin p, mass N b * line b (x b) g := by
  let F := fun n => (pad v n * conj (pad g n)).re
  have he : (pair v g).re = (∑ n ∈ range N, F n) / N := by
    rw [pair_re, ← Fin.sum_univ_eq_sum_range F N]
    simp only [avg, uniformLaw, Fintype.card_fin, F, pad_apply, inv_mul_eq_div, ← sum_div]
  rw [he, sum_residues hp, sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [mass, line, div_mul_eq_mul_div, ← card_mul_expect, card_range]
  congr 2
  refine expect_congr rfl fun i hi => ?_
  have hi' : b.val + p * i < N := lt_length.mp (mem_range.mp hi)
  have hx' := hx b ⟨_, hi'⟩ (by
    change (b.val + p * i)%p = b.val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt])
  change v ⟨_, hi'⟩ = x b ((b.val + p * i) / p) at hx'
  rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt b.isLt, zero_add] at hx'
  unfold F
  rw [pad, dite_eq_left hi', hx']

theorem mixture_re (w : P → ℝ) (v : ∀ _ : P, Block N) (g : Block N) :
    (pair (mixture w v) g).re = ∑ p, w p * (pair (v p) g).re := by
  unfold mixture
  rw [pair_cav_left w v g]
  simp only [cav, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

end Chowla.Minimax
