/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Combine.Transfer
public import LeanPool.OrdinaryChowla.Prefix.Records
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-! # Combining all prefixes in a common prime band

Here Q is a clipping threshold and K an upper bound for the word lengths
before the final suffix. The available record budget pays for the exposure
at parameter Q⁻². The comparison with the lower word uses tolerance ε/32.
-/

@[expose] public section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine
open Law

variable {P K F : ℕ} {B Q t ε : ℝ} {Y : Obs} {u : Cut}

/-- Uniform bound on the two costs of choosing the common row. -/
def charge (P : ℕ) (B Q : ℝ) : ℝ :=
  (10 + 256 * B ^ 2 * (1 + (P : ℝ) / (primes P).card)) / Q

theorem penalty_le {D : ℕ} (hs : (primes P).Nonempty)
    (hQ : 2 ≤ Q) (hQK : Q ^ 2 ≤ K) (hD : 0 < D)
    (hL : 4 * (K : ℝ) ^ 3 * Real.log D ≤ (primes P).card) (B : ℝ) :
    penalty P D B Q (1 / Q ^ 2) ≤ charge P B Q := by
  have hQ₀ : 0 < Q := by linarith
  have hK : 1 ≤ (K : ℝ) := by nlinarith
  have hM : (0 : ℝ) < (primes P).card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hlog : 0 ≤ Real.log D :=
    Real.log_nonneg (by exact_mod_cast hD)
  have hpow : Q ^ 4 ≤ 4 * (K : ℝ) ^ 3 := by
    have h := pow_le_pow_left₀ (sq_nonneg Q) hQK 2
    linarith only [h, mul_le_mul_of_nonneg_right hK (sq_nonneg (K : ℝ)), sq_nonneg (K : ℝ)]
  have hbound := (mul_le_mul_of_nonneg_right hpow hlog).trans hL
  have hp : price (primes P).card D (1 / Q ^ 2) ≤ 10 / Q ^ 2 := by
    unfold price
    field_simp
    linarith only [hbound]
  unfold penalty charge tailCost
  exact (add_le_add (mul_le_mul_of_nonneg_left hp hQ₀.le) le_rfl).trans_eq (by field_simp; ring)

variable {β : Type*} {ι : β → Type*} [Fintype β] [∀ b, Fintype (ι b)]
  {A : Prefix.Family β ι P} {σ : β → Type*}

/-- A record selector and its readout for each prefix. The prime band,
the fit, and the law are common to every prefix. -/
structure Records (A : Prefix.Family β ι P) (B : ℝ) (σ : β → Type*) where
  /-- Row selected at a given scale and starting point for each block. -/
  pick : ∀ b, ℕ → ℕ → σ b
  /-- Entries of each row indexed by the prime and the position in the block. -/
  row : ∀ b, σ b → ℕ → Fin (P * A.H b) → ℝ
  decodes : ∀ b, Decodes P (A.H b) B (A.W b) (pick b) (row b)

namespace Records

/-- Weighted mean of the block losses before combining rows. -/
def meanBefore (R : Records A B σ) (u : Cut) (Y : Obs) : ℝ :=
  ∑ b, A.q b * before u (A.T b) P (A.H b) (A.W b) (R.pick b) (R.row b) Y

variable [∀ b, Fintype (σ b)] {R : Records A B σ}

/-- Uniform estimates for each candidate suffix, before making the choice. -/
structure Inputs (R : Records A B σ) (u : Cut) (ε : ℝ) (K F : ℕ) (Q t : ℝ) (Y : Obs) : Prop where
  mass : A.Mass ε
  band_pos : 0 < P
  length_pos : 9 ≤ K
  length : ∀ b, A.H b ≤ K
  bins : Fintype.card β ≤ K
  period : A.M ≤ (3 * K).factorial
  band_log : Real.log P ≤ K
  band_card : 4 * (K : ℝ) ^ 4 ≤ (primes P).card
  records : ∀ b, 4 * (K : ℝ) ^ 3 * Real.log (Fintype.card (σ b)) ≤ (primes P).card
  invariant : ∀ b, ∀ p ∈ primes P, ∀ n, A.W b (p * n) = A.W b n
  fit : Fit u F Y (t ^ 2)
  time : ∀ b, A.T b * P * 32 ≤ F
  tol : 0 ≤ t
  precise : (A.M : ℝ) * t ≤ ε
  threshold : 2 ≤ Q
  scale : Q ^ 2 ≤ K
  cap : 4 * B ≤ Q
  fit_error : B * t ^ 2 ≤ ε ^ 2 / 8192
  exposure_error : charge P B Q ≤ ε ^ 2 / 8192

/-- At the chosen suffix the row fitting error is small on average over all prefixes. -/
structure Ready (R : Records A B σ) (u : Cut) (ε : ℝ) (K F : ℕ) (Q t : ℝ) (Y : Obs) : Prop
    extends R.Inputs u ε K F Q t Y where
  row_error : R.meanBefore u Y ≤ ε ^ 2 / 8192

/-- Combining each prefix separately loses no factor equal to the number
of prefixes. All tolerances are fixed before averaging. -/
theorem Ready.estimates (h : R.Ready u ε K F Q t Y) (hε : 0 < ε) :
    ∃ (C : β → Obs) (D : ∀ b, Finset (Fin (P * A.H b) → ℝ)),
      A.Estimates u ε K F t Y C D := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (by have := h.length_pos; omega)
  have hs : (primes P).Nonempty :=
    card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) h.band_card))
  have hQ := h.threshold
  have hQ' : 0 < Q := by linarith
  have hθ : 1 / Q ^ 2 ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  let τ := ε / 32
  have hall (b : β) := (R.decodes b).lower h.band_pos (A.H_pos b) (A.T_pos b) hs h.fit
    (h.time b) (h.invariant b) (by simpa using A.W_mass_le h.mass u (16 * A.T b) b)
    hQ' h.cap (by positivity) hθ τ
  choose C D hC hD hcard hcost using hall
  have hbudget := A.budget_of_records h.band_pos h.length_pos h.length hD
    h.bins h.period h.band_log h.band_card (fun b => Fintype.card (σ b)) hcard h.records
  have htime (b : β) : 6 * A.T b ≤ F := by
    refine le_trans ?_ (h.time b)
    have := Nat.le_mul_of_pos_right (A.T b) h.band_pos
    omega
  refine ⟨C, D, h.mass, hbudget, h.fit, htime, h.tol, h.precise, hC, hD, ?_⟩
  have hc (b : β) : A.q b * (τ * lowCost u (A.T b) P (A.W b) Y (C b)) ≤
      A.q b * (16 * τ ^ 2 + 8 * before u (A.T b) P (A.H b) (A.W b) (R.pick b) (R.row b) Y +
        64 * charge P B Q + 4 * B * t ^ 2) := by
    have hd : 0 < Fintype.card (σ b) := Fintype.card_pos_iff.mpr ⟨R.pick b 0 0⟩
    refine mul_le_mul_of_nonneg_left ((hcost b).trans ?_) (A.q_nonneg b)
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (penalty_le hs hQ h.scale hd (h.records b) B) (by norm_num))) le_rfl
  have hsum : τ * A.cost u Y C ≤ 16 * τ ^ 2 + 8 * R.meanBefore u Y + 64 * charge P B Q + 4 * B *
    t ^ 2 := by
    have hq := sum_le_sum (s := univ) (fun b _ => hc b)
    simp only [mul_add, sum_add_distrib, ← sum_mul, A.q_sum, one_mul] at hq
    simp only [mul_left_comm (A.q _) τ, mul_left_comm (A.q _) (8 : ℝ), ← mul_sum] at hq
    exact hq
  have hτ : 0 < τ := by unfold τ; positivity
  apply le_of_mul_le_mul_left _ hτ
  unfold τ at hsum ⊢
  linarith only [hsum, h.fit_error, h.row_error, h.exposure_error, sq_nonneg ε]

end Records

end Chowla.Combine
