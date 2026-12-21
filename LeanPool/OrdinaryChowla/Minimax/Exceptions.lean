/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exception accounting for prime line comparisons

The denominator M counts all available primes, including those with
weight zero. Uniform residue probabilities are converted to actual
line lengths with a factor at most two. Taking a union over finitely
many manifolds costs the sum of the individual exceptional fractions.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators
namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise

variable {N M : ℕ} {P Q : Finset ℕ} {w : P → ℝ} {D : ℝ}

/-- Set of exceptional residues chosen separately for every prime. -/
abbrev Exceptions (P : Finset ℕ) := ∀ p : P, Finset (Fin p.val)

/-- Uniform primes and, conditionally on a prime, uniform residues. -/
def fraction (M : ℕ) (E : Exceptions P) : ℝ :=
  (∑ p : P, (E p).card / (p.val : ℝ)) / M

/-- Restrict a family of exceptional residues to a smaller set of primes. -/
def trim (h : P ⊆ Q) (E : Exceptions Q) : Exceptions P :=
  fun p => E ⟨p.val, h p.property⟩

theorem fraction_trim (M : ℕ) (h : P ⊆ Q) (E : Exceptions Q) :
    fraction M (trim h E) ≤ fraction M E := by
  let e : P → Q := fun p => ⟨p.val, h p.property⟩
  have hi : Function.Injective e := fun _ _ he => Subtype.ext (congrArg (fun p : Q => p.val) he)
  let F := fun p : Q => ((E p).card : ℝ) / p.val
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  change ∑ p : P, F (e p) ≤ ∑ p : Q, F p
  rw [← sum_image hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => by unfold F; positivity

/-- Take the union of the exceptional sets for each prime separately. -/
def union {ι : Type*} [Fintype ι] (E : ι → Exceptions P) : Exceptions P :=
  fun p => univ.biUnion fun i => E i p

theorem fraction_union {ι : Type*} [Fintype ι] (M : ℕ) (E : ι → Exceptions P) :
    fraction M (union E) ≤ ∑ i, fraction M (E i) := by
  unfold fraction
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [sum_comm (s := (univ : Finset ι))]
  refine sum_le_sum fun p _ => ?_
  rw [← sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (Nat.cast_nonneg _)

/-- Weighted probability of an exceptional pair under the actual line lengths. -/
def charge (N : ℕ) (w : P → ℝ) (E : Exceptions P) : ℝ :=
  ∑ p : P, w p * ∑ b ∈ E p, mass N b

theorem charge_le (hM : 0 < M) (hpN : ∀ p ∈ P, p ≤ N)
    (hw : ∀ p, 0 ≤ w p) (hcap : ∀ p, (M : ℝ) * w p ≤ D) (E : Exceptions P) :
    charge N w E ≤ 2 * D * fraction M E := by
  have hM' : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [charge, fraction, ← mul_div_assoc, mul_sum, sum_div]
  refine sum_le_sum fun p _ => ?_
  have hmass : ∑ b ∈ E p, mass N b ≤ (E p).card * (2 / (p.val : ℝ)) := by
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := E p) (fun b _ => mass_le (hpN _ p.property) b))
  have hwp : w p ≤ D / M := (le_div_iff₀ hM').mpr ((mul_comm _ _).trans_le (hcap p))
  exact (mul_le_mul hwp hmass (sum_nonneg fun _ _ => mass_nonneg _ _)
    ((hw p).trans hwp)).trans_eq (by ring)

variable {W : Waves} {v : ∀ _ : P, Block N} {g : Block N} {ε : ℝ}

theorem comparison (hp : ∀ p ∈ P, 0 < p) (hpN : ∀ p ∈ P, p ≤ N)
    (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    (hv : LocalRows W P N 1 v) (hg : ∀ i, ‖g i‖ ≤ 1)
    (hε : 0 ≤ ε) (E : Exceptions P)
    (he : ∀ p : P, ∀ b, b ∉ E p → Compare W b g ε) :
    ∃ a ∈ W.hull, (pair (mixture w v - front N a) g).re ≤ ε + charge N w E := by
  obtain ⟨a, ha, hA, hmax⟩ := support W g
  let A := (pair (front N a) g).re
  refine ⟨a, ha, ?_⟩
  have hh : (pair (mixture w v) g).re ≤ A + ε + charge N w E := by
    rw [mixture_re, charge]
    calc
      _ ≤ ∑ p : P, w p * (A + ε + ∑ b ∈ E p, mass N b) := by
        refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hw p)
        exact pair_prime (hp _ p.property) (hpN _ p.property)
          (hv p) hg hmax (add_nonneg hA hε) (E p) (he p)
      _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, hw1, one_mul]
  rw [pair_sub, Complex.sub_re]
  change (pair (mixture w v) g).re - A ≤ _
  linarith only [hh]

end Chowla.Minimax
