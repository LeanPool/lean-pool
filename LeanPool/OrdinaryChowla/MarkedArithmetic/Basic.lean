/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Levels.Marks
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Marked Arithmetic Basic -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Chowla.Levels
variable {ι κ : Type}

/-- Each slot has its own finite set of primes. Choices are fully independent,
including two slots from the same band. -/
abbrev Tuple (A : ι → Finset ℕ) := (i : ι) → ↥(A i)

/-- Modulus formed by multiplying the selected primes with multiplicity. -/
def modulus [Fintype ι] {A : ι → Finset ℕ} (v : Tuple A) :=
  ∏ i, (v i : ℕ)

/-- Set of distinct primes occurring in the selection. -/
def primes [Fintype ι] {A : ι → Finset ℕ} (v : Tuple A) :=
  univ.image (fun i => (v i : ℕ))

/-- Product of the reciprocal masses of the prime bands. -/
def combined [Fintype ι] (A : ι → Finset ℕ) : ℝ :=
  ∏ i, Band.mass (A i)

/-- Count of tuples whose product divides `n`, normalized by their combined mass. -/
def ρ [Fintype ι] [DecidableEq ι] (A : ι → Finset ℕ) (n : ℤ) : ℝ :=
  (combined A)⁻¹ * ∑ v : Tuple A, if (modulus v : ℤ) ∣ n then (1 : ℝ) else 0

/-- Uniform slot bounds. P is a lower bound for prime sizes, U bounds
the reciprocal sums from above, H bounds their inverses and N bounds
the number of labels in one slot. -/
structure Data (A : ι → Finset ℕ) (P U H N : ℝ) : Prop where
  prime : ∀ i p, p ∈ A i → p.Prime
  minimum : ∀ i p, p ∈ A i → P ≤ p
  massPos : ∀ i, 0 < Band.mass (A i)
  massLe : ∀ i, Band.mass (A i) ≤ U
  invLe : ∀ i, (Band.mass (A i))⁻¹ ≤ H
  count : ∀ i, ((A i).card : ℝ) ≤ N
  ppos : 1 ≤ P
  upos : 0 ≤ U
  hpos : 1 ≤ H
  npos : 1 ≤ N

variable [Fintype ι] {A : ι → Finset ℕ} {P U H N : ℝ}

lemma Data.mod_pos (h : Data A P U H N) (v : Tuple A) : 0 < modulus v :=
  prod_pos fun i _ => (h.prime i _ (v i).property).pos

lemma Data.mem (h : Data A P U H N) (v : Tuple A) {p : ℕ} (hp : p ∈ primes v) :
    p.Prime ∧ P ≤ p := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
  exact ⟨h.prime _ _ (v i).property, h.minimum _ _ (v i).property⟩

lemma Data.combined_pos (h : Data A P U H N) : 0 < combined A :=
  prod_pos fun i _ => h.massPos i

lemma Data.combined_inv_le (h : Data A P U H N) :
    (combined A)⁻¹ ≤ H ^ Fintype.card ι := by
  unfold combined
  rw [← prod_inv_distrib]
  simpa using prod_le_prod₀ (s:=univ) (f:=fun i => (Band.mass (A i))⁻¹) (g:=fun _ => H)
    (fun i _ => inv_nonneg.mpr (h.massPos i).le) (fun i _ => h.invLe i)

variable [DecidableEq ι]

lemma ρ_nonneg (A : ι → Finset ℕ) (n : ℤ) : 0 ≤ ρ A n := by
  have h : 0 ≤ combined A := prod_nonneg (fun i _ => sum_nonneg fun p _ => by positivity)
  exact mul_nonneg (inv_nonneg.mpr h) (sum_nonneg fun _ _ => by split <;> simp)

lemma sum_reciprocal (A : ι → Finset ℕ) :
    (∑ v : Tuple A, (modulus v : ℝ)⁻¹) = combined A := by
  have he (i : ι) : Band.mass (A i) = ∑ p : ↥(A i), ((p : ℕ) : ℝ)⁻¹ := by
    rw [Band.mass, ← sum_attach, attach_eq_univ]
    simp only [one_div]
  simp only [combined, he, modulus, Nat.cast_prod, ← prod_inv_distrib]
  rw [Fintype.prod_sum]

lemma Data.tuple_count (h : Data A P U H N) :
    (Fintype.card (Tuple A) : ℝ) ≤ N ^ Fintype.card ι := by
  rw [Fintype.card_pi, Nat.cast_prod]
  simpa using prod_le_prod₀ (s:=univ) (f:=fun i => ((A i).card : ℝ)) (g:=fun _ => N)
    (fun i _ => by positivity) (fun i _ => h.count i)

/-- The matrix of prime choices, flattened row by row. -/
def flatten (κ : Type) (A : ι → Finset ℕ) :
    (κ → Tuple A) ≃ Tuple (fun i : κ × ι => A i.2) where
  toFun v i := v i.1 i.2
  invFun w k i := w (k, i)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma Data.matrix (h : Data A P U H N) (κ : Type) :
    Data (fun i : κ × ι => A i.2) P U H N where
  prime i := h.prime i.2
  minimum i := h.minimum i.2
  massPos i := h.massPos i.2
  massLe i := h.massLe i.2
  invLe i := h.invLe i.2
  count i := h.count i.2
  ppos := h.ppos
  upos := h.upos
  hpos := h.hpos
  npos := h.npos

omit [DecidableEq ι] in
lemma modulus_flatten [Fintype κ] (v : κ → Tuple A) :
    modulus (flatten κ A v) = ∏ k, modulus (v k) := by
  rw [modulus, Fintype.prod_prod_type]
  rfl

end Chowla.MarkedArithmetic
