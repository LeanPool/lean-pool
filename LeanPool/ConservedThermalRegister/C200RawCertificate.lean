/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Algebra.BigOperators.Fin

/-! # Probability of too many independent raw-block certificates
Inputs may be unbounded Gaussian rotor tuples. No independence is needed for the
decisions obtained from the spatial carries. -/

@[expose] public section

namespace C200.Coding
open Finset
open scoped ENNReal
noncomputable section

/-- Full mass of a rectangular block event, including countably many raw
integer digit tuples; each block may have its own test (the message is fixed). -/
theorem raw_grid_factor {X : Type*} (n : ℕ) (v : Fin n → X → ℝ≥0∞) :
    (∑' x : Fin n → X, ∏ i, v i (x i)) = ∏ i, ∑' a, v i a := by
  induction n with
  | zero => simp [tsum_fintype]
  | succ n ih =>
    rw [←(Fin.consEquiv (fun _ : Fin (n + 1) => X)).tsum_eq _, tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp only [ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right]

/-- Finite Boolean record of independently tested raw blocks. -/
def flagged {X : Type*} {n : ℕ} (b : Fin n → X → Bool) (x : Fin n → X) :
    Fin n → Bool := fun i => b i (x i)

/-- Number of flagged positions in a Boolean record, not the number of actual
decoder errors. -/
def nflags {n : ℕ} (v : Fin n → Bool) : ℕ := (univ.filter (fun i => v i = true)).card

/-- Exact factorization of one pattern; raw blocks need not have finite support. -/
theorem pattern_mass {X : Type*} {n : ℕ} (w : Fin n → X → ℝ≥0∞)
    (b : Fin n → X → Bool) (v : Fin n → Bool) :
    (∑' x : Fin n → X, if flagged b x = v then ∏ i, w i (x i) else 0) =
    ∏ i, ∑' a, if b i a = v i then w i a else 0 := by
  rw [←raw_grid_factor]
  apply tsum_congr; intro x
  by_cases e : flagged b x = v
  · rw [ite_eq_left e]; apply prod_congr rfl; intro i _
    exact (ite_eq_left (congrFun e i)).symm
  · rw [ite_eq_right e]; symm
    have diff : ∃ i, b i (x i) ≠ v i := by
      by_contra! h; exact e (funext h)
    obtain ⟨i, hi⟩ := diff
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- For a prescribed pattern, the potentially wrong blocks cost at most
p apiece. Nothing is assumed about the decoder's dependence across blocks. -/
theorem pattern_upper {X : Type*} {n : ℕ} (w : Fin n → X → ℝ≥0∞)
    (wn : ∀ i, ∑' a, w i a = 1) (b : Fin n → X → Bool) (p : ℝ≥0∞)
    (hb : ∀ i, (∑' a, if b i a = true then w i a else 0) ≤ p) (v : Fin n → Bool) :
    (∑' x : Fin n → X, if flagged b x = v then ∏ i, w i (x i) else 0) ≤ p ^ (nflags v) := by
  rw [pattern_mass]
  calc _ ≤ ∏ i : Fin n, (if v i = true then p else 1) := by
          apply Finset.prod_le_prod; intro i _
          cases e : v i with
          | true => simpa using hb i
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [←wn i]
            exact tsum_le_tsum fun a => by split <;> simp
       _ = _ := by simp [nflags, Finset.prod_ite]

/-- With n raw blocks and per-block error bound p, the mass of at least s
certificates is ≤ 2^n p^s, uniformly for any fixed sent word. -/
theorem raw_threshold {X : Type*} {n : ℕ} (w : Fin n → X → ℝ≥0∞)
    (wn : ∀ i, ∑' a, w i a = 1) (b : Fin n → X → Bool) (p : ℝ≥0∞) (hp : p ≤ 1)
    (hb : ∀ i, (∑' a, if b i a = true then w i a else 0) ≤ p) (s : ℕ) :
    (∑' x : Fin n → X, if s ≤ nflags (flagged b x) then ∏ i, w i (x i) else 0) ≤ 2 ^ n * p ^ s := by
  let g (v : Fin n → Bool) (x : Fin n → X) :=
    if flagged b x = v then (if s ≤ nflags v then ∏ i, w i (x i) else 0) else 0
  have decomp (x : Fin n → X) : (∑' v, g v x) =
      (if s ≤ nflags (flagged b x) then ∏ i, w i (x i) else 0) := by simp [g]
  simp_rw [←decomp]
  rw [tsum_comm, tsum_fintype]
  calc _ ≤ ∑ _v : Fin n → Bool, p ^ s := by
          apply sum_le_sum; intro v _
          by_cases h : s ≤ nflags v
          · simp only [g, ite_eq_left h]
            exact (pattern_upper w wn b p hb v).trans (pow_le_pow_right_of_le_one' hp h)
          · simp [g, h]
       _ = _ := by simp

end
end C200.Coding
