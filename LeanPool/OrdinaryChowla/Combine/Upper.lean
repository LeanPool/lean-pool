/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Combine.Blocks
public import LeanPool.OrdinaryChowla.Combine.Clip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Combining the fitted rows into one upper-scale word -/

@[expose] public section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine
open Law Erase

variable {σ : Type*} {P H : ℕ} {B K t : ℝ} {Y : Obs}
  {W : ℕ → ℝ} {Z : ℕ → ℕ → σ} {A : σ → ℕ → Fin (P * H) → ℝ}

/-- Contents available in a record. The decoder may prescribe arbitrary
bounded outputs on records which do not actually occur. -/
structure Decodes (P H : ℕ) (B : ℝ) (W : ℕ → ℝ) (Z : ℕ → ℕ → σ)
    (A : σ → ℕ → Fin (P * H) → ℝ) : Prop where
  bound : ∀ d, ∀ p ∈ primes P, ∀ v, |A d p v| ≤ 1
  weights : ∃ V : σ → Fin (P * H) → ℝ, (∀ d v, 0 ≤ V d v ∧ V d v ≤ B) ∧
    ∀ X n v, V (Z X n) v = W (n + v.val)

theorem Decodes.weight_le (h : Decodes P H B W Z A) (hP : 0 < P) (hH : 0 < H) (n : ℕ) :
    0 ≤ W n ∧ W n ≤ B := by
  obtain ⟨V, hV, he⟩ := h.weights
  simpa only [he, Nat.add_zero] using hV (Z 0 n) ⟨0, Nat.mul_pos hP hH⟩

theorem Decodes.weight_bdd (h : Decodes P H B W Z A) (hP : 0 < P) (hH : 0 < H) :
    Bdd (fun _ n => W n) :=
  ⟨B, fun _ n => (abs_of_nonneg (h.weight_le hP hH n).1).le.trans (h.weight_le hP hH n).2⟩

/-- Marked mean square prediction error with a correction for other prime divisors. -/
def rowLoss (P H : ℕ) (W : ℕ → ℝ) (Z : ℕ → ℕ → σ) (A : σ → ℕ → Fin (P * H) → ℝ)
    (Y : Obs) : Obs := fun X n =>
  𝔼 p ∈ primes P, 𝔼 v : Fin (P * H),
    mark p (n + v.val) * W (n + v.val) * (1 + otherMark P p (n + v.val)) *
      (A (Z X n) p v - Y X (n + v.val)) ^ 2

theorem bdd_otherMark (P p : ℕ) : Bdd (fun _ n => otherMark P p n) := by
  apply bdd_expect (primes P) (fun q _ n => if q = p then 0 else mark q n)
  intro q _
  by_cases h : q = p
  · simp only [ite_eq_left h]
    exact bdd_const _
  simp only [ite_eq_right h]
  exact bdd_mark q 0

theorem Decodes.bdd_rowLoss (h : Decodes P H B W Z A) (hP : 0 < P) (hH : 0 < H)
    (hY : Bdd Y) : Bdd (rowLoss P H W Z A Y) := by
  apply bdd_expect (primes P) (fun p X n => 𝔼 v : Fin (P * H),
    mark p (n + v.val) * W (n + v.val) * (1 + otherMark P p (n + v.val)) *
      (A (Z X n) p v - Y X (n + v.val)) ^ 2)
  intro p hp
  apply bdd_expect univ (fun (v : Fin (P * H)) X n =>
    mark p (n + v.val) * W (n + v.val) * (1 + otherMark P p (n + v.val)) *
      (A (Z X n) p v - Y X (n + v.val)) ^ 2)
  intro v _
  have ha : UnitBound (fun X n => A (Z X n) p v) := fun _ _ => h.bound _ p hp v
  exact (((bdd_mark p v.val).mul ((h.weight_bdd hP hH).comp (· + v.val))).mul
    ((bdd_const 1).add ((bdd_otherMark P p).comp (· + v.val)))).mul
      (ha.bdd.sub (hY.comp (· + v.val))).sq

/-- Negative of the centered aggregate of the prime rows at one position. -/
def combined (P H : ℕ) (A : σ → ℕ → Fin (P * H) → ℝ) (d : σ) (v : Fin (P * H)) : ℝ :=
  -center P (fun p => A d p v)

theorem Decodes.combined_bound (h : Decodes P H B W Z A) (hs : (primes P).Nonempty)
    (d : σ) (v : Fin (P * H)) : |combined P H A d v| ≤ 1 :=
  (abs_neg _).le.trans (center_bound hs fun p hp => h.bound d p hp v)

/-- Mean marked square error of the combined row against the negated target. -/
def combinedLoss (P H : ℕ) (W : ℕ → ℝ) (Z : ℕ → ℕ → σ)
    (A : σ → ℕ → Fin (P * H) → ℝ) (Y : Obs) : Obs := fun X n =>
  𝔼 v : Fin (P * H), markMean P X (n + v.val) * W (n + v.val) *
    (combined P H A (Z X n) v - (-Y X (n + v.val))) ^ 2

theorem Decodes.bdd_combinedLoss (h : Decodes P H B W Z A) (hP : 0 < P) (hH : 0 < H)
    (hs : (primes P).Nonempty) (hY : Bdd Y) : Bdd (combinedLoss P H W Z A Y) := by
  have hn : Bdd (fun X n => -Y X n) := by simpa using (bdd_const (-1)).mul hY
  apply bdd_expect univ (fun (v : Fin (P * H)) X n => markMean P X (n + v.val) * W (n + v.val) *
    (combined P H A (Z X n) v - (-Y X (n + v.val))) ^ 2)
  intro v _
  have hc : UnitBound (fun X n => combined P H A (Z X n) v) :=
    fun _ _ => h.combined_bound hs _ v
  exact (((reads_markMean P).bdd.mul (h.weight_bdd hP hH)).comp (· + v.val)).mul
    (hc.bdd.sub (hn.comp (· + v.val))).sq

/-- Total cost of centering the rows and discarding the tail. -/
def penalty (P D : ℕ) (B K t : ℝ) : ℝ :=
  K * Combine.price (primes P).card D t + tailCost P B K

/-- The cutoff selector can be arbitrary, even a function of all prime residues. -/
theorem Decodes.combined_le [Fintype σ] (h : Decodes P H B W Z A)
    (hP : 0 < P) (hH : 0 < H) (hs : (primes P).Nonempty) (hY : Bdd Y)
    (hK : 0 < K) (hBK : 4 * B ≤ K) (ht : 0 < t) (ht' : t ≤ 1 / 3) (u : Cut) (b : ℕ) :
    I u b (combinedLoss P H W Z A Y) ≤ 8 * I u b (rowLoss P H W Z A Y) +
      2 * b * penalty P (Fintype.card σ) B K t := by
  let : NeZero (P * H) := ⟨(Nat.mul_pos hP hH).ne'⟩
  obtain ⟨V, hV, hW⟩ := h.weights
  let F (d : σ) := clipped P H K (V d) (A d)
  have he (d : σ) : Earlier P H K (F d) := clipped_earlier hs (hV d) (h.bound d) hK hBK
  let S : Obs := fun X n => 𝔼 p ∈ primes P, score P H (F (Z X n)) p n
  let U : Obs := fun _ n => 𝔼 v : Fin (P * H), tail P B K (n + v.val)
  have hS : Bdd S := bdd_scores he hP hH hK Z
  have hU : Bdd U := bdd_expect univ (fun (v : Fin (P * H)) _ n => tail P B K (n + v.val))
    (fun v _ => (bdd_tail P B K).comp (· + v.val))
  have hR := h.bdd_rowLoss hP hH hY
  have hpt (X n : ℕ) : combinedLoss P H W Z A Y X n ≤
      8 * rowLoss P H W Z A Y X n + 2 * (S X n + U X n) := by
    have hav := expect_le_expect (s := univ) (fun (v : Fin (P * H)) _ =>
      point_clipped hs (hV (Z X n)) (h.bound (Z X n)) hK v (n + v.val) (Y X (n + v.val)))
    simp only [newError, oldError, hW, expect_add_distrib, ← mul_expect] at hav
    unfold combinedLoss combined rowLoss S U score F
    simp only [neg_sub_neg, sub_sq_comm (Y X _), markMean, expect_mul]
    rw [expect_comm (primes P) univ, expect_comm (primes P) univ]
    exact hav
  refine (I_mono u b (h.bdd_combinedLoss hP hH hs hY)
    (((bdd_const 8).mul hR).add ((bdd_const 2).mul (hS.add hU))) hpt).trans ?_
  rw [I_add _ _ ((bdd_const 8).mul hR) ((bdd_const 2).mul (hS.add hU)),
    I_const_mul _ _ _ hR, I_const_mul _ _ _ (hS.add hU), I_add _ _ hS hU]
  have h₁ : I u b S ≤ b * (K * Combine.price (primes P).card (Fintype.card σ) t) :=
    I_scores u b he hP hH hs hK Z ht ht'
  have h₂ : I u b U ≤ b * tailCost P B K := by
    unfold U
    rw [Law.I_average_shift u b (bdd_tail P B K) univ univ_nonempty (fun i : Fin (P * H) => i.val)]
    exact I_tail u b B hK hs
  unfold penalty
  linarith only [h₁, h₂]

/-- A common upper prediction, with the sign already reversed for use
on the quotient grid. Its dictionary controls every sliding window. -/
theorem Decodes.upper [Fintype σ] (h : Decodes P H B W Z A)
    (hP : 0 < P) (hH : 0 < H) (hs : (primes P).Nonempty) (hY : Bdd Y)
    (hK : 0 < K) (hBK : 4 * B ≤ K) (ht : 0 < t) (ht' : t ≤ 1 / 3) (u : Cut) (b : ℕ) :
    ∃ (C : Obs) (D : Finset (Fin (P * H) → ℝ)),
      UnitBound C ∧ Slides (P * H) C D ∧ D.card ≤ P * H * (Fintype.card σ) ^ 2 ∧
      I u b (fun X n => markMean P X n * W n * (C X n + Y X n) ^ 2) ≤
        8 * I u b (rowLoss P H W Z A Y) + 2 * b * penalty P (Fintype.card σ) B K t := by
  let : NeZero (P * H) := ⟨(Nat.mul_pos hP hH).ne'⟩
  have hn : Bdd (fun X n => -Y X n) := by simpa using (bdd_const (-1)).mul hY
  obtain ⟨C, D, hC, hD, hsize, herr⟩ := assemble u b
    ((reads_markMean P).bdd.mul (h.weight_bdd hP hH)) hn Z
    (combined P H A) (h.combined_bound hs)
  refine ⟨C, D, hC, hD, hsize, ?_⟩
  have hu := h.combined_le hP hH hs hY hK hBK ht ht' u b
  exact (by simpa only [sub_neg_eq_add] using herr.trans hu)

end Chowla.Combine
