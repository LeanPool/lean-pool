/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalSieve.Allowed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Changing an allowed family

The two constructions are a time-dependent pullback (periodic right
factor and smooth left factor) and descent of a fibre-constant family
to a quotient. Neither construction adds any break points.
-/

@[expose] public section
noncomputable section

namespace Chowla.LocalLift

open LocalSieve

variable {X Y : Type*} {N Q Q' r K : ℕ} {d : X → X → ℝ} {e : Y → Y → ℝ}
  {F : ℕ → X → ℂ}

private lemma recode (h : Q ≤ Q') (c : ℕ → Fin Q)
    (hc : ∀ i, (c ⁻¹' {i}).OrdConnected) :
    ∃ c' : ℕ → Fin Q', (∀ i, (c' ⁻¹' {i}).OrdConnected) ∧
      ∀ n m, c' n = c' m → c n = c m := by
  let c' (n : ℕ) := (c n).castLE h
  have hinj : ∀ n m, c' n = c' m → c n = c m :=
    fun _ _ he => Fin.ext (congrArg (fun z : Fin Q' => z.val) he)
  refine ⟨c', fun i => ⟨?_⟩, hinj⟩
  intro n hn m hm k hk
  have eq : c n = c m := hinj n m (Eq.trans hn (Eq.symm hm))
  have hh : c k = c m := (hc (c m)).out (show c n = c m from eq) rfl hk
  change (c k).castLE h = i
  rw [hh]
  exact hm

/-- Uniform distortion on any fixed residue, measured on the original
real-parameter scale. No continuity is needed across different residues. -/
def Distortion (N r K : ℕ) (d : X → X → ℝ) (e : Y → Y → ℝ)
    (φ : ℕ → Y → X) : Prop :=
  ∀ n < N, ∀ m < N, n % r = m % r → ∀ x y,
    d (φ n x) (φ m y) ≤ K * (|(n : ℝ) / N - (m : ℝ) / N| + e x y)

theorem pullback (hF : Allowed N Q d F) (φ : ℕ → Y → X)
    (hr : 0 < r) (he : ∀ x y, 0 ≤ e x y) (hφ : Distortion N r K d e φ)
    (hsize : Q * r ≤ Q') (hLip : Q * (K + 1) ≤ Q') :
    Allowed N Q' e (fun n x => F n (φ n x)) := by
  obtain ⟨hu, q, hq, hqQ, c, hc, h⟩ := hF
  have hQQ : Q ≤ Q' := (Nat.le_mul_of_pos_right Q hr).trans hsize
  obtain ⟨c', hc', hEq⟩ := recode hQQ c hc
  refine ⟨fun n hn x => hu n hn _, q * r, Nat.mul_pos hq hr,
    (Nat.mul_le_mul_right r hqQ).trans hsize, c', hc', ?_⟩
  intro n hn m hm hnm hres x y
  have hqr : n % q = m % q := Nat.ModEq.of_dvd (dvd_mul_right _ _) hres
  have hrr : n % r = m % r := Nat.ModEq.of_dvd (dvd_mul_left _ _) hres
  refine (h n hn m hm (hEq n m hnm) hqr (φ n x) (φ m y)).trans ?_
  let u := |(n : ℝ) / N - (m : ℝ) / N|
  have ht : (Q : ℝ) * (K + 1) ≤ Q' := by exact_mod_cast hLip
  calc
    _ ≤ (Q : ℝ) * ((K + 1) * (u + e x y)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hd : d (φ n x) (φ m y) ≤ K * (u + e x y) := hφ n hn m hm hrr x y
      change u + _ ≤ _
      linarith only [hd, he x y]
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ht (add_nonneg (abs_nonneg _) (he x y))

theorem enlarge (hF : Allowed N Q d F) (he : ∀ x y, 0 ≤ d x y)
    (hQ : Q ≤ Q') : Allowed N Q' d F := by
  obtain ⟨hu, q, hq, hqQ, c, hc, h⟩ := hF
  obtain ⟨c', hc', hEq⟩ := recode hQ c hc
  refine ⟨hu, q, hq, hqQ.trans hQ, c', hc', ?_⟩
  intro n hn m hm hnm hres x y
  exact (h n hn m hm (hEq n m hnm) hres x y).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hQ) (add_nonneg (abs_nonneg _) (he x y)))

/-- Quantitative lifting of two nearby points. The representatives
may depend on both points and an arbitrary positive slack. -/
def QuotientMetric (K : ℕ) (d : X → X → ℝ) (e : Y → Y → ℝ) (π : X → Y) : Prop :=
  ∀ x y, ∀ δ : ℝ, 0 < δ → ∃ a b, π a = x ∧ π b = y ∧ d a b ≤ K * e x y + δ

theorem quotient (π : X → Y) (G : ℕ → Y → ℂ)
    (hF : Allowed N Q d F) (hag : ∀ n < N, ∀ x, G n (π x) = F n x)
    (hd : QuotientMetric K d e π) (he : ∀ x y, 0 ≤ e x y)
    (hLip : Q * (K + 1) ≤ Q') :
    Allowed N Q' e G := by
  obtain ⟨hu, q, hq, hqQ, c, hc, h⟩ := hF
  have hQQ : Q ≤ Q' := (Nat.le_mul_of_pos_right Q (Nat.succ_pos K)).trans hLip
  obtain ⟨c', hc', hEq⟩ := recode hQQ c hc
  refine ⟨?_, q, hq, hqQ.trans hQQ, c', hc', ?_⟩
  · intro n hn x
    obtain ⟨a, _, rfl, _, _⟩ := hd x x 1 zero_lt_one
    rw [hag _ hn]
    exact hu _ hn _
  intro n hn m hm hnm hres x y
  have hQ : 0 < (Q : ℝ) := Nat.cast_pos.mpr (hq.trans_le hqQ)
  have ht : (Q : ℝ) * (K + 1) ≤ Q' := by exact_mod_cast hLip
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨a, b, rfl, rfl, hab⟩ := hd x y (δ / Q) (div_pos hδ hQ)
  rw [hag _ hn, hag _ hm]
  refine (h n hn m hm (hEq n m hnm) hres a b).trans ?_
  let u := |(n : ℝ) / N - (m : ℝ) / N|
  have hu₀ : 0 ≤ u := abs_nonneg _
  calc
    _ ≤ (Q : ℝ) * ((K + 1) * (u + e (π a) (π b)) + δ / Q) := by
      refine mul_le_mul_of_nonneg_left ?_ hQ.le
      change u + _ ≤ _
      linarith only [hab, he (π a) (π b), mul_nonneg (Nat.cast_nonneg K) hu₀]
    _ ≤ _ := by
      rw [mul_add, mul_div_cancel₀ _ hQ.ne', ← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right ht (add_nonneg hu₀ (he _ _))) le_rfl

end Chowla.LocalLift
