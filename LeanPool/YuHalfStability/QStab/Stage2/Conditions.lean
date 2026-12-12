/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Splitting
public import LeanPool.YuHalfStability.QStab.Stage2.Coordinate
public import Mathlib.Data.Fintype.Perm

/-!
# Scalar conditions (S1)-(S6) and reductions for (S3) and (S4) ((M) Section 9.4, Lemmas 9.5, 9.9,
9.11)

This file defines the cell-level scalar hypotheses (S1)-(S6) of (M) Lemma 9.5 (l. 2384-2421),
polynomial
divided-difference identities for the profile `B̂` ((M) (9.9)-(9.11), l. 2317-2348), the endpoint
reduction
of closure (M) Lemma 9.9 (l. 2950-2968), and the seven-function reduction of the three-coordinate
base case
(M) Lemma 9.11 (l. 3051-3078).

Paper references:
* `refs/M/qstability_below_one_v6.txt` lines 2312-2421, 2949-2978, 3050-3079.
* `refs/check/corrections_and_improvements.tex` lines 440-488 (Proposition `induction`).
* `refs/check/programs/induction.py` lines 320-396.
-/

@[expose] public section

namespace QStab.Sec9

universe u

/-! ## Cell parameter sanity (`induction.py` l. 384-388) -/

/-- Basic parameter inequalities of a cell (`induction.py`, `linkage`, l. 384, 388):
`1 < r₀ < r₁ < 7/5`, `0 < α < 1`, `Λ > 0`, `μ > 0`, and `0 < d₀ < d₁ < 1/2`. -/
def CellSane (c : Cell) : Prop :=
  1 < c.r0 ∧ c.r0 < c.r1 ∧ c.r1 < 7 / 5 ∧
    0 < c.alpha ∧ c.alpha < 1 ∧ 0 < c.Lam ∧ 0 < c.mu ∧
    0 < c.d0 ∧ c.d0 < c.d1 ∧ c.d1 < 1 / 2

/-! ## Profile identities ((M) (9.9)-(9.11), l. 2317-2346, 2511-2518) -/

/-- `P̂(0) = 1` ((M) (9.9), l. 2318). -/
theorem Phat_zero (c : Cell) : Phat c 0 = 1 := by
  unfold Phat
  simp

/-- `B̂(0) = 1` ((M) l. 2321). -/
theorem Bhat_zero (c : Cell) : Bhat c 0 = 1 := by
  unfold Bhat
  rw [Phat_zero]
  ring

/-- `B̂(1) = 0` ((M) l. 2321). -/
theorem Bhat_one (c : Cell) : Bhat c 1 = 0 := by
  unfold Bhat
  ring

/-- `B̂(-1) = 0` ((M) l. 2321). -/
theorem Bhat_neg_one (c : Cell) : Bhat c (-1) = 0 := by
  unfold Bhat
  ring

/-- `B̂(m) = Σ_{k=0}^{14} b_k m^k` ((M) l. 2338). -/
theorem Bhat_eq_polyEval (c : Cell) (m : ℝ) :
    Bhat c m = polyEval (fun k => (bcoef c k : ℝ)) 14 m := by
  have hp : ∀ j : Fin 12, ((c.coef j : ℝ) / 10 ^ 9) * m ^ (j.val + 1) =
      (pcoef c (j.val + 1) : ℝ) * m ^ (j.val + 1) := by
    intro j
    congr 1
    unfold pcoef
    have hj1 : j.val + 1 ≠ 0 := by omega
    have hj2 : j.val + 1 ≤ 12 := by omega
    rw [ite_eq_right hj1, dite_eq_left hj2]
    have hfin : (⟨j.val + 1 - 1, by omega⟩ : Fin 12) = j := by ext; simp
    rw [hfin]
    push_cast
    rfl
  unfold Bhat Phat polyEval
  simp_rw [hp]
  rw [Fin.sum_univ_eq_sum_range (fun k => (pcoef c (k + 1) : ℝ) * m ^ (k + 1)) 12]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  unfold bcoef
  have hp0 : pcoef c 0 = 1 := rfl
  have hp13 : pcoef c 13 = 0 := rfl
  have hp14 : pcoef c 14 = 0 := rfl
  norm_num [hp0, hp13, hp14]
  ring

private lemma pow_add_and_sub_term (k j : ℕ) (m x : ℝ) :
    x ^ j * m ^ (k - j) * (k.choose j : ℝ) =
      (if j = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ j else 0) +
      x * (if j % 2 = 1 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 1) else 0) +
      x ^ 2 * (if 2 ≤ j ∧ j % 2 = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 2) else 0) ∧
    (-x) ^ j * m ^ (k - j) * (k.choose j : ℝ) =
      (if j = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ j else 0) -
      x * (if j % 2 = 1 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 1) else 0) +
      x ^ 2 * (if 2 ≤ j ∧ j % 2 = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 2) else 0) := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp
  · have hj0 : j ≠ 0 := by omega
    rcases Nat.mod_two_eq_zero_or_one j with hmod | hmod
    · have hj2 : 2 ≤ j := by omega
      have heven : Even j := Nat.even_iff.mpr hmod
      have hxpow : x ^ j = x ^ 2 * x ^ (j - 2) := by
        conv_lhs => rw [show j = 2 + (j - 2) by omega, pow_add]
      have hnxpow : (-x) ^ j = x ^ 2 * x ^ (j - 2) := by
        rw [heven.neg_pow, hxpow]
      simp only [hj0, hmod, hj2, true_and, ite_true, ite_false, zero_ne_one, mul_zero, zero_add,
        sub_zero]
      exact ⟨by rw [hxpow]; ring, by rw [hnxpow]; ring⟩
    · have hodd : Odd j := Nat.odd_iff.mpr hmod
      have hxpow : x ^ j = x * x ^ (j - 1) := by
        conv_lhs => rw [show j = 1 + (j - 1) by omega, pow_add, pow_one]
      have hnxpow : (-x) ^ j = -(x * x ^ (j - 1)) := by
        rw [hodd.neg_pow, hxpow]
      simp only [hj0, hmod, one_ne_zero, and_false, ite_true, ite_false, mul_zero, add_zero,
        zero_add, zero_sub]
      exact ⟨by rw [hxpow]; ring, by rw [hnxpow]; ring⟩

private lemma pow_add_and_sub (k : ℕ) (m x : ℝ) :
    (m + x) ^ k = m ^ k +
      x * (∑ j ∈ Finset.range (k + 1),
        if j % 2 = 1 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 1) else 0) +
      x ^ 2 * (∑ j ∈ Finset.range (k + 1),
        if 2 ≤ j ∧ j % 2 = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 2) else 0) ∧
    (m - x) ^ k = m ^ k -
      x * (∑ j ∈ Finset.range (k + 1),
        if j % 2 = 1 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 1) else 0) +
      x ^ 2 * (∑ j ∈ Finset.range (k + 1),
        if 2 ≤ j ∧ j % 2 = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 2) else 0) := by
  have hm0 : m ^ k = ∑ j ∈ Finset.range (k + 1),
      if j = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ j else 0 := by
    rw [Finset.sum_ite_eq' (Finset.range (k + 1)) 0]
    simp
  have h1 : m + x = x + m := add_comm m x
  have h2 : m - x = -x + m := by ring
  refine ⟨?_, ?_⟩
  · rw [h1, add_pow x m k, hm0, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (pow_add_and_sub_term k j m x).1
  · rw [h2, add_pow (-x) m k, hm0, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (pow_add_and_sub_term k j m x).2

/-- Divided-difference expansion of a polynomial `P(m) = Σ_{k=0}^n b_k m^k` at `m ± x`
((M) (9.10)-(9.11), l. 2328-2346). -/
theorem polyEval_add_and_sub (b : ℕ → ℝ) (n : ℕ) (m x : ℝ) :
    polyEval b n (m + x) = polyEval b n m + x * ddC b n m x - x ^ 2 * ddA b n m x ∧
      polyEval b n (m - x) = polyEval b n m - x * ddC b n m x - x ^ 2 * ddA b n m x := by
  refine ⟨?_, ?_⟩
  · unfold polyEval ddC ddA
    rw [mul_neg, sub_neg_eq_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(pow_add_and_sub k m x).1]; ring
  · unfold polyEval ddC ddA
    rw [mul_neg, sub_neg_eq_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(pow_add_and_sub k m x).2]; ring

/-- `B̂(m + x) = B̂(m) + x C(m, x) - x² A(m, x)` ((M) (9.10)-(9.11), l. 2328-2346). -/
theorem Bhat_add (c : Cell) (m x : ℝ) :
    Bhat c (m + x) = Bhat c m + x * Cc c m x - x ^ 2 * Ac c m x := by
  rw [Bhat_eq_polyEval c (m + x), Bhat_eq_polyEval c m]
  exact (polyEval_add_and_sub (fun k => (bcoef c k : ℝ)) 14 m x).1

/-- `B̂(m - x) = B̂(m) - x C(m, x) - x² A(m, x)` ((M) (9.10)-(9.11), l. 2328-2346). -/
theorem Bhat_sub (c : Cell) (m x : ℝ) :
    Bhat c (m - x) = Bhat c m - x * Cc c m x - x ^ 2 * Ac c m x := by
  rw [Bhat_eq_polyEval c (m - x), Bhat_eq_polyEval c m]
  exact (polyEval_add_and_sub (fun k => (bcoef c k : ℝ)) 14 m x).2

/-- `(B̂(m + x) + B̂(m - x)) / 2 = B̂(m) - x² A(m, x)` ((M) l. 2511-2514). -/
theorem Bhat_avg (c : Cell) (m x : ℝ) :
    (Bhat c (m + x) + Bhat c (m - x)) / 2 = Bhat c m - x ^ 2 * Ac c m x := by
  rw [Bhat_add, Bhat_sub]
  ring

/-- `B̂(m + x) - B̂(m - x) = 2 x C(m, x)` ((M) (9.10), l. 2328-2335). -/
theorem Bhat_diff (c : Cell) (m x : ℝ) :
    Bhat c (m + x) - Bhat c (m - x) = 2 * x * Cc c m x := by
  rw [Bhat_add, Bhat_sub]
  ring

/-- `α B̂(m + x) + (1 - α) B̂(m - x) = B̂(m) - x² A(m, x) + (2α - 1) x C(m, x)` ((M) l. 2516-2518).
-/
theorem Bhat_weighted (c : Cell) (m x : ℝ) :
    (c.alpha : ℝ) * Bhat c (m + x) + (1 - (c.alpha : ℝ)) * Bhat c (m - x) =
      Bhat c m - x ^ 2 * Ac c m x + (2 * (c.alpha : ℝ) - 1) * x * Cc c m x := by
  rw [Bhat_add, Bhat_sub]
  ring

/-! ## Scalar conditions (S1)-(S6) of (M) Lemma 9.5 (l. 2384-2421) -/

/-- **(S1) Pair inequality** ((M) Lemma 9.5 (S1), (9.13), l. 2385-2389):
for all `δ ∈ [d₀, d₁]` and `0 ≤ p₀ < p₁ ≤ 1`, with `s² = 4δ(1 - δ)`,
`D > 0` and `D(S + Λ D) > μ s² w²`. -/
def PairInequality (c : Cell) : Prop :=
  ∀ (δ p0 p1 : ℝ), (c.d0 : ℝ) ≤ δ → δ ≤ (c.d1 : ℝ) → 0 ≤ p0 → p0 < p1 → p1 ≤ 1 →
    0 < pairD δ p0 p1 ∧
      4 * δ * (1 - δ) * (c.mu : ℝ) * pairW p0 p1 ^ 2 <
        pairD δ p0 p1 * (pairS (c.alpha : ℝ) p0 p1 + (c.Lam : ℝ) * pairD δ p0 p1)

/-- **(S2) Profile positivity** ((M) Lemma 9.5 (S2), l. 2391-2392):
`P̂(m) > 0` on `[-1, 1]`. -/
def ProfilePos (c : Cell) : Prop :=
  ∀ m : ℝ, -1 ≤ m → m ≤ 1 → 0 < Phat c m

/-- From (S2), `B̂(m) = (1 - m²) P̂(m) ≥ 0` on `[-1, 1]` ((M) Lemma 9.5 (S2), l. 2391-2392). -/
theorem Bhat_nonneg {c : Cell} (hP : ProfilePos c) {m : ℝ} (hm0 : -1 ≤ m) (hm1 : m ≤ 1) :
    0 ≤ Bhat c m := by
  unfold Bhat
  have hm2 : 0 ≤ 1 - m ^ 2 := by nlinarith
  exact mul_nonneg hm2 (hP m hm0 hm1).le

/-- **(S3) Closure** ((M) Lemma 9.5 (S3), (9.14), l. 2393-2399):
for all `r ∈ [r₀, r₁]` and `(m, x) ∈ Ω`,
`A [B̂(m) + (2α - 1) x C + (Λ - 1) x² A] ≤ μ (1 + r)² (1 - ((r - 1)/L_G) C)²`. -/
def Closure (c : Cell) : Prop :=
  ∀ (r m x : ℝ), (c.r0 : ℝ) ≤ r → r ≤ (c.r1 : ℝ) → InOmega m x →
    closureLHS c m x ≤ closureRHS c r m x

/-- **(S4) Base case** ((M) Lemma 9.5 (S4), (9.15), l. 2401-2408):
for every `ρ` in the cell `c` and every increasing Boolean `f` with at most three active
coordinates,
`E G((1 + T_ρ f)/2) ≥ ψ(ρ) B̂(E f)`, with strict inequality unless `f` is constant or a dictator. -/
def BaseCase (c : Cell) : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) (ρ : ℝ),
    InCell c ρ → IsBoolean f → Monotone f → (activeSet f).card ≤ 3 →
      psi ρ * Bhat c (E f) ≤ E (fun x => G ((1 + T ρ f x) / 2)) ∧
        (¬ IsConst f → ¬ IsDictator f →
          psi ρ * Bhat c (E f) < E (fun x => G ((1 + T ρ f x) / 2)))

/-- **(S5) Root monotonicity** ((M) Lemma 9.5 (S5), (9.16), l. 2409-2413):
for every `s ∈ [0, r₁² - 1]`, `1 - max(α, 1 - α)/Λ - (s / L_G) √(μ / Λ) > 0`. -/
def RootMono (c : Cell) : Prop :=
  ∀ s : ℝ, 0 ≤ s → s ≤ (c.r1 : ℝ) ^ 2 - 1 →
    0 < 1 - max (c.alpha : ℝ) (1 - (c.alpha : ℝ)) / (c.Lam : ℝ) -
      (s / (LG : ℝ)) * Real.sqrt ((c.mu : ℝ) / (c.Lam : ℝ))

/-- **(S6) Cell linkage** ((M) Lemma 9.5 (S6), l. 2415-2419):
if `ρ` lies in the cell `c`, then `δ = (1 - ρ)/2 ∈ [d₀, d₁]`. -/
def LinkageCell (c : Cell) : Prop :=
  ∀ ρ : ℝ, InCell c ρ → (c.d0 : ℝ) ≤ (1 - ρ) / 2 ∧ (1 - ρ) / 2 ≤ (c.d1 : ℝ)

/-- All scalar hypotheses of (M) Lemma 9.5 for the cell `c` (l. 2384-2421). -/
structure CellConds (c : Cell) : Prop where
  /-- parameter sanity -/
  sane : CellSane c
  /-- (S1) pair inequality -/
  s1 : PairInequality c
  /-- (S2) profile positivity -/
  s2 : ProfilePos c
  /-- (S3) closure -/
  s3 : Closure c
  /-- (S4) three-coordinate base case -/
  s4 : BaseCase.{u} c
  /-- (S5) root monotonicity -/
  s5 : RootMono c
  /-- (S6) δ-range linkage -/
  s6 : LinkageCell c

/-! ## Endpoint reduction of (S3) ((M) Lemma 9.9, l. 2950-2968) -/

/-- The polynomial endpoint conditions of (M) Lemma 9.9 (l. 2950-2956) on `Ω`:
`J₁(m, x) > 0`, `V₀(m, x) > 0`, and `V₁(m, x) > 0`. -/
def ClosureEndpoints (c : Cell) : Prop :=
  ∀ (m x : ℝ), InOmega m x →
    0 < J1 c m x ∧ 0 < Vend c (c.r0 : ℝ) m x ∧ 0 < Vend c (c.r1 : ℝ) m x

/-- (M) Lemma 9.9 (l. 2950-2968): if `J₁ > 0`, `V₀ > 0`, `V₁ > 0` on `Ω`, then the closure
inequality (9.14)
holds for every `r ∈ [r₀, r₁]` and `(m, x) ∈ Ω`. -/
theorem closure_of_endpoints {c : Cell} (hs : CellSane c) (he : ClosureEndpoints c) :
    Closure c := by
  obtain ⟨hr0, hr01, _, _, _, _, hmu, _, _, _⟩ := hs
  have hr0R : (1 : ℝ) < (c.r0 : ℝ) := by exact_mod_cast hr0
  have hr01R : (c.r0 : ℝ) < (c.r1 : ℝ) := by exact_mod_cast hr01
  have hmuR : (0 : ℝ) < (c.mu : ℝ) := by exact_mod_cast hmu
  intro r m x hrr0 hrr1 hΩ
  obtain ⟨hJ1, hV0, hV1⟩ := he m x hΩ
  unfold Vend at hV0 hV1
  unfold J1 at hJ1
  set r0 := (c.r0 : ℝ)
  set r1 := (c.r1 : ℝ)
  set C := Cc c m x
  set γ : ℝ → ℝ := fun u => (1 + u) * (1 - (u - 1) / (LG : ℝ) * C)
  have hdiff_sq : 0 < r1 ^ 2 - r0 ^ 2 := by nlinarith
  set t := (r ^ 2 - r0 ^ 2) / (r1 ^ 2 - r0 ^ 2)
  have ht0 : 0 ≤ t := div_nonneg (by nlinarith) hdiff_sq.le
  have ht1 : 0 ≤ 1 - t := by
    have e : 1 - t = (r1 ^ 2 - r ^ 2) / (r1 ^ 2 - r0 ^ 2) := by
      dsimp [t]; field_simp [hdiff_sq.ne']; ring
    rw [e]
    exact div_nonneg (by nlinarith) hdiff_sq.le
  have hconv_sq : (1 - t) * r0 ^ 2 + t * r1 ^ 2 = r ^ 2 := by
    dsimp [t]; field_simp [hdiff_sq.ne']; ring
  have hconv_r : (1 - t) * r0 + t * r1 ≤ r := by
    have hsq : ((1 - t) * r0 + t * r1) ^ 2 ≤ r ^ 2 := by
      have e : r ^ 2 - ((1 - t) * r0 + t * r1) ^ 2 = (1 - t) * t * (r1 - r0) ^ 2 := by
        linear_combination -hconv_sq
      have hnn : 0 ≤ (1 - t) * t * (r1 - r0) ^ 2 := by positivity
      linarith
    nlinarith
  have hγ_conc : (1 - t) * γ r0 + t * γ r1 ≤ γ r := by
    have e : γ r - ((1 - t) * γ r0 + t * γ r1) =
        (r - ((1 - t) * r0 + t * r1)) - (r ^ 2 - ((1 - t) * r0 ^ 2 + t * r1 ^ 2)) * (C / (LG : ℝ))
          := by
      dsimp [γ]; ring
    rw [hconv_sq] at e
    linarith
  have hJ0 : 0 < 1 - (r0 - 1) / (LG : ℝ) * C := by
    have hr1_sub : 0 < r1 - 1 := by linarith
    have e : 1 - (r0 - 1) / (LG : ℝ) * C =
        ((r1 - r0) / (r1 - 1)) * 1 + ((r0 - 1) / (r1 - 1)) * (1 - (r1 - 1) / (LG : ℝ) * C) := by
      field_simp [hr1_sub.ne']; ring
    rw [e]
    have h1 : 0 < (r1 - r0) / (r1 - 1) := div_pos (by linarith) hr1_sub
    have h2 : 0 < (r0 - 1) / (r1 - 1) := div_pos (by linarith) hr1_sub
    nlinarith
  have hγ0_pos : 0 < γ r0 := mul_pos (by linarith) hJ0
  have hγ1_pos : 0 < γ r1 := mul_pos (by linarith) hJ1
  have hRHS_eq : ∀ u, closureRHS c u m x = (c.mu : ℝ) * γ u ^ 2 := by
    intro u; unfold closureRHS; dsimp [γ, C]; ring
  rcases le_total (γ r0) (γ r1) with hle | hle
  · have hγ_ge : γ r0 ≤ γ r := by
      have : γ r0 ≤ (1 - t) * γ r0 + t * γ r1 := by nlinarith
      exact this.trans hγ_conc
    have hsq_ge : γ r0 ^ 2 ≤ γ r ^ 2 := by nlinarith
    have hRHS_ge : closureRHS c r0 m x ≤ closureRHS c r m x := by
      rw [hRHS_eq r0, hRHS_eq r]
      exact mul_le_mul_of_nonneg_left hsq_ge hmuR.le
    linarith
  · have hγ_ge : γ r1 ≤ γ r := by
      have : γ r1 ≤ (1 - t) * γ r0 + t * γ r1 := by nlinarith
      exact this.trans hγ_conc
    have hsq_ge : γ r1 ^ 2 ≤ γ r ^ 2 := by nlinarith
    have hRHS_ge : closureRHS c r1 m x ≤ closureRHS c r m x := by
      rw [hRHS_eq r1, hRHS_eq r]
      exact mul_le_mul_of_nonneg_left hsq_ge hmuR.le
    linarith

/-! ## Seven-function reduction of (S4) ((M) Lemma 9.11, l. 3051-3078; `induction.py` l. 352-379) -/

/-- The reduced three-coordinate base condition ((M) Lemma 9.11 (9.29), l. 3051-3059;
`induction.py`, `base`,
l. 352-379): for every `r ∈ [r₀, r₁]` (with `ρ = rhoOf r = √(1 - (r² - 1)²)`) and each of the seven
representatives `f = baseFun (baseSets idx)` (`idx : Fin 7`, the six biased up-sets and `Maj₃`),
`E G((1 + T_ρ f)/2) > (r - 1) B̂(E f)`. -/
def BaseReduced (c : Cell) : Prop :=
  ∀ (r : ℝ), (c.r0 : ℝ) ≤ r → r ≤ (c.r1 : ℝ) → ∀ idx : Fin 7,
    let ρ := rhoOf r
    let f := baseFun (baseSets idx)
    (r - 1) * Bhat c (E f) < E (fun x => G ((1 + T ρ f x) / 2))

private lemma baseFun_isBounded (S : Finset ℕ) : IsBounded (baseFun S) := by
  intro x
  unfold baseFun
  split_ifs <;> norm_num

/-- For majority on three coordinates (`baseSets 6 = {3, 5, 6, 7}`), `E Maj₃ = 0`, `B̂(E Maj₃) = 1`,
and by oddness
and Lemma 9.2(c), `E G((1 + T_ρ Maj₃)/2) = E ψ(T_ρ Maj₃)` for `ρ ∈ [-1, 1]` ((M) Proof of Lemma
9.11,
l. 3074-3076). -/
theorem E_G_maj3_eq_E_psi (c : Cell) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    E (baseFun (baseSets 6)) = 0 ∧
      Bhat c (E (baseFun (baseSets 6))) = 1 ∧
      E (fun x => G ((1 + T ρ (baseFun (baseSets 6)) x) / 2)) =
        E (fun x => psi (T ρ (baseFun (baseSets 6)) x)) := by
  set f := baseFun (baseSets 6)
  have hodd : ∀ x : Fin 3 → Bool, f (fun i => !x i) = -f x := by
    intro x
    change baseFun (baseSets 6) (fun i => !x i) = -baseFun (baseSets 6) x
    unfold baseFun baseSets code3
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp [h0, h1, h2]
  have hEf : E f = 0 := by
    have h1 := E_comp_not f
    have h2 : (fun x : Fin 3 → Bool => f (fun i => !x i)) = fun x => (-1 : ℝ) * f x := by
      funext x; rw [hodd x]; ring
    rw [h2, E_smul] at h1
    linarith
  refine ⟨hEf, by rw [hEf, Bhat_zero], ?_⟩
  have hT_odd : ∀ x : Fin 3 → Bool, T ρ f (fun i => !x i) = -T ρ f x := by
    intro x
    have h1 := T_comp_reflectMask ρ (fun _ : Fin 3 => true) f x
    have hm : ∀ y : Fin 3 → Bool, reflectMask (fun _ : Fin 3 => true) y = fun i => !y i := by
      intro y; funext i; simp [reflectMask]
    rw [hm x] at h1
    have h2 : (fun y => f (reflectMask (fun _ : Fin 3 => true) y)) = fun y => (-1 : ℝ) * f y := by
      funext y; rw [hm y, hodd y]; ring
    rw [← h1, h2, T_smul]
    ring
  have hcomp := E_comp_not (fun x : Fin 3 → Bool => G ((1 + T ρ f x) / 2))
  have hsymm : ∀ x : Fin 3 → Bool,
      G ((1 + T ρ f x) / 2) + G ((1 + T ρ f (fun i => !x i)) / 2) = 2 * psi (T ρ f x) := by
    intro x
    have hTx : |T ρ f x| ≤ 1 := abs_T_le_one hρ (baseFun_isBounded (baseSets 6)) x
    obtain ⟨hTl, hTu⟩ := abs_le.mp hTx
    have hp0 : 0 ≤ (1 + T ρ f x) / 2 := by linarith
    have hp1 : (1 + T ρ f x) / 2 ≤ 1 := by linarith
    have hG := G_add_symm hp0 hp1
    rw [hT_odd x, show (1 + -T ρ f x) / 2 = 1 - (1 + T ρ f x) / 2 by ring, hG,
      show 2 * ((1 + T ρ f x) / 2) - 1 = T ρ f x by ring]
  have hsum := E_add (fun x => G ((1 + T ρ f x) / 2)) (fun x => G ((1 + T ρ f (fun i => !x i)) / 2))
  have hfun_eq : (fun x => G ((1 + T ρ f x) / 2) + G ((1 + T ρ f (fun i => !x i)) / 2)) =
      fun x => 2 * psi (T ρ f x) := funext hsymm
  rw [hfun_eq, E_smul, hcomp] at hsum
  linarith

private lemma fc_eq_zero_of_not_mem_activeSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {S : Finset ι} {i : ι} (hiS : i ∈ S) (hi : i ∉ activeSet f) :
    fc f S = 0 := by
  have hna : ∀ x, f (Function.update x i true) = f (Function.update x i false) := by
    intro x
    by_contra hne
    apply hi
    simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x, hne⟩
  unfold fc
  rw [← Compression.E_secS i (fun x => f x * chi S x)]
  have hzero : secS i (fun x => f x * chi S x) = fun _ => 0 := by
    funext x
    unfold secS
    dsimp only
    have hchi : ∀ b : Bool, chi S (Function.update x i b) =
        sgn b * ∏ j ∈ S.erase i, sgn (x j) := by
      intro b
      unfold chi
      rw [← Finset.mul_prod_erase S _ hiS, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hna x, hchi true, hchi false]
    simp [sgn]
  rw [hzero, E_const]

private lemma eq_of_eq_on_activeSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {x y : ι → Bool} (hxy : ∀ i ∈ activeSet f, x i = y i) :
    f x = f y := by
  rw [fourier_expansion f x, fourier_expansion f y]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S ⊆ activeSet f
  · congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [hxy i (hS hi)]
  · obtain ⟨i, hiS, hiA⟩ := Finset.not_subset.mp hS
    rw [fc_eq_zero_of_not_mem_activeSet hiS hiA, zero_mul, zero_mul]

/-- A Fourier character on projected coordinates is the character on their image. -/
lemma chi_comp_proj {α β : Type*}
    (emb : α ↪ β) (U : Finset α) (x : β → Bool) :
    chi U (fun a => x (emb a)) = chi (U.map emb) x := by
  unfold chi
  rw [Finset.prod_map]

private lemma E_chi_eq {β : Type*} [Fintype β] [DecidableEq β] (S : Finset β) :
    E (chi S) = if S = ∅ then 1 else 0 := by
  have h := E_chi_mul_chi S ∅
  simpa only [chi_empty, mul_one] using h

private lemma E_comp_proj {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (emb : α ↪ β) (g : (α → Bool) → ℝ) :
    E (fun x : β → Bool => g (fun a => x (emb a))) = E g := by
  have hg : (fun x : β → Bool => g (fun a => x (emb a))) =
      fun x => ∑ U : Finset α, fc g U * chi (U.map emb) x := by
    funext x
    rw [fourier_expansion g (fun a => x (emb a))]
    exact Finset.sum_congr rfl fun U _ => by rw [chi_comp_proj]
  rw [hg, E_sum]
  simp_rw [E_smul, E_chi_eq, Finset.map_eq_empty]
  simp [fc_empty]

private lemma T_sum {ι γ : Type*} [Fintype ι] [DecidableEq ι] (ρ : ℝ) (s : Finset γ)
    (F : γ → (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (fun y => ∑ c ∈ s, F c y) x = ∑ c ∈ s, T ρ (F c) x := by
  unfold T
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma T_comp_proj {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (emb : α ↪ β) (ρ : ℝ) (g : (α → Bool) → ℝ) (x : β → Bool) :
    T ρ (fun y : β → Bool => g (fun a => y (emb a))) x = T ρ g (fun a => x (emb a)) := by
  have hg : (fun y : β → Bool => g (fun a => y (emb a))) =
      fun y => ∑ U : Finset α, fc g U * chi (U.map emb) y := by
    funext y
    rw [fourier_expansion g (fun a => y (emb a))]
    exact Finset.sum_congr rfl fun U _ => by rw [chi_comp_proj]
  rw [hg, T_sum, T_eq_sum_fc]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [T_smul, T_chi, Finset.card_map, ← chi_comp_proj]
  ring

private def eval8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (x : Fin 3 → Bool) : Bool :=
  match x 0, x 1, x 2 with
  | false, false, false => b0
  | true,  false, false => b1
  | false, true,  false => b2
  | true,  true,  false => b3
  | false, false, true  => b4
  | true,  false, true  => b5
  | false, true,  true  => b6
  | true,  true,  true  => b7

private def mono8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Bool :=
  (!b0 || b1) && (!b0 || b2) && (!b0 || b4) &&
  (!b1 || b3) && (!b1 || b5) &&
  (!b2 || b3) && (!b2 || b6) &&
  (!b4 || b5) && (!b4 || b6) &&
  (!b3 || b7) && (!b5 || b7) && (!b6 || b7)

private lemma classify_mono8 :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      mono8 b0 b1 b2 b3 b4 b5 b6 b7 = true →
      (∀ x : Fin 3 → Bool, eval8 b0 b1 b2 b3 b4 b5 b6 b7 x = false) ∨
      (∀ x : Fin 3 → Bool, eval8 b0 b1 b2 b3 b4 b5 b6 b7 x = true) ∨
      (∃ i : Fin 3, ∀ x : Fin 3 → Bool, eval8 b0 b1 b2 b3 b4 b5 b6 b7 x = x i) ∨
      (∃ idx : Fin 7, ∃ σ : Equiv.Perm (Fin 3),
        ∀ x : Fin 3 → Bool, eval8 b0 b1 b2 b3 b4 b5 b6 b7 x =
          decide (code3 (fun k => x (σ k)) ∈ baseSets idx)) := by
  decide

private def pt3 (b0 b1 b2 : Bool) : Fin 3 → Bool := ![b0, b1, b2]

private lemma pt3_le {b0 b1 b2 c0 c1 c2 : Bool} (h0 : b0 ≤ c0) (h1 : b1 ≤ c1) (h2 : b2 ≤ c2) :
    pt3 b0 b1 b2 ≤ pt3 c0 c1 c2 := by
  intro i
  fin_cases i <;> assumption

private lemma eq_pt3 (x : Fin 3 → Bool) : pt3 (x 0) (x 1) (x 2) = x := by
  funext i
  fin_cases i <;> rfl

open Classical in
private lemma sgn_decide_eq {v : ℝ} (hv : v = 1 ∨ v = -1) :
    sgn (decide (v = 1)) = v := by
  rcases hv with rfl | rfl <;> norm_num [sgn]

private lemma imp_of_sgn_le {a b : Bool} (h : sgn a ≤ sgn b) : (!a || b) = true := by
  cases a <;> cases b <;> first | rfl | norm_num [sgn] at h

private lemma classify_fin3_mono {g : (Fin 3 → Bool) → ℝ} (hB : IsBoolean g) (hmono : Monotone g) :
    (∀ x, g x = -1) ∨ (∀ x, g x = 1) ∨ (∃ i : Fin 3, ∀ x, g x = sgn (x i)) ∨
      (∃ idx : Fin 7, ∃ σ : Equiv.Perm (Fin 3),
        ∀ x, g x = baseFun (baseSets idx) (fun k => x (σ k))) := by
  classical
  let b (b0 b1 b2 : Bool) : Bool := decide (g (pt3 b0 b1 b2) = 1)
  have hb_sgn : ∀ b0 b1 b2, sgn (b b0 b1 b2) = g (pt3 b0 b1 b2) :=
    fun b0 b1 b2 => sgn_decide_eq (hB (pt3 b0 b1 b2))
  have h_edge : ∀ {b0 b1 b2 c0 c1 c2 : Bool}, b0 ≤ c0 → b1 ≤ c1 → b2 ≤ c2 →
      (!b b0 b1 b2 || b c0 c1 c2) = true := by
    intro b0 b1 b2 c0 c1 c2 h0 h1 h2
    apply imp_of_sgn_le
    rw [hb_sgn, hb_sgn]
    exact hmono (pt3_le h0 h1 h2)
  have hmono8 : mono8 (b false false false) (b true false false) (b false true false)
      (b true true false) (b false false true) (b true false true)
      (b false true true) (b true true true) = true := by
    unfold mono8
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      exact h_edge (by decide) (by decide) (by decide)
  have hgx : ∀ x : Fin 3 → Bool,
      g x = sgn (eval8 (b false false false) (b true false false) (b false true false)
        (b true true false) (b false false true) (b true false true)
        (b false true true) (b true true true) x) := by
    intro x
    conv_lhs => rw [← eq_pt3 x, ← hb_sgn (x 0) (x 1) (x 2)]
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp [eval8, h0, h1, h2]
  rcases classify_mono8 _ _ _ _ _ _ _ _ hmono8 with h1 | h2 | ⟨i, hi⟩ | ⟨idx, σ, hidx⟩
  · left; intro x; rw [hgx x, h1 x]; rfl
  · right; left; intro x; rw [hgx x, h2 x]; rfl
  · right; right; left; exact ⟨i, fun x => by rw [hgx x, hi x]⟩
  · right; right; right
    refine ⟨idx, σ, fun x => ?_⟩
    rw [hgx x, hidx x]
    unfold baseFun sgn
    split_ifs <;> simp_all

private lemma E_G_dictator_fin3 {ρ : ℝ} (hρ : |ρ| ≤ 1) (i : Fin 3) :
    E (fun x : Fin 3 → Bool => G ((1 + T ρ (fun y => sgn (y i)) x) / 2)) = psi ρ := by
  have hcomp := E_comp_not (fun x : Fin 3 → Bool => G ((1 + T ρ (fun y => sgn (y i)) x) / 2))
  have hsum := E_add (fun x : Fin 3 → Bool => G ((1 + T ρ (fun y => sgn (y i)) x) / 2))
    (fun x : Fin 3 → Bool => G ((1 + T ρ (fun y => sgn (y i)) (fun j => !x j)) / 2))
  obtain ⟨hρl, hρu⟩ := abs_le.mp hρ
  have hpt : ∀ x : Fin 3 → Bool,
      G ((1 + T ρ (fun y => sgn (y i)) x) / 2) +
        G ((1 + T ρ (fun y => sgn (y i)) (fun j => !x j)) / 2) = 2 * psi ρ := by
    intro x
    rw [T_sgn, T_sgn]
    have hp0 : 0 ≤ (1 + ρ) / 2 := by linarith
    have hp1 : (1 + ρ) / 2 ≤ 1 := by linarith
    have hG := G_add_symm hp0 hp1
    have h1 : 1 - (1 + ρ) / 2 = (1 - ρ) / 2 := by ring
    have h2 : 2 * ((1 + ρ) / 2) - 1 = ρ := by ring
    rw [h1, h2] at hG
    cases hx : x i <;> simp only [Bool.not_true, Bool.not_false, sgn, ite_true, Bool.false_eq_true,
      ite_false, mul_one, mul_neg]
    · rw [show (1 + -ρ) / 2 = (1 - ρ) / 2 by ring, add_comm, hG]
    · rw [show (1 + -ρ) / 2 = (1 - ρ) / 2 by ring, hG]
  have hfun_eq : (fun x : Fin 3 → Bool =>
      G ((1 + T ρ (fun y => sgn (y i)) x) / 2) +
        G ((1 + T ρ (fun y => sgn (y i)) (fun j => !x j)) / 2)) = fun _ => 2 * psi ρ :=
    funext hpt
  rw [hfun_eq, E_const, hcomp] at hsum
  linarith

/-- (M) Lemma 9.11 (l. 3051-3078): the seven-function inequality `BaseReduced c` implies the full
three-coordinate base case (S4) (`BaseCase c`). -/
theorem baseCase_of_reduced {c : Cell} (hs : CellSane c) (hb : BaseReduced c) :
    BaseCase.{u} c := by
  have _ := hs
  intro ι _ _ f ρ hρ hB hmono hcard
  obtain ⟨hρ0, hρ1, hDr0, hDr1⟩ := hρ
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1.le⟩
  classical
  let α := {i : ι // i ∈ activeSet f}
  have hcard_α : Fintype.card α ≤ Fintype.card (Fin 3) := by
    simpa [α, Fintype.card_coe] using hcard
  obtain ⟨emb3⟩ := Function.Embedding.nonempty_of_card_le hcard_α
  let emb_ι : α ↪ ι := Function.Embedding.subtype _
  let lift_ι (y : α → Bool) : ι → Bool :=
    fun i => if h : i ∈ activeSet f then y ⟨i, h⟩ else false
  let f_α (y : α → Bool) : ℝ := f (lift_ι y)
  have hf_eq : f = fun x : ι → Bool => f_α (fun a => x (emb_ι a)) := by
    funext x
    apply eq_of_eq_on_activeSet
    intro i hi
    simp [lift_ι, hi, emb_ι]
    rfl
  let f3 (z : Fin 3 → Bool) : ℝ := f_α (fun a => z (emb3 a))
  have hB3 : IsBoolean f3 := fun z => hB (lift_ι (fun a => z (emb3 a)))
  have hmono3 : Monotone f3 := by
    intro z1 z2 hz
    apply hmono
    intro i
    dsimp [lift_ι]
    split_ifs with hi
    · exact hz (emb3 ⟨i, hi⟩)
    · exact le_rfl
  have hEf : E f = E f3 := by
    rw [hf_eq, E_comp_proj emb_ι f_α, ← E_comp_proj emb3 f_α]
  have hEG : E (fun x : ι → Bool => G ((1 + T ρ f x) / 2)) =
      E (fun z : Fin 3 → Bool => G ((1 + T ρ f3 z) / 2)) := by
    have hTf : ∀ x : ι → Bool, T ρ f x = T ρ f_α (fun a => x (emb_ι a)) := by
      intro x
      conv_lhs => rw [hf_eq]
      exact T_comp_proj emb_ι ρ f_α x
    have hTf3 : ∀ z : Fin 3 → Bool, T ρ f3 z = T ρ f_α (fun a => z (emb3 a)) :=
      fun z => T_comp_proj emb3 ρ f_α z
    simp_rw [hTf, hTf3]
    rw [E_comp_proj emb_ι (fun y => G ((1 + T ρ f_α y) / 2)),
      E_comp_proj emb3 (fun y => G ((1 + T ρ f_α y) / 2))]
  let lift3 (y : α → Bool) : Fin 3 → Bool :=
    fun k => if h : ∃ a : α, emb3 a = k then y (Classical.choose h) else false
  have hproj_lift3 : ∀ y : α → Bool, (fun a => lift3 y (emb3 a)) = y := by
    intro y
    funext a
    have hex : ∃ a' : α, emb3 a' = emb3 a := ⟨a, rfl⟩
    dsimp [lift3]
    rw [dite_eq_left hex, emb3.injective (Classical.choose_spec hex)]
  have hf_via_f3 : ∀ x : ι → Bool, f x = f3 (lift3 (fun a => x (emb_ι a))) := by
    intro x
    conv_lhs => rw [hf_eq]
    exact congr_arg f_α (hproj_lift3 (fun a => x (emb_ι a))).symm
  rcases classify_fin3_mono hB3 hmono3 with hneg1 | hpos1 | ⟨k, hk⟩ | ⟨idx, σ, hidx⟩
  · have hf3_eq : f3 = fun _ => -1 := funext hneg1
    have hconst : IsConst f := by
      intro x y
      rw [hf_via_f3 x, hf_via_f3 y, hf3_eq]
    have hle : psi ρ * Bhat c (E f) ≤ E (fun x => G ((1 + T ρ f x) / 2)) := by
      rw [hEf, hEG, hf3_eq, E_const, Bhat_neg_one, mul_zero]
      simp_rw [T_const, show (1 + (-1 : ℝ)) / 2 = 0 by ring, G_zero, E_const]
      exact le_rfl
    exact ⟨hle, fun h _ => absurd hconst h⟩
  · have hf3_eq : f3 = fun _ => 1 := funext hpos1
    have hconst : IsConst f := by
      intro x y
      rw [hf_via_f3 x, hf_via_f3 y, hf3_eq]
    have hle : psi ρ * Bhat c (E f) ≤ E (fun x => G ((1 + T ρ f x) / 2)) := by
      rw [hEf, hEG, hf3_eq, E_const, Bhat_one, mul_zero]
      simp_rw [T_const, show (1 + (1 : ℝ)) / 2 = 1 by ring, G_one, E_const]
      exact le_rfl
    exact ⟨hle, fun h _ => absurd hconst h⟩
  · have hf3_eq : f3 = fun z => sgn (z k) := funext hk
    have hk_range : ∃ a : α, emb3 a = k := by
      by_contra hno
      have hz : (fun a => (Function.update (fun _ : Fin 3 => false) k true) (emb3 a)) =
          (fun a => (fun _ : Fin 3 => false) (emb3 a)) := by
        funext a
        exact Function.update_of_ne (fun h => hno ⟨a, h⟩) true (fun _ : Fin 3 => false)
      have heq : f3 (Function.update (fun _ : Fin 3 => false) k true) = f3 (fun _ => false) := by
        dsimp [f3]; rw [hz]
      rw [hf3_eq] at heq
      norm_num [sgn] at heq
    obtain ⟨a, rfl⟩ := hk_range
    have hdict : IsDictator f := by
      refine ⟨a.val, Or.inl fun x => ?_⟩
      rw [hf_via_f3 x, hf3_eq]
      dsimp only
      have h1 := congr_fun (hproj_lift3 (fun a' => x (emb_ι a'))) a
      rw [h1]
      rfl
    have hle : psi ρ * Bhat c (E f) ≤ E (fun x => G ((1 + T ρ f x) / 2)) := by
      rw [hEf, hEG, hf3_eq, E_sgn, Bhat_zero, mul_one, E_G_dictator_fin3 hρ_abs]
    exact ⟨hle, fun _ h => absurd hdict h⟩
  · have hf3_eq : f3 = fun z => baseFun (baseSets idx) (fun k => z (σ.toEmbedding k)) :=
      funext hidx
    have hEf_idx : E f3 = E (baseFun (baseSets idx)) := by
      rw [hf3_eq, E_comp_proj σ.toEmbedding]
    have hEG_idx : E (fun z => G ((1 + T ρ f3 z) / 2)) =
        E (fun z => G ((1 + T ρ (baseFun (baseSets idx)) z) / 2)) := by
      have hT : ∀ z, T ρ f3 z = T ρ (baseFun (baseSets idx)) (fun k => z (σ.toEmbedding k)) := by
        intro z; rw [hf3_eq]; exact T_comp_proj σ.toEmbedding ρ (baseFun (baseSets idx)) z
      simp_rw [hT]
      exact E_comp_proj σ.toEmbedding
        (fun y => G ((1 + T ρ (baseFun (baseSets idx)) y) / 2))
    have hred := hb (Spec.D ρ) hDr0 hDr1 idx
    dsimp only at hred
    rw [rhoOf_D hρ0.le hρ1.le] at hred
    have hpsi : Spec.D ρ - 1 = psi ρ := rfl
    rw [hpsi, ← hEf_idx, ← hEf, ← hEG_idx, ← hEG] at hred
    exact ⟨hred.le, fun _ _ => hred⟩

end QStab.Sec9
