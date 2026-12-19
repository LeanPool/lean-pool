/-
Copyright (c) 2026 danil179. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: danil179
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import LeanPool.GraphCounting.RoughPart
public import LeanPool.GraphCounting.Spectral

/-!
Tier 1, item 3 of the Gemini verification blueprint: `divisor_isolation` consequences,
`spectral_factorization` and the parity lemmas (Section 4.2 of the document).

Zones for parameters `2 ≤ A ≤ U ≤ N` with `U ≤ A · Y`:
  small `d ∈ [1, A]`, middle `d ∈ (A, U]` (grouped by `Y`-rough part), huge `d ∈ (U, N]`.
For `d` in the middle zone, `D_d(λ) = D_d(λ_huge) + D_d(λ_{C_r(d)})`; for `d` in the huge zone,
`D_d(λ) = D_d(λ_huge)`.  Hence the spectral exponent splits into independent grouped terms, each of
which is an even integer.
-/

@[expose] public section

open Finset

namespace GraphProof

/-- Restriction of a multiplicity function to the cycle lengths satisfying `P`. -/
def restrict (m : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P] (k : ℕ) : ℕ :=
  if P k then m k else 0

/-- The multiplicities of the huge parts (`k > U`). -/
def hugePart (U : ℕ) (m : ℕ → ℕ) : ℕ → ℕ := restrict m (U < ·)

/-- The multiplicities of the middle block containing `d`: parts `k ≤ U` with `r_Y(k) = r_Y(d)`. -/
def blockPart (Y U d : ℕ) (m : ℕ → ℕ) : ℕ → ℕ :=
  restrict m (fun k => k ≤ U ∧ roughPart Y k = roughPart Y d)

theorem D_add_restrict (N : ℕ) (m : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P] (d : ℕ) :
    D N m d = D N (restrict m P) d + D N (restrict m (fun k => ¬ P k)) d := by
  unfold D restrict
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : P k <;> simp [h]

/-- Huge zone: if `d > U`, only parts `k > U` are divisible by `d`. -/
theorem D_huge {N U d : ℕ} (m : ℕ → ℕ) (hd : U < d) : D N m d = D N (hugePart U m) d := by
  unfold D hugePart restrict
  refine sum_congr rfl fun k hk => ?_
  rw [mem_filter, mem_Icc] at hk
  obtain ⟨⟨hk1, -⟩, hdk⟩ := hk
  have : d ≤ k := Nat.le_of_dvd (by omega) hdk
  simp [show U < k by omega]

/-- Middle zone (uses Corollary 4.2): `D_d(λ) = D_d(λ_huge) + D_d(λ_{C_r(d)})`. -/
theorem D_middle {N Y U A d : ℕ} (m : ℕ → ℕ) (hd : d ≠ 0) (hAd : A < d) (hA : U ≤ A * Y) :
    D N m d = D N (hugePart U m) d + D N (blockPart Y U d m) d := by
  unfold D hugePart blockPart restrict
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_filter, mem_Icc] at hk
  obtain ⟨⟨hk1, -⟩, hdk⟩ := hk
  by_cases hU : U < k
  · simp [hU, show ¬ k ≤ U by omega]
  · have hkU : k ≤ U := by omega
    have hblk := divisor_isolation hd (by omega) hdk hAd hkU hA
    simp [hU, hkU, hblk]

/-- **Spectral factorization (Section 4.2).** -/
theorem spectral_factorization {N Y U A : ℕ} (m : ℕ → ℕ) (hAU : A ≤ U) (hUN : U ≤ N)
    (hA : U ≤ A * Y) :
    ∑ d ∈ Icc 1 N, d.totient * D N m d ^ 2 =
      ∑ d ∈ Icc 1 A, d.totient * D N m d ^ 2 +
      ∑ d ∈ Ioc A U, d.totient * (D N (hugePart U m) d + D N (blockPart Y U d m) d) ^ 2 +
      ∑ d ∈ Ioc U N, d.totient * D N (hugePart U m) d ^ 2 := by
  have hI : ∀ n, Icc 1 n = Ioc 0 n := fun n => by
    ext x; simp only [mem_Icc, mem_Ioc]; omega
  rw [hI N, hI A, ← sum_Ioc_consecutive _ (Nat.zero_le A) (hAU.trans hUN),
    ← sum_Ioc_consecutive _ hAU hUN, add_assoc]
  congr 2
  · refine sum_congr rfl fun d hd => ?_
    rw [mem_Ioc] at hd
    rw [D_middle m (by omega) hd.1 hA]
  · refine sum_congr rfl fun d hd => ?_
    rw [mem_Ioc] at hd
    rw [D_huge m hd.1]

/-- Parity guard: `−a + b + a² + b²` is even. -/
theorem parity_guard (a b : ℤ) : Even (-a + b + a ^ 2 + b ^ 2) := by
  have h : -a + b + a ^ 2 + b ^ 2 = (a - 1) * ((a - 1) + 1) + b * (b + 1) := by ring
  rw [h]
  exact (Int.even_mul_succ_self _).add (Int.even_mul_succ_self _)

/-- `φ(d)` is even for `d ≥ 3`. -/
theorem totient_even_of_three_le {d : ℕ} (hd : 3 ≤ d) : Even d.totient :=
  Nat.totient_even (by omega)

/-- A sum of `φ(d) · X_d²` over `d ≥ 3` is even. -/
theorem even_sum_totient_mul (s : Finset ℕ) (hs : ∀ d ∈ s, 3 ≤ d) (X : ℕ → ℤ) :
    Even (∑ d ∈ s, (d.totient : ℤ) * X d ^ 2) := by
  refine Finset.sum_induction _ (fun x : ℤ => Even x) (fun a b ha hb => ha.add hb) Even.zero ?_
  intro d hd
  have h : Even (d.totient : ℤ) := by exact_mod_cast totient_even_of_three_le (hs d hd)
  exact h.mul_right _

/-- The small-zone grouped exponent `−D₁ + D₂ + ∑_{d ≤ A} φ(d) D_d²` is even when `A ≥ 2`. -/
theorem small_zone_even (A : ℕ) (hA : 2 ≤ A) (X : ℕ → ℤ) :
    Even (-X 1 + X 2 + ∑ d ∈ Icc 1 A, (d.totient : ℤ) * X d ^ 2) := by
  have hset : Icc 1 A = insert 1 (insert 2 (Icc 3 A)) := by
    ext d; simp only [mem_Icc, mem_insert]; omega
  have h1 : (1 : ℕ) ∉ insert 2 (Icc 3 A) := by simp
  have h2 : (2 : ℕ) ∉ Icc 3 A := by simp
  rw [hset, sum_insert h1, sum_insert h2, Nat.totient_one, Nat.totient_two]
  have h3 := even_sum_totient_mul (Icc 3 A) (fun d hd => (mem_Icc.mp hd).1) X
  have hp := parity_guard (X 1) (X 2)
  convert hp.add h3 using 1
  push_cast
  ring

/-- **Grouped spectral exponent.** For `2 ≤ A ≤ U ≤ N` and `U ≤ A · Y`,
`2 c(λ) = S_small + S_middle + S_huge` where each group is an even integer, `S_middle` only couples
each middle divisor to the huge part and to its own block, and `S_huge` only sees the huge part. -/
theorem grouped_exponent {N Y U A : ℕ} (m : ℕ → ℕ) (hA2 : 2 ≤ A) (hAU : A ≤ U) (hUN : U ≤ N)
    (hA : U ≤ A * Y) :
    let S_small : ℤ := -D N m 1 + D N m 2 + ∑ d ∈ Icc 1 A, (d.totient : ℤ) * (D N m d : ℤ) ^ 2
    let S_middle : ℤ := ∑ d ∈ Ioc A U,
      (d.totient : ℤ) * ((D N (hugePart U m) d : ℤ) + D N (blockPart Y U d m) d) ^ 2
    let S_huge : ℤ := ∑ d ∈ Ioc U N, (d.totient : ℤ) * (D N (hugePart U m) d : ℤ) ^ 2
    (2 * cClassical N m : ℤ) = S_small + S_middle + S_huge ∧
      Even S_small ∧ Even S_middle ∧ Even S_huge := by
  intro S_small S_middle S_huge
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := congrArg (Nat.cast : ℕ → ℤ) (spectral_factorization (Y := Y) m hAU hUN hA)
    push_cast at h
    rw [spectral_orbit_eq_classical, h]
    simp only [S_small, S_middle, S_huge]
    ring
  · simp only [S_small]
    exact small_zone_even A hA2 (fun d => (D N m d : ℤ))
  · simp only [S_middle]
    exact even_sum_totient_mul _ (fun d hd => by rw [mem_Ioc] at hd; omega)
      (fun d => (D N (hugePart U m) d : ℤ) + D N (blockPart Y U d m) d)
  · simp only [S_huge]
    exact even_sum_totient_mul _ (fun d hd => by rw [mem_Ioc] at hd; omega)
      (fun d => (D N (hugePart U m) d : ℤ))

end GraphProof
