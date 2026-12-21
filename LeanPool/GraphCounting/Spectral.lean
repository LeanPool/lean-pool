/-
Copyright (c) 2026 danil179. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: danil179
-/
module

public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Tier 1, item 1 of the Gemini verification blueprint: `spectral_orbit_eq_classical`.

For a cycle type given by multiplicities `m k` (number of `k`-cycles, only `k ∈ [1, N]` matter), let
  `D_d = ∑_{k ∈ [1,N], d ∣ k} m k`.
The classical Redfield–Pólya count of edge orbits
  `c = ∑_k m_k ⌊k/2⌋ + ∑_k C(m_k, 2) k + ∑_{j<k} m_j m_k gcd(j,k)`
satisfies the spectral identity
  `2 c = ∑_{d=1}^N φ(d) D_d² − D_1 + D_2`.
-/

@[expose] public section

open Finset

namespace GraphProof

/-- `D N m d = ∑_{k ∈ [1,N], d ∣ k} m k`: number of cycles whose length is divisible by `d`. -/
def D (N : ℕ) (m : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ k ∈ (Icc 1 N).filter (d ∣ ·), m k

/-- The off-diagonal index set `{(j, k) ∈ [1,N]² : j < k}`. -/
def offDiag (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun p => p.1 < p.2)

/-- Classical Redfield–Pólya exponent: number of orbits on unordered vertex pairs. -/
def cClassical (N : ℕ) (m : ℕ → ℕ) : ℕ :=
  ∑ k ∈ Icc 1 N, (m k * (k / 2) + (m k).choose 2 * k) +
    ∑ p ∈ offDiag N, m p.1 * m p.2 * Nat.gcd p.1 p.2

/-- Gauss's totient identity, summed: `∑_d φ(d) D_d² = ∑_{j,k} gcd(j,k) m_j m_k`. -/
theorem sum_totient_mul_D_sq (N : ℕ) (m : ℕ → ℕ) :
    ∑ d ∈ Icc 1 N, d.totient * D N m d ^ 2 =
      ∑ j ∈ Icc 1 N, ∑ k ∈ Icc 1 N, Nat.gcd j k * (m j * m k) := by
  -- for `j, k ∈ [1,N]`, the common divisors in `[1,N]` are exactly the divisors of `gcd j k`
  have key : ∀ j ∈ Icc 1 N, ∀ k ∈ Icc 1 N,
      ∑ d ∈ (Icc 1 N).filter (fun d => d ∣ j ∧ d ∣ k), d.totient = Nat.gcd j k := by
    intro j hj k hk
    rw [mem_Icc] at hj hk
    have hg0 : Nat.gcd j k ≠ 0 := (Nat.gcd_pos_of_pos_left k (by omega)).ne'
    have hset : (Icc 1 N).filter (fun d => d ∣ j ∧ d ∣ k) = (Nat.gcd j k).divisors := by
      ext d
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨-, h1, h2⟩
        exact ⟨Nat.dvd_gcd h1 h2, hg0⟩
      · rintro ⟨hd, -⟩
        have hdg : d ≤ Nat.gcd j k := Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) hd
        have hgj : Nat.gcd j k ≤ j := Nat.gcd_le_left k (by omega)
        refine ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hg0), by omega⟩, ?_, ?_⟩
        · exact hd.trans (Nat.gcd_dvd_left j k)
        · exact hd.trans (Nat.gcd_dvd_right j k)
    rw [hset, Nat.sum_totient]
  have step : ∀ d, d.totient * D N m d ^ 2 =
      ∑ j ∈ Icc 1 N, ∑ k ∈ Icc 1 N,
        if d ∣ j ∧ d ∣ k then d.totient * (m j * m k) else 0 := by
    intro d
    rw [D, sum_filter, sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases hj : d ∣ j <;> by_cases hk : d ∣ k <;> simp [hj, hk]
  simp_rw [step]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [← sum_filter, ← sum_mul, key j hj k hk]

/-- Splitting a symmetric double sum into its diagonal and twice its strict upper triangle. -/
theorem sum_sum_symm (s : Finset ℕ) (f : ℕ → ℕ → ℕ) (hf : ∀ a b, f a b = f b a) :
    ∑ j ∈ s, ∑ k ∈ s, f j k =
      ∑ k ∈ s, f k k + 2 * ∑ p ∈ (s ×ˢ s).filter (fun p => p.1 < p.2), f p.1 p.2 := by
  rw [← sum_product' (f := f), ← sum_filter_add_sum_filter_not (s ×ˢ s) (fun p => p.1 < p.2),
    ← sum_filter_add_sum_filter_not ((s ×ˢ s).filter fun p => ¬ p.1 < p.2) (fun p => p.1 = p.2)]
  have hgt : ∑ p ∈ ((s ×ˢ s).filter fun p => ¬ p.1 < p.2).filter (fun p => ¬ p.1 = p.2), f p.1 p.2
      = ∑ p ∈ (s ×ˢ s).filter (fun p => p.1 < p.2), f p.1 p.2 := by
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.1.2, hp.1.1.1⟩, by omega⟩
    · intro p hp
      simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨⟨hp.1.2, hp.1.1⟩, by omega⟩, by omega⟩
    · intro p _; simp
    · intro p _; simp
    · intro p _; simp [hf p.1 p.2]
  have heq : ∑ p ∈ ((s ×ˢ s).filter fun p => ¬ p.1 < p.2).filter (fun p => p.1 = p.2), f p.1 p.2
      = ∑ k ∈ s, f k k := by
    refine sum_nbij' Prod.fst (fun k => (k, k)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product] at hp ⊢
      exact hp.1.1.1
    · intro k hk
      simp [hk]
    · intro p hp
      simp only [mem_filter, mem_product] at hp
      ext
      · rfl
      · exact hp.2
    · intro k _; rfl
    · intro p hp
      simp only [mem_filter, mem_product] at hp
      rw [hp.2]
  rw [hgt, heq]
  ring

/-- `2 · C(n,2) + n = n²`. -/
theorem two_mul_choose_two_add (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (n + 1).choose 2 = n.choose 2 + n := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
    rw [h]
    nlinarith [ih]

/-- Per-cycle-length identity: `2 (m ⌊k/2⌋ + C(m,2) k) + m = k m² + [2 ∣ k] m`. -/
theorem per_length (k m : ℕ) :
    2 * (m * (k / 2) + m.choose 2 * k) + m = k * (m * m) + (if 2 ∣ k then m else 0) := by
  have hc := two_mul_choose_two_add m
  obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hdiv : 2 * h / 2 = h := by omega
    rw [hdiv, ite_eq_left (dvd_mul_right 2 h), ← hc]
    ring
  · have hdiv : (2 * h + 1) / 2 = h := by omega
    have hnd : ¬ 2 ∣ 2 * h + 1 := by omega
    rw [hdiv, ite_eq_right hnd, ← hc]
    ring

/-- **Lemma 1.1, natural-number form.** `2 c + D_1 = ∑_d φ(d) D_d² + D_2`. -/
theorem spectral_orbit_nat (N : ℕ) (m : ℕ → ℕ) :
    2 * cClassical N m + D N m 1 = ∑ d ∈ Icc 1 N, d.totient * D N m d ^ 2 + D N m 2 := by
  have hsym : ∀ a b, Nat.gcd a b * (m a * m b) = Nat.gcd b a * (m b * m a) := by
    intro a b; rw [Nat.gcd_comm, mul_comm (m a)]
  rw [sum_totient_mul_D_sq, sum_sum_symm _ _ hsym]
  simp only [Nat.gcd_self]
  have hD1 : D N m 1 = ∑ k ∈ Icc 1 N, m k := by
    simp [D]
  have hD2 : D N m 2 = ∑ k ∈ Icc 1 N, if 2 ∣ k then m k else 0 := by
    rw [D, sum_filter]
  have hoff : ∑ p ∈ (Icc 1 N ×ˢ Icc 1 N).filter (fun p => p.1 < p.2),
      Nat.gcd p.1 p.2 * (m p.1 * m p.2) = ∑ p ∈ offDiag N, m p.1 * m p.2 * Nat.gcd p.1 p.2 := by
    refine sum_congr rfl fun p _ => by ring
  rw [hD1, hD2, hoff, cClassical]
  have hk : ∀ k ∈ Icc 1 N, 2 * (m k * (k / 2) + (m k).choose 2 * k) + m k
      = k * (m k * m k) + (if 2 ∣ k then m k else 0) := fun k _ => per_length k (m k)
  calc 2 * (∑ k ∈ Icc 1 N, (m k * (k / 2) + (m k).choose 2 * k) +
          ∑ p ∈ offDiag N, m p.1 * m p.2 * Nat.gcd p.1 p.2) + ∑ k ∈ Icc 1 N, m k
      = ∑ k ∈ Icc 1 N, (2 * (m k * (k / 2) + (m k).choose 2 * k) + m k) +
          2 * ∑ p ∈ offDiag N, m p.1 * m p.2 * Nat.gcd p.1 p.2 := by
        rw [mul_add, mul_sum, sum_add_distrib]; ring
    _ = ∑ k ∈ Icc 1 N, (k * (m k * m k) + (if 2 ∣ k then m k else 0)) +
          2 * ∑ p ∈ offDiag N, m p.1 * m p.2 * Nat.gcd p.1 p.2 := by
        rw [sum_congr rfl hk]
    _ = _ := by rw [sum_add_distrib]; ring

/-- **Lemma 1.1 (`spectral_orbit_eq_classical`).**
`2 · c_classical = ∑_{d=1}^N φ(d) D_d² − D_1 + D_2` (over `ℤ`). -/
theorem spectral_orbit_eq_classical (N : ℕ) (m : ℕ → ℕ) :
    (2 * cClassical N m : ℤ) =
      ∑ d ∈ Icc 1 N, (d.totient : ℤ) * (D N m d : ℤ) ^ 2 - D N m 1 + D N m 2 := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (spectral_orbit_nat N m)
  push_cast at h
  linarith

/-- Consequence: the spectral exponent is always even. -/
theorem spectral_exponent_even (N : ℕ) (m : ℕ → ℕ) :
    Even (∑ d ∈ Icc 1 N, (d.totient : ℤ) * (D N m d : ℤ) ^ 2 - D N m 1 + D N m 2) := by
  rw [← spectral_orbit_eq_classical]
  exact even_two_mul _

end GraphProof
