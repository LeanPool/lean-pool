/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Rows.Band
public import LeanPool.OrdinaryChowla.Entropy.Fixed
import Mathlib.Tactic.Linarith

/-! # Arithmetic hypotheses for a fixed prefix and suffix -/

@[expose] public section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows
open Combine (otherMark)

variable {J : Type*} [Fintype J]

/-- All quantities refer to a single fixed tuple of suffix bins.
The common period M is used only for integration. Only the old
modulus m and the suffix modulus enter the public record. -/
structure Setting (M P H m : ℕ) [NeZero M] (b : J → Bin) (W : ℕ → ℝ)
    (B R δ : ℝ) : Prop where
  length : 8 ≤ H
  large : H < P
  separate : Fixed.Separate b
  band : (primes P).Nonempty
  band_missing : 1 / ((primes P).card : ℝ) ≤ δ
  band_bound : 1 + (2 * P : ℝ) / (primes P).card ≤ R
  cap : Fixed.cap b ≤ R
  lo : ∀ c, P ≤ Fixed.d b c
  hi : ∀ c, Fixed.d b c ≤ 3 * P
  lower : ∀ p ∈ Fixed.S b, H < p
  upper : ∀ p ∈ Fixed.S b, p < P
  base_dvd : m ∣ M
  suffix_dvd : Fixed.q b ∣ M
  prime_dvd : ∀ p ∈ primes P, p ∣ M
  suffix_cop : ∀ p ∈ Fixed.S b, m.Coprime p
  prime_cop : ∀ p ∈ primes P, m.Coprime p
  depends : Depends m W
  nonneg : ∀ n, 0 ≤ W n
  bound : ∀ n, W n ≤ B
  average : Haar.mean M W ≤ 1
  Wd : ∀ c n, W (Fixed.d b c * n) = W n
  Wp : ∀ p ∈ primes P, ∀ n, W (p * n) = W n

namespace Setting

variable {M P H m p : ℕ} [NeZero M] {b : J → Bin} {W : ℕ → ℝ}
variable {B R δ : ℝ} (s : Setting M P H m b W B R δ)
include s

theorem H_pos : 0 < H := by have := s.length; omega
theorem P_pos : 0 < P := s.H_pos.trans s.large
theorem m_pos : 0 < m := Nat.pos_of_dvd_of_pos s.base_dvd (NeZero.pos _)
theorem B_nonneg : 0 ≤ B := (s.nonneg 0).trans (s.bound _)
theorem R_nonneg : 0 ≤ R := (Fixed.cap_pos b).le.trans s.cap
theorem δ_nonneg : 0 ≤ δ := le_trans (by positivity) s.band_missing

theorem suffix_div {r : ℕ} (hr : r ∈ Fixed.S b) : r ∣ M :=
  (Fixed.prime_dvd_q _ hr).trans s.suffix_dvd

omit s [NeZero M] in
theorem d_dvd (b : J → Bin) (c : Fixed.Choice b) : Fixed.d b c ∣ Fixed.q b :=
  Finset.prod_dvd_prod_of_dvd (fun i => (c i).val) (fun i => (b i).q) (fun i _ => Erase.dvd_modulus
    (c i).property)

theorem prime_suffix (hp : p ∈ primes P) {r : ℕ} (hr : r ∈ Fixed.S b) : p.Coprime r :=
  (Nat.coprime_primes (mem_primes.mp hp).2 (Fixed.prime b hr)).mpr
    ((s.upper r hr).trans_le (mem_primes.mp hp).1.1).ne'

theorem composite_prime (c : Fixed.Choice b) (hp : p ∈ primes P) :
    (Fixed.d b c).Coprime p :=
  Nat.Coprime.prod_left fun i _ =>
    (s.prime_suffix hp (mem_biUnion.mpr ⟨i, mem_univ i, (c i).property⟩)).symm

theorem old_composite (c : Fixed.Choice b) : m.Coprime (Fixed.d b c) :=
  Nat.Coprime.prod_right fun i _ =>
    s.suffix_cop _ (mem_biUnion.mpr ⟨i, mem_univ i, (c i).property⟩)

theorem composite (c : Fixed.Choice b) : Geometry M (P * H) H (Fixed.d b c) m W B := by
  refine ⟨Nat.mul_pos s.P_pos s.H_pos, Fixed.d_pos b c, s.H_pos,
    Nat.mul_le_mul_right _ (s.lo c), ?_, s.base_dvd, (d_dvd b c).trans s.suffix_dvd,
    (s.old_composite c).symm, s.depends, s.nonneg, s.bound, s.average⟩
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (s.hi c)

theorem prime (hp : p ∈ primes P) : Geometry M (P * H) H p m W B := by
  obtain ⟨⟨hp₁, hp₂⟩, hprime⟩ := mem_primes.mp hp
  refine ⟨Nat.mul_pos s.P_pos s.H_pos, hprime.pos, s.H_pos,
    Nat.mul_le_mul_right _ hp₁, ?_, s.base_dvd, s.prime_dvd p hp,
    (s.prime_cop p hp).symm, s.depends, s.nonneg, s.bound, s.average⟩
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem U_aux (c : Fixed.Choice b) :
    Auxiliary M H (Fixed.d b c) m (Fixed.U b c) R δ := by
  have h := s.separate.U_density s.suffix_dvd c
  refine ⟨⟨h.nonneg, ?_, h.integral.le,
    (h.second_le (Fixed.U_le b c)).trans s.cap⟩, Fixed.off b c, Fixed.U_flags b c,
    fun _ hu => Fixed.prime _ (Fixed.off_subset b c hu),
    fun _ hu => s.lower _ (Fixed.off_subset b c hu),
    fun _ hu => s.length.trans (s.lower _ (Fixed.off_subset b c hu)).le,
    fun _ hu => (s.separate.off_coprime c hu).symm,
    fun _ hu => s.suffix_cop _ (Fixed.off_subset b c hu),
    fun _ hu => s.suffix_div (Fixed.off_subset b c hu)⟩
  rw [h.integral]
  exact sub_le_self _ s.δ_nonneg

theorem V_aux [DecidableEq J] (hp : p ∈ primes P) :
    Auxiliary M H p m (Fixed.V b) R δ := by
  have h := s.separate.V_density s.suffix_dvd
  refine ⟨⟨h.nonneg, ?_, h.integral.le,
    (s.separate.second_V s.suffix_dvd).trans s.cap⟩, Fixed.S b, s.separate.V_flags,
    fun _ hu => Fixed.prime _ hu, s.lower, fun _ hu => s.length.trans (s.lower _ hu).le,
    fun _ hu => s.prime_suffix hp hu, s.suffix_cop, fun _ hu => s.suffix_div hu⟩
  rw [h.integral]
  exact sub_le_self _ s.δ_nonneg

theorem top_aux (c : Fixed.Choice b) :
    Auxiliary M H (Fixed.d b c) m (top P) R δ := by
  have h := top_density s.band s.prime_dvd
  have hl (p) (hp : p ∈ primes P) := s.large.trans_le (mem_primes.mp hp).1.1
  refine ⟨⟨h.nonneg, ?_, h.integral.le,
    (top_second s.band s.prime_dvd).trans s.band_bound⟩, primes P, top_flags P,
    fun _ hu => (mem_primes.mp hu).2, hl, fun _ hu => s.length.trans (hl _ hu).le,
    fun _ hu => s.composite_prime c hu, s.prime_cop, s.prime_dvd⟩
  rw [h.integral]
  exact sub_le_self _ s.δ_nonneg

theorem other_aux (hp : p ∈ primes P) :
    Auxiliary M H p m (otherMark P p) R δ := by
  have h := other_mean hp s.prime_dvd
  have hl (r) (hr : r ∈ (primes P).erase p) :=
    s.large.trans_le (mem_primes.mp (mem_of_mem_erase hr)).1.1
  refine ⟨⟨other_nonneg _ _, ?_, ?_,
    (other_second hp s.prime_dvd).trans s.band_bound⟩, (primes P).erase p, other_flags P p,
    fun _ hu => (mem_primes.mp (mem_of_mem_erase hu)).2, hl,
    fun _ hu => s.length.trans (hl _ hu).le,
    fun _ hu => (Nat.coprime_primes (mem_primes.mp hp).2
      (mem_primes.mp (mem_of_mem_erase hu)).2).mpr (mem_erase.mp hu).1.symm,
    fun _ hu => s.prime_cop _ (mem_of_mem_erase hu),
    fun _ hu => s.prime_dvd _ (mem_of_mem_erase hu)⟩
  · rw [h]
    exact sub_le_sub le_rfl s.band_missing
  rw [h]
  exact sub_le_self _ (by positivity)

end Setting
end Chowla.Rows
