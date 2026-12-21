/-
Copyright (c) 2026 danil179. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: danil179
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith

/-!
Tier 1, items 2–3 of the Gemini verification blueprint:
`rough_part_decoupling` (Lemma 4.1) and `divisor_isolation` (Corollary 4.2).

The `Y`-rough part `r_Y(k)` of `k` is the product of the prime powers `p ^ v_p(k)` with `p > Y`.
Lemma 4.1: if `k₁, k₂ ≤ U` have different `Y`-rough parts then `gcd(k₁, k₂) · (Y + 1) ≤ U`,
hence `gcd(k₁, k₂) < A` whenever `U ≤ A · Y`.  (The document states the weaker `gcd ≤ A`.)
-/

@[expose] public section

namespace GraphProof

/-- The `Y`-rough part of `k`: `∏_{p > Y} p ^ v_p(k)`. -/
def roughPart (Y k : ℕ) : ℕ :=
  (k.factorization.filter (fun p => Y < p)).prod (· ^ ·)

theorem factorization_roughPart (Y k : ℕ) :
    (roughPart Y k).factorization = k.factorization.filter (fun p => Y < p) := by
  apply Nat.factorization_prod_pow_eq_self
  intro p hp
  rw [Finsupp.support_filter, Finset.mem_filter, Nat.support_factorization] at hp
  exact Nat.prime_of_mem_primeFactors hp.1

/-- Different rough parts are witnessed by a prime `p > Y` with different valuations. -/
theorem exists_prime_of_roughPart_ne {Y k₁ k₂ : ℕ} (h : roughPart Y k₁ ≠ roughPart Y k₂) :
    ∃ p, p.Prime ∧ Y < p ∧ k₁.factorization p ≠ k₂.factorization p := by
  by_contra hcon
  push Not at hcon
  apply h
  unfold roughPart
  congr 1
  ext p
  simp only [Finsupp.filter_apply]
  split_ifs with hp
  · by_cases hpp : p.Prime
    · exact hcon p hpp hp
    · simp [Nat.factorization_eq_zero_of_not_prime _ hpp]
  · rfl

/-- Core estimate: if `v_p(k₂) < v_p(k₁)` for a prime `p > Y` then `gcd(k₁,k₂) · (Y+1) ≤ k₁`. -/
theorem gcd_mul_le_of_factorization_lt {Y k₁ k₂ p : ℕ} (h1 : k₁ ≠ 0) (h2 : k₂ ≠ 0)
    (hp : p.Prime) (hY : Y < p) (hlt : k₂.factorization p < k₁.factorization p) :
    Nat.gcd k₁ k₂ * (Y + 1) ≤ k₁ := by
  have hg0 : Nat.gcd k₁ k₂ ≠ 0 := (Nat.gcd_pos_of_pos_left k₂ (Nat.pos_of_ne_zero h1)).ne'
  obtain ⟨t, ht⟩ := Nat.gcd_dvd_left k₁ k₂
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact h1 (by simpa using ht)
  have hfac : k₁.factorization p = (Nat.gcd k₁ k₂).factorization p + t.factorization p := by
    conv_lhs => rw [ht]
    rw [Nat.factorization_mul hg0 ht0, Finsupp.add_apply]
  have hgp : (Nat.gcd k₁ k₂).factorization p = min (k₁.factorization p) (k₂.factorization p) := by
    rw [Nat.factorization_gcd h1 h2, Finsupp.inf_apply]
  rw [hgp, min_eq_right hlt.le] at hfac
  have hpt : p ∣ t := by
    rw [hp.dvd_iff_one_le_factorization ht0]
    omega
  have hpt' : p ≤ t := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hpt
  calc Nat.gcd k₁ k₂ * (Y + 1) ≤ Nat.gcd k₁ k₂ * t := Nat.mul_le_mul_left _ (by omega)
    _ = k₁ := ht.symm

/-- **Lemma 4.1 (Rough-Part Decoupling), sharp form.** -/
theorem rough_part_decoupling {Y U k₁ k₂ : ℕ} (h1 : k₁ ≠ 0) (h2 : k₂ ≠ 0)
    (hk1 : k₁ ≤ U) (hk2 : k₂ ≤ U) (h : roughPart Y k₁ ≠ roughPart Y k₂) :
    Nat.gcd k₁ k₂ * (Y + 1) ≤ U := by
  obtain ⟨p, hp, hY, hne⟩ := exists_prime_of_roughPart_ne h
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := gcd_mul_le_of_factorization_lt h2 h1 hp hY hlt
    rw [Nat.gcd_comm] at this
    exact this.trans hk2
  · exact (gcd_mul_le_of_factorization_lt h1 h2 hp hY hlt).trans hk1

/-- **Lemma 4.1 (document form).** If `U ≤ A · Y` then `gcd(k₁, k₂) < A` (in particular `≤ A`). -/
theorem rough_part_decoupling_A {Y U A k₁ k₂ : ℕ} (h1 : k₁ ≠ 0) (h2 : k₂ ≠ 0)
    (hk1 : k₁ ≤ U) (hk2 : k₂ ≤ U) (hA : U ≤ A * Y) (h : roughPart Y k₁ ≠ roughPart Y k₂) :
    Nat.gcd k₁ k₂ < A := by
  have key := rough_part_decoupling h1 h2 hk1 hk2 h
  have hU : 1 ≤ U := by omega
  by_contra hge
  push Not at hge
  -- gcd ≥ A ≥ 1 gives gcd (Y+1) ≥ A Y + A > A Y ≥ U
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with h0 | h0
    · rw [h0, zero_mul] at hA; omega
    · exact h0
  have : A * (Y + 1) ≤ Nat.gcd k₁ k₂ * (Y + 1) := Nat.mul_le_mul_right _ hge
  nlinarith

/-- `U ≤ ⌈U / Y⌉ · Y` for `Y > 0`, so the document's `A = max 2 ⌈U/Y⌉` satisfies `U ≤ A · Y`. -/
theorem le_ceilDiv_mul (U Y : ℕ) (hY : 0 < Y) : U ≤ (U + Y - 1) / Y * Y := by
  have h := Nat.lt_div_mul_add (a := U + Y - 1) hY
  generalize (U + Y - 1) / Y * Y = t at h ⊢
  omega

theorem le_docA_mul (U Y : ℕ) (hY : 0 < Y) : U ≤ max 2 ((U + Y - 1) / Y) * Y :=
  (le_ceilDiv_mul U Y hY).trans (Nat.mul_le_mul_right _ (le_max_right _ _))

/-- **Corollary 4.2 (Exact Divisor Isolation).** If `A < d`, `d ∣ k ≤ U` and `U ≤ A · Y`, then
`k` and `d` have the same `Y`-rough part (so `k` lies in the same middle block `C_r` as `d`). -/
theorem divisor_isolation {Y U A d k : ℕ} (hd : d ≠ 0) (hk : k ≠ 0) (hdk : d ∣ k)
    (hAd : A < d) (hkU : k ≤ U) (hA : U ≤ A * Y) : roughPart Y k = roughPart Y d := by
  by_contra hne
  have hdU : d ≤ U := (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hdk).trans hkU
  have := rough_part_decoupling_A hk hd hkU hdU hA hne
  rw [Nat.gcd_eq_right hdk] at this
  omega

end GraphProof
