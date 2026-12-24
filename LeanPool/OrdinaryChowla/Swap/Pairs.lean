/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Disjoint pairs of comparable primes and rational swaps

Greedily take the least remaining prime and pair it if possible. Skipping
a prime at least doubles the least possible size of the next one, so the
total lost reciprocal mass is bounded by a geometric series.
-/

@[expose] public section

namespace Chowla.Swap
private theorem primes_large_sum (B n : ℕ) :
    ∃ t : Finset ℕ, (∀ p ∈ t, p.Prime ∧ B < p) ∧
      (n : ℝ) / 2 ≤ ∑ p ∈ t, (p : ℝ)⁻¹ := by
  induction n generalizing B with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ n ih =>
    let k := B + 1
    let s := (4 ^ (k.primesBelow.card + 1)).succ.primesBelow \ k.primesBelow
    have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ B < p := by
      obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hp
      have hprime := (Nat.mem_primesBelow.mp h₁).2
      exact ⟨hprime, Nat.lt_of_not_ge fun h =>
        h₂ (Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le h, hprime⟩)⟩
    have hsum : (1 : ℝ) / 2 ≤ ∑ p ∈ s, (p : ℝ)⁻¹ := by
      simpa only [one_div, s] using one_half_le_sum_primes_ge_one_div k
    obtain ⟨t, ht, hmass⟩ := ih (max B (s.sup id))
    have hdisj : Disjoint s t := by
      refine Finset.disjoint_left.mpr ?_
      intro p hp hp'
      have hsup : p ≤ s.sup id := Finset.le_sup (f := id) hp
      exact ((ht p hp').2.not_ge) (hsup.trans (le_max_right _ _))
    refine ⟨s ∪ t, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · exact hs p h
      · exact ⟨(ht p h).1, (le_max_left _ _).trans_lt (ht p h).2⟩
    · rw [Finset.sum_union hdisj, Nat.cast_succ]
      linarith

/-- A finite greedy matching. A skipped minimum `p` leaves only entries
greater than `2 * p`, so its cost is covered by the change in the final term. -/
private theorem select_pairs (t : Finset ℕ) (C : ℕ) (hC : 0 < C)
    (hmin : ∀ p ∈ t, C ≤ p) :
    ∃ s : Finset (ℕ × ℕ),
      (∀ a ∈ s, a.1 ∈ t ∧ a.2 ∈ t ∧ a.1 < a.2 ∧ a.2 ≤ 2 * a.1) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        Disjoint ({a.1, a.2} : Finset ℕ) {b.1, b.2}) ∧
      (∑ p ∈ t, (p : ℝ)⁻¹) ≤ 2 * (∑ a ∈ s, (a.1 : ℝ)⁻¹) + 2 * (C : ℝ)⁻¹ := by
  induction t using Finset.strongInductionOn generalizing C with
  | _ t ih =>
    by_cases ht : t.Nonempty
    · let p := t.min' ht
      have hp : p ∈ t := t.min'_mem ht
      have hp0 := hC.trans_le (hmin p hp)
      by_cases hpair : ∃ q ∈ t.erase p, q ≤ 2 * p
      · obtain ⟨q, hq, hle⟩ := hpair
        have hqt := Finset.mem_of_mem_erase hq
        have hlt : p < q := lt_of_le_of_ne (t.min'_le q hqt) (Finset.mem_erase.mp hq).1.symm
        let u := (t.erase p).erase q
        have hu : u ⊂ t :=
          Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _) (Finset.erase_ssubset hp)
        obtain ⟨s, hs, hd, hm⟩ := ih u hu C hC (fun r hr => hmin r (hu.1 hr))
        have avoids (a : ℕ × ℕ) (ha : a ∈ s) :
            Disjoint ({p, q} : Finset ℕ) {a.1, a.2} := by
          refine Finset.disjoint_left.mpr ?_
          intro x hx hx'
          have hxu : x ∈ u := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with rfl | rfl
            · exact (hs a ha).1
            · exact (hs a ha).2.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h
          · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hxu)).1 h
          · exact (Finset.mem_erase.mp hxu).1 h
        have hnew : (p, q) ∉ s := fun h =>
          Finset.notMem_erase p t (Finset.mem_of_mem_erase (hs (p, q) h).1)
        refine ⟨insert (p, q) s, ?_, ?_, ?_⟩
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact ⟨hp, hqt, hlt, hle⟩
          · exact ⟨hu.1 (hs a ha).1, hu.1 (hs a ha).2.1, (hs a ha).2.2⟩
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | ha <;>
            rcases Finset.mem_insert.mp hb with rfl | hb
          · exact (hab rfl).elim
          · exact avoids b hb
          · exact (avoids a ha).symm
          · exact hd a ha b hb hab
        · rw [← t.add_sum_erase _ hp, ← (t.erase p).add_sum_erase _ hq, Finset.sum_insert hnew]
          have hweight : (q : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ :=
            inv_anti₀ (by positivity) (by exact_mod_cast hlt.le)
          dsimp only
          unfold u at hm
          linarith only [hm, hweight]
      · have hnext (q : ℕ) (hq : q ∈ t.erase p) : 2 * p ≤ q :=
          le_of_not_ge fun h => hpair ⟨q, hq, h⟩
        obtain ⟨s, hs, hd, hm⟩ :=
          ih (t.erase p) (Finset.erase_ssubset hp) (2 * p) (by positivity) hnext
        refine ⟨s, ?_, hd, ?_⟩
        · intro a ha
          exact ⟨Finset.mem_of_mem_erase (hs a ha).1, Finset.mem_of_mem_erase (hs a ha).2.1,
            (hs a ha).2.2⟩
        · rw [← t.add_sum_erase _ hp]
          have hweight : (p : ℝ)⁻¹ ≤ (C : ℝ)⁻¹ :=
            inv_anti₀ (by positivity) (by exact_mod_cast hmin p hp)
          rw [Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev] at hm
          linarith only [hm, hweight]
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      refine ⟨∅, by simp, by simp, ?_⟩
      rw [Finset.sum_empty, Finset.sum_empty]
      positivity

/-- There are disjoint comparable prime pairs beyond any threshold whose
smaller members have arbitrarily large total reciprocal mass. -/
theorem exists_prime_pairs (B : ℕ) (K : ℝ) :
    ∃ s : Finset (ℕ × ℕ),
      (∀ a ∈ s, Nat.Prime a.1 ∧ Nat.Prime a.2 ∧ B < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ 2 * a.1) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        Disjoint ({a.1, a.2} : Finset ℕ) {b.1, b.2}) ∧
      K ≤ ∑ a ∈ s, (a.1 : ℝ)⁻¹ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * K + 4)
  obtain ⟨t, ht, hmass⟩ := primes_large_sum B n
  obtain ⟨s, hs, hd, hm⟩ := select_pairs t 1 Nat.one_pos (fun p hp => (ht p hp).1.pos)
  refine ⟨s, ?_, hd, ?_⟩
  · intro a ha
    obtain ⟨hp, hq, hlt, hle⟩ := hs a ha
    exact ⟨(ht a.1 hp).1, (ht a.2 hq).1, (ht a.1 hp).2, hlt, hle⟩
  · rw [Nat.cast_one, inv_one] at hm
    linarith only [hn, hmass, hm]

private theorem den_prime_ratio {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) :
    ((p : ℚ) / q).den = q := by
  have he := Rat.den_div_eq_of_coprime (a := (p : ℤ)) (b := (q : ℤ))
    (by exact_mod_cast hq.pos)
    (by simpa only [Int.natAbs_natCast] using (Nat.coprime_primes hp hq).mpr h)
  simpa only [Int.cast_natCast, Int.ofNat_inj] using he

/-- Large prime swaps send every site of a finite nonzero list outside
any fixed finite set. The reduced denominator of the ratio is the only
quantity that needs to be bounded. -/
theorem exists_swap_bound (J E : Finset ℚ) (hJ : 0 ∉ J) :
    ∃ B : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → B < p → B < q → p ≠ q →
      ∀ s ∈ J, (p : ℚ) / q * s ∉ E ∧ (q : ℚ) / p * s ∉ E := by
  let B := J.sup (fun s => E.sup (fun e => (e / s).den))
  have avoids (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqB : B < q) (hpq : p ≠ q)
      (s : ℚ) (hs : s ∈ J) : (p : ℚ) / q * s ∉ E := by
    intro he
    have hs0 : s ≠ 0 := fun h => hJ (h ▸ hs)
    have hden : (((p : ℚ) / q * s) / s).den ≤ B :=
      (Finset.le_sup (f := fun e => (e / s).den) he).trans
        (Finset.le_sup (f := fun z => E.sup (fun e => (e / z).den)) hs)
    rw [mul_div_cancel_right₀ _ hs0, den_prime_ratio hp hq hpq] at hden
    exact hqB.not_ge hden
  exact ⟨B, fun p q hp hq hpB hqB hne s hs =>
    ⟨avoids p q hp hq hqB hne s hs, avoids q p hq hp hpB hne.symm s hs⟩⟩

end Chowla.Swap
