/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Dean, Haley Havard, Elizabeth
   Hawkins, Patch Heard, Andrew Lott, Alex Rice, "Notes and computations on forbidden
   differences", arXiv:2508.03650, https://arxiv.org/abs/2508.03650. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See the Lean Pool project card for the upstream source.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import LeanPool.ForbiddenDifferences.Defs
public import LeanPool.ForbiddenDifferences.LocalIntersectivity

import LeanPool.ForbiddenDifferences.NumberTheory.Equidistribution.Polynomial
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import LeanPool.ForbiddenDifferences.SquareShiftOne

/-!
# Shifted Primes and Compatibility of Exact Formulas with the Local Avoidance Conjecture

This module formalizes the remaining theoretical remarks in Sections 2 and 3 of `arXiv:2508.03650`:

1. **Local intersectivity of shifted primes** (Section 2, `prelim`):
   `ℙ - 1` and `ℙ + 1` are locally intersective (`isLocallyIntersective_primeSubOne`,
   `isLocallyIntersective_primeAddOne`), proved via Dirichlet's theorem on primes in arithmetic
   progressions, while every other integer shift `ℙ + k` (`k ∉ {-1, 1}`) fails to be locally
   intersective (`not_isLocallyIntersective_primeShift`, using a modulus `m = (|k| + 1) * |k|`
   or `m = 4`).
2. **Compatibility of exact formulas with the local avoidance conjecture** (`forms`):
   exact local avoidance counts `localAvoidanceMax primeSet 4 = 1`,
   `localAvoidanceMax (shiftSet posSquareSet 1) 3 = 1`, and the matching suprema
   `⨆ m : ℕ+, (localAvoidanceMax X m : ℝ) / m` and repaired
   `⨆ m : ℕ+, (localAvoidanceMaxRepaired X m : ℝ) / m` equaling `1 / 4` for `X = ℙ` and `1 / 3`
   for `X = S + 1`, together with `localAvoidanceMax (shiftSet posSquareSet 3) 3 = 0` and
   `localAvoidanceMax (shiftSet posSquareSet 3) 8 = 2`.

## Main declarations

- `isLocallyIntersective_primeSubOne`: `ℙ - 1` is locally intersective.
- `isLocallyIntersective_primeAddOne`: `ℙ + 1` is locally intersective.
- `not_isLocallyIntersective_primeShift`: `ℙ + k` is not locally intersective for `k ∉ {-1, 1}`.
- `localAvoidanceMax_primeSet_four`: `d_{ℙ}(4) = 1`.
- `iSup_localAvoidanceMax_primeSet_div`, `iSup_localAvoidanceMaxRepaired_primeSet_div`:
  `⨆ m : ℕ+, d_{ℙ}(m) / m = 1 / 4` (for both unguarded and repaired modular avoidance).
- `localAvoidanceMax_posSquareSet_add_one_three`: `d_{S + 1}(3) = 1`.
- `iSup_localAvoidanceMax_posSquareSet_add_one_div`,
  `iSup_localAvoidanceMaxRepaired_posSquareSet_add_one_div`: `⨆ m : ℕ+, d_{S + 1}(m) / m = 1 / 3`.
- `localAvoidanceMax_posSquareSet_add_three_three`: `d_{S + 3}(3) = 0`.
- `localAvoidanceMax_posSquareSet_add_three_eight`: `d_{S + 3}(8) = 2`.
- `hasNaturalDensity_irrationalTargetSet`: `δ(irrationalTargetSet α ∩ ℕ₊) = 2 / α`.
- `fibonacciDiffSet`, `isLocallyIntersective_fibonacciDiffSet`: local intersectivity of Fibonacci
  numbers.

## Source correspondence

Corresponds to `arXiv:2508.03650` (`ForbiddenDifferencesPaper4.tex`):
- Preliminaries (`prelim`): local intersectivity of `ℙ - 1`, `ℙ + 1`, and Fibonacci numbers; failure
  for shifts `ℙ + k` (`k ∉ {-1, 1}`); and natural density `2 / α` of the irrational target set.
- Exact formulas and estimates (`forms`): compatibility of `μ(ℙ) = 1 / 4` and `μ(S + 1) = 1 / 3`
  with the local avoidance conjecture (`locconj`), and the `S + 3` remark (`d_{S + 3}(8) = 2`,
  `1 / 4 ≤ μ(S + 3)`).

## Formalization Notes

In `arXiv:2508.03650` (`ForbiddenDifferencesPaper4.tex`), in the compatibility discussion in
`forms` (between `pform` and `sform`), the text writes `h(x) = x^2 + 3` (`d_{S + 3}(3) = 1`,
`μ(S + 3) ≥ 1 / 3`) instead of `h(x) = x^2 + 1` (`d_{S + 1}(3) = 1`, `μ(S + 1) = 1 / 3`). Because
`3^2 + 3 = 12` is a nonzero multiple of `3` in `S + 3` (verified by
`localAvoidanceMax_posSquareSet_add_three_three`), we state the compatibility identity for
`X = S + 1` (`h(x) = x^2 + 1`) and retain `d_{S + 3}(8) = 2` for `X = S + 3`.
-/

public section

namespace ForbiddenDifferences

section ShiftedPrimesLocalIntersectivity

/-- The shifted prime set `ℙ - 1` (`shiftSet primeSet (-1)`) is locally intersective, proved via
Dirichlet's theorem on primes `p ≡ 1 (mod m)`. -/
theorem isLocallyIntersective_primeSubOne :
    IsLocallyIntersective (shiftSet primeSet (-1)) := by
  rw [isLocallyIntersective_iff]
  intro m hm
  have hm_ne : m ≠ 0 := hm.ne'
  have hcop : Nat.Coprime 1 m := Nat.coprime_one_left m
  obtain ⟨p, _, hp_prime, hp_mod⟩ := Nat.forall_exists_prime_gt_and_modEq 1 hm_ne hcop
  have hm_dvd : m ∣ p - 1 := by
    have hp_mod' : 1 ≡ p [MOD m] := hp_mod.symm
    rw [Nat.modEq_iff_dvd' (by omega)] at hp_mod'
    exact hp_mod'
  refine ⟨(p : ℤ) - 1, ?_, by omega, ?_⟩
  · rw [mem_shiftSet_sub_iff, mem_primeSet_iff]
    exact ⟨p, hp_prime, by ring⟩
  · obtain ⟨k, hk⟩ := hm_dvd
    exact ⟨(k : ℤ), by omega⟩

/-- The shifted prime set `ℙ + 1` (`shiftSet primeSet 1`) is locally intersective, proved via
Dirichlet's theorem on primes `p ≡ -1 (mod m)`. -/
theorem isLocallyIntersective_primeAddOne :
    IsLocallyIntersective (shiftSet primeSet 1) := by
  rw [isLocallyIntersective_iff]
  intro m hm
  have hm_ne : m ≠ 0 := hm.ne'
  have hcop : IsCoprime (-1 : ℤ) (m : ℤ) := ⟨-1, 0, by ring⟩
  obtain ⟨p, _, hp_prime, hp_mod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 hm_ne hcop
  have hm_dvd : (m : ℤ) ∣ (p : ℤ) + 1 := by
    rw [Int.modEq_iff_dvd] at hp_mod
    have hsub : (-1 : ℤ) - (p : ℤ) = -((p : ℤ) + 1) := by ring
    rw [hsub, dvd_neg] at hp_mod
    exact hp_mod
  refine ⟨(p : ℤ) + 1, ?_, by omega, hm_dvd⟩
  rw [mem_shiftSet_sub_iff, mem_primeSet_iff]
  exact ⟨p, hp_prime, by ring⟩

/-- Every shift `ℙ + k` other than `k = 1` or `k = -1` fails to be locally intersective. -/
theorem not_isLocallyIntersective_primeShift {k : ℤ} (hk1 : k ≠ 1) (hk_neg1 : k ≠ -1) :
    ¬ IsLocallyIntersective (shiftSet primeSet k) := by
  rw [isLocallyIntersective_iff]
  intro hloc
  by_cases hk0 : k = 0
  · subst hk0
    obtain ⟨z, hz, -, h4⟩ := hloc 4 (by decide)
    rw [mem_shiftSet_sub_iff, mem_primeSet_iff] at hz
    obtain ⟨p, hp, hpeq⟩ := hz
    have hzp : z = (p : ℤ) := by omega
    rw [hzp] at h4
    have h4p : 4 ∣ p := Int.natCast_dvd.mp h4
    rcases hp.eq_one_or_self_of_dvd 4 h4p with h | h
    · omega
    · exact absurd (h ▸ hp) (by decide)
  · have hka : 2 ≤ k.natAbs := by omega
    have hm_pos : 0 < (k.natAbs + 1) * k.natAbs := by positivity
    obtain ⟨z, hz, hz0, hmdvd⟩ := hloc ((k.natAbs + 1) * k.natAbs) hm_pos
    rw [mem_shiftSet_sub_iff, mem_primeSet_iff] at hz
    obtain ⟨p, hp, hpeq⟩ := hz
    have hz_eq : z = (p : ℤ) + k := by omega
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : k.natAbs ≠ 1)
    have hq_dvd_kZ : (q : ℤ) ∣ k := Int.natCast_dvd.mpr hq_dvd
    have hq_dvd_m : (q : ℤ) ∣ (((k.natAbs + 1) * k.natAbs : ℕ) : ℤ) := by
      exact_mod_cast dvd_mul_of_dvd_right hq_dvd (k.natAbs + 1)
    have hq_dvd_z : (q : ℤ) ∣ z := dvd_trans hq_dvd_m hmdvd
    have hq_dvd_pZ : (q : ℤ) ∣ (p : ℤ) := by
      rw [hz_eq] at hq_dvd_z
      exact (Int.dvd_add_left hq_dvd_kZ).mp hq_dvd_z
    have hq_dvd_p : q ∣ p := Int.natCast_dvd.mp hq_dvd_pZ
    have hp_eq : p = q := (Nat.Prime.dvd_iff_eq hp hq_prime.ne_one).mp hq_dvd_p
    have hq_le_k : q ≤ k.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hk0) hq_dvd
    have hm_dvd_nat : (k.natAbs + 1) * k.natAbs ∣ z.natAbs := Int.natCast_dvd.mp hmdvd
    have hm_le : (k.natAbs + 1) * k.natAbs ≤ z.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hz0) hm_dvd_nat
    have hz_nat_le : z.natAbs ≤ p + k.natAbs := by
      rw [hz_eq]
      simpa using Int.natAbs_add_le (p : ℤ) k
    nlinarith

end ShiftedPrimesLocalIntersectivity

section LocalAvoidanceCompatibility

private lemma localAvoidance_set_nonempty (X : Set ℤ) (m : ℕ) :
    {k : ℕ | ∃ A : Finset (ZMod m),
      (∀ a ∈ A, ∀ b ∈ A, a - b ∉ modClassImage X m) ∧ A.card = k}.Nonempty :=
  ⟨0, ∅, fun _ ha ↦ absurd ha (Finset.notMem_empty _), rfl⟩

private lemma localAvoidance_set_bddAbove (X : Set ℤ) {m : ℕ} (hm : 0 < m) :
    BddAbove {k : ℕ | ∃ A : Finset (ZMod m),
      (∀ a ∈ A, ∀ b ∈ A, a - b ∉ modClassImage X m) ∧ A.card = k} := by
  have : NeZero m := ⟨hm.ne'⟩
  refine ⟨m, ?_⟩
  rintro k ⟨A, _, rfl⟩
  exact (Finset.card_le_univ A).trans_eq (ZMod.card m)

private lemma localAvoidanceMax_eq_one_of_not_dvd {X : Set ℤ} {m : ℕ} (hm : 0 < m)
    (h0_not : (0 : ZMod m) ∉ modClassImage X m)
    (h_sub : ∀ a b : ZMod m, a ≠ b → a - b ∈ modClassImage X m) :
    localAvoidanceMax X m = 1 := by
  rw [localAvoidanceMax_def]
  apply le_antisymm
  · refine csSup_le (localAvoidance_set_nonempty X m) ?_
    rintro k ⟨A, hAfree, rfl⟩
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    exact hAfree a ha b hb (h_sub a b hab)
  · refine le_csSup (localAvoidance_set_bddAbove X hm) ?_
    refine ⟨{0}, fun a ha b hb ↦ ?_, Finset.card_singleton 0⟩
    rw [Finset.mem_singleton] at ha hb
    subst ha hb
    simpa [sub_self] using h0_not

/-- Exact local avoidance count for the primes modulo `4`: `d_{ℙ}(4) = 1`. -/
theorem localAvoidanceMax_primeSet_four : localAvoidanceMax primeSet 4 = 1 := by
  have h0_not : (0 : ZMod 4) ∉ modClassImage primeSet 4 := by
    rw [mem_modClassImage_iff]
    rintro ⟨z, hz, hz0⟩
    rw [mem_primeSet_iff] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    have h4 : 4 ∣ p := (ZMod.natCast_eq_zero_iff p 4).mp (by simpa using hz0)
    rcases hp.eq_one_or_self_of_dvd 4 h4 with h | h
    · omega
    · exact absurd (h ▸ hp) (by decide)
  have h1 : (1 : ZMod 4) ∈ modClassImage primeSet 4 := by
    rw [mem_modClassImage_iff]
    refine ⟨5, (mem_primeSet_iff 5).mpr ⟨5, by decide, rfl⟩, by decide⟩
  have h2 : (2 : ZMod 4) ∈ modClassImage primeSet 4 := by
    rw [mem_modClassImage_iff]
    refine ⟨2, (mem_primeSet_iff 2).mpr ⟨2, by decide, rfl⟩, by decide⟩
  have h3 : (3 : ZMod 4) ∈ modClassImage primeSet 4 := by
    rw [mem_modClassImage_iff]
    refine ⟨3, (mem_primeSet_iff 3).mpr ⟨3, by decide, rfl⟩, by decide⟩
  refine localAvoidanceMax_eq_one_of_not_dvd (by decide) h0_not fun a b hab ↦ ?_
  fin_cases a <;> fin_cases b
  all_goals
    try exact absurd rfl hab
  all_goals first | exact h1 | exact h2 | exact h3

/-- Compatibility of the prime forbidden-difference formula with the local avoidance conjecture:
`⨆ m : ℕ+, localAvoidanceMax primeSet m / m = 1 / 4 = μ(ℙ)`. -/
theorem iSup_localAvoidanceMax_primeSet_div :
    (⨆ m : ℕ+, (localAvoidanceMax primeSet m : ℝ) / (m : ℝ)) = 1 / 4 := by
  apply le_antisymm
  · exact ciSup_le fun m ↦
      (localAvoidanceMax_div_le_intersectivityMeasure primeSet m m.pos).trans_eq
        intersectivityMeasure_primeSet
  · have hbdd : BddAbove
        (Set.range fun m : ℕ+ ↦ (localAvoidanceMax primeSet m : ℝ) / (m : ℝ)) :=
      ⟨1 / 4, by
        rintro _ ⟨m, rfl⟩
        exact (localAvoidanceMax_div_le_intersectivityMeasure primeSet m m.pos).trans_eq
          intersectivityMeasure_primeSet⟩
    have h4 := le_ciSup hbdd ⟨4, by decide⟩
    simpa [localAvoidanceMax_primeSet_four] using h4

/-- Repaired modular-avoidance supremum for the primes:
`⨆ m : ℕ+, localAvoidanceMaxRepaired primeSet m / m = 1 / 4`. -/
theorem iSup_localAvoidanceMaxRepaired_primeSet_div :
    (⨆ m : ℕ+, (localAvoidanceMaxRepaired primeSet m : ℝ) / (m : ℝ)) = 1 / 4 := by
  have hfun : (fun m : ℕ+ ↦ (localAvoidanceMaxRepaired primeSet m : ℝ) / (m : ℝ)) =
      fun m : ℕ+ ↦ (localAvoidanceMax primeSet m : ℝ) / (m : ℝ) := by
    ext m
    rw [localAvoidanceMaxRepaired_eq_of_zero_notMem zero_notMem_primeSet]
  rw [hfun]
  exact iSup_localAvoidanceMax_primeSet_div

/-- Exact local avoidance count for `S + 1` modulo `3`: `d_{S + 1}(3) = 1`. -/
theorem localAvoidanceMax_posSquareSet_add_one_three :
    localAvoidanceMax (shiftSet posSquareSet 1) 3 = 1 := by
  have h0_not : (0 : ZMod 3) ∉ modClassImage (shiftSet posSquareSet 1) 3 := by
    rw [mem_modClassImage_iff]
    rintro ⟨z, hz, hz0⟩
    rw [mem_shiftSet_sub_iff, mem_posSquareSet_iff] at hz
    obtain ⟨n, -, hsub⟩ := hz
    have h3z : (3 : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).mp hz0
    have hmod : ((n : ℤ) ^ 2 + 1) % 3 = 0 := by omega
    let q : ℤ := (n : ℤ) / 3
    let r : ℤ := (n : ℤ) % 3
    have hdiv : (n : ℤ) = 3 * q + r := by omega
    have hsq : (n : ℤ) ^ 2 + 1 = 3 * (3 * q ^ 2 + 2 * q * r) + (r ^ 2 + 1) := by
      rw [hdiv]
      ring
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr with hr | hr | hr <;> rw [hsq, hr] at hmod <;> omega
  have h1 : (1 : ZMod 3) ∈ modClassImage (shiftSet posSquareSet 1) 3 := by
    rw [mem_modClassImage_iff]
    refine ⟨10, ?_, by decide⟩
    rw [mem_shiftSet_sub_iff, mem_posSquareSet_iff]
    exact ⟨3, by decide, by norm_num⟩
  have h2 : (2 : ZMod 3) ∈ modClassImage (shiftSet posSquareSet 1) 3 := by
    rw [mem_modClassImage_iff]
    refine ⟨2, ?_, by decide⟩
    rw [mem_shiftSet_sub_iff, mem_posSquareSet_iff]
    exact ⟨1, by decide, by norm_num⟩
  refine localAvoidanceMax_eq_one_of_not_dvd (by decide) h0_not fun a b hab ↦ ?_
  fin_cases a <;> fin_cases b
  all_goals
    try exact absurd rfl hab
  all_goals first | exact h1 | exact h2

/-- Compatibility of the `S + 1` forbidden-difference formula with the local avoidance
conjecture: `⨆ m : ℕ+, localAvoidanceMax (shiftSet posSquareSet 1) m / m = 1 / 3 = μ(S + 1)`. -/
theorem iSup_localAvoidanceMax_posSquareSet_add_one_div :
    (⨆ m : ℕ+, (localAvoidanceMax (shiftSet posSquareSet 1) m : ℝ) / (m : ℝ)) = 1 / 3 := by
  apply le_antisymm
  · exact ciSup_le fun m ↦
      (localAvoidanceMax_div_le_intersectivityMeasure (shiftSet posSquareSet 1) m m.pos).trans_eq
        intersectivityMeasure_posSquareSet_add_one
  · have hbdd : BddAbove
        (Set.range fun m : ℕ+ ↦
          (localAvoidanceMax (shiftSet posSquareSet 1) m : ℝ) / (m : ℝ)) :=
      ⟨1 / 3, by
        rintro _ ⟨m, rfl⟩
        exact (localAvoidanceMax_div_le_intersectivityMeasure
          (shiftSet posSquareSet 1) m m.pos).trans_eq intersectivityMeasure_posSquareSet_add_one⟩
    have h3 := le_ciSup hbdd ⟨3, by decide⟩
    simpa [localAvoidanceMax_posSquareSet_add_one_three] using h3

/-- Repaired modular-avoidance supremum for `S + 1`:
`⨆ m : ℕ+, localAvoidanceMaxRepaired (shiftSet posSquareSet 1) m / m = 1 / 3`. -/
theorem iSup_localAvoidanceMaxRepaired_posSquareSet_add_one_div :
    (⨆ m : ℕ+, (localAvoidanceMaxRepaired (shiftSet posSquareSet 1) m : ℝ) / (m : ℝ)) =
      1 / 3 := by
  have h0 : (0 : ℤ) ∉ shiftSet posSquareSet 1 := by
    intro h
    rw [mem_shiftSet_sub_iff, mem_posSquareSet_iff] at h
    obtain ⟨n, hn, hsub⟩ := h
    have h1 : (1 : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 n hn
    omega
  have hfun : (fun m : ℕ+ ↦
        (localAvoidanceMaxRepaired (shiftSet posSquareSet 1) m : ℝ) / (m : ℝ)) =
      fun m : ℕ+ ↦ (localAvoidanceMax (shiftSet posSquareSet 1) m : ℝ) / (m : ℝ) := by
    ext m
    rw [localAvoidanceMaxRepaired_eq_of_zero_notMem h0]
  rw [hfun]
  exact iSup_localAvoidanceMax_posSquareSet_add_one_div

/-- Exact local avoidance count for `S + 3` modulo `3`: `d_{S + 3}(3) = 0` because
`3^2 + 3 = 12 ∈ (S + 3) ∩ 3ℤ \ {0}`. -/
theorem localAvoidanceMax_posSquareSet_add_three_three :
    localAvoidanceMax (shiftSet posSquareSet 3) 3 = 0 := by
  have h0 : (0 : ZMod 3) ∈ modClassImage (shiftSet posSquareSet 3) 3 := by
    rw [mem_modClassImage_iff]
    refine ⟨12, ?_, by decide⟩
    rw [mem_shiftSet_sub_iff, mem_posSquareSet_iff]
    exact ⟨3, by decide, by norm_num⟩
  rw [localAvoidanceMax_def]
  apply le_antisymm _ (Nat.zero_le _)
  refine csSup_le (localAvoidance_set_nonempty (shiftSet posSquareSet 3) 3) ?_
  rintro k ⟨A, hAfree, rfl⟩
  have hAempty : A = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have hsub : a - a ∈ modClassImage (shiftSet posSquareSet 3) 3 := by
      rw [sub_self]
      exact h0
    exact hAfree a ha a ha hsub
  rw [hAempty, Finset.card_empty]

/-- Exact local avoidance count for `S + 3` modulo `8`: `d_{S + 3}(8) = 2`. -/
theorem localAvoidanceMax_posSquareSet_add_three_eight :
    localAvoidanceMax (shiftSet posSquareSet 3) 8 = 2 := by
  have h3 : (3 : ZMod 8) ∈ modClassImage (shiftSet posSquareSet 3) 8 := by
    rw [mem_modClassImage_iff]
    refine ⟨19, ?_, by decide⟩
    rw [mem_shiftSet_sub_iff, mem_posSquareSet_iff]
    exact ⟨4, by decide, by norm_num⟩
  have h4 : (4 : ZMod 8) ∈ modClassImage (shiftSet posSquareSet 3) 8 := by
    rw [mem_modClassImage_iff]
    refine ⟨4, ?_, by decide⟩
    rw [mem_shiftSet_sub_iff, mem_posSquareSet_iff]
    exact ⟨1, by decide, by norm_num⟩
  have h7 : (7 : ZMod 8) ∈ modClassImage (shiftSet posSquareSet 3) 8 := by
    rw [mem_modClassImage_iff]
    refine ⟨7, ?_, by decide⟩
    rw [mem_shiftSet_sub_iff, mem_posSquareSet_iff]
    exact ⟨2, by decide, by norm_num⟩
  rw [localAvoidanceMax_def]
  apply le_antisymm
  · refine csSup_le (localAvoidance_set_nonempty (shiftSet posSquareSet 3) 8) ?_
    rintro k ⟨A, hAfree, rfl⟩
    by_contra hk
    have hk3 : 3 ≤ A.card := by omega
    obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have ha_shift : ∃ B : Finset (ZMod 8), (0 : ZMod 8) ∈ B ∧ B.card = A.card ∧
        ∀ x ∈ B, ∀ y ∈ B, x - y ∉ modClassImage (shiftSet posSquareSet 3) 8 := by
      refine ⟨A.image (· - a), Finset.mem_image.mpr ⟨a, haA, sub_self a⟩,
        Finset.card_image_of_injective A (fun x y h ↦ sub_left_inj.mp h), ?_⟩
      intro x hx y hy
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy
      have hsub_eq : (x0 - a) - (y0 - a) = x0 - y0 := by ring
      rw [hsub_eq]
      exact hAfree x0 hx0 y0 hy0
    obtain ⟨B, h0B, hBcard, hBfree⟩ := ha_shift
    have hB_card3 : 3 ≤ B.card := by omega
    have h3_not : (3 : ZMod 8) ∉ B := fun hx ↦ absurd h3 (by simpa using hBfree 3 hx 0 h0B)
    have h4_not : (4 : ZMod 8) ∉ B := fun hx ↦ absurd h4 (by simpa using hBfree 4 hx 0 h0B)
    have h5_not : (5 : ZMod 8) ∉ B := fun hx ↦ by
      have hf := hBfree 0 h0B 5 hx
      rw [show (0 : ZMod 8) - 5 = 3 by decide] at hf
      exact hf h3
    have h1_not : (1 : ZMod 8) ∉ B := fun hx ↦ by
      have hf := hBfree 0 h0B 1 hx
      rw [show (0 : ZMod 8) - 1 = 7 by decide] at hf
      exact hf h7
    have h7_not : (7 : ZMod 8) ∉ B := fun hx ↦ absurd h7 (by simpa using hBfree 7 hx 0 h0B)
    have hB_sub : B ⊆ ({0, 2, 6} : Finset (ZMod 8)) := by
      intro x hx
      fin_cases x
      · exact Finset.mem_insert_self _ _
      · exact False.elim (h1_not hx)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact False.elim (h3_not hx)
      · exact False.elim (h4_not hx)
      · exact False.elim (h5_not hx)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact False.elim (h7_not hx)
    have hle_three : B.card ≤ 3 :=
      (Finset.card_le_card hB_sub).trans (by decide : ({0, 2, 6} : Finset (ZMod 8)).card ≤ 3)
    have hB_eq3 : B.card = 3 := le_antisymm hle_three hB_card3
    have hB_eq : B = ({0, 2, 6} : Finset (ZMod 8)) :=
      Finset.eq_of_subset_of_card_le hB_sub (by rw [hB_eq3]; decide)
    have h2B : (2 : ZMod 8) ∈ B := by rw [hB_eq]; decide
    have h6B : (6 : ZMod 8) ∈ B := by rw [hB_eq]; decide
    have hf62 := hBfree 6 h6B 2 h2B
    rw [show (6 : ZMod 8) - 2 = 4 by decide] at hf62
    exact hf62 h4
  · refine le_csSup (localAvoidance_set_bddAbove (shiftSet posSquareSet 3) (by decide : 0 < 8)) ?_
    refine ⟨{1, 3}, ?_, by decide⟩
    intro a ha b hb hmem
    rw [mem_modClassImage_iff] at hmem
    obtain ⟨z, hz, hz_eq⟩ := hmem
    rw [mem_shiftSet_sub_iff, mem_posSquareSet_iff] at hz
    obtain ⟨n, -, hsub⟩ := hz
    have hz_def : z = (n : ℤ) ^ 2 + 3 := by omega
    have hdiff_mod : (a - b) = 0 ∨ (a - b) = 2 ∨ (a - b) = 6 := by
      rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
    have hz_intMod : z % 8 = 3 ∨ z % 8 = 4 ∨ z % 8 = 7 := by
      let q : ℤ := (n : ℤ) / 8
      let r : ℤ := (n : ℤ) % 8
      have hdiv : (n : ℤ) = 8 * q + r := by omega
      have hsq : z = 8 * (8 * q ^ 2 + 2 * q * r) + (r ^ 2 + 3) := by
        rw [hz_def, hdiv]
        ring
      have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
      rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;> rw [hsq, hr] <;> omega
    have hz_cast : (z : ZMod 8) = ((z % 8 : ℤ) : ZMod 8) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub z (z % 8) 8).mpr ⟨-(z / 8), by omega⟩
    rw [hz_cast] at hz_eq
    rcases hz_intMod with hm | hm | hm <;> rw [hm] at hz_eq <;>
      rcases hdiff_mod with hd | hd | hd <;> rw [hd] at hz_eq <;> revert hz_eq <;> decide

end LocalAvoidanceCompatibility

section AdditionalExamples

private theorem fract_mul_inv_ne_half_add_div {α : ℝ} (hα : Irrational α) (hα_pos : 0 < α)
    (n : ℕ) (offset : ℤ) :
    Int.fract ((n : ℝ) * (1 / α)) ≠ 1 / 2 + (offset : ℝ) / α := by
  intro hend
  let numerator : ℤ := (2 * ((n : ℤ) - offset))
  let denominator : ℤ := 2 * ⌊(n : ℝ) * (1 / α)⌋ + 1
  have hdenominator : denominator ≠ 0 := by dsimp [denominator]; omega
  have hdenominatorReal : (denominator : ℝ) ≠ 0 := by exact_mod_cast hdenominator
  apply hα.ne_rat ((numerator : ℚ) / (denominator : ℚ))
  push_cast
  apply (eq_div_iff hdenominatorReal).2
  have hdiv :
      ((n : ℝ) - (offset : ℝ)) / α = (⌊(n : ℝ) * (1 / α)⌋ : ℝ) + 1 / 2 := by
    rw [Int.fract] at hend
    rw [sub_div, div_eq_mul_inv (n : ℝ), ← one_div]
    linarith
  have hmul := (div_eq_iff hα_pos.ne').1 hdiv
  push_cast [numerator, denominator]
  linarith

/-- For irrational `α > 5`, the target set `irrationalTargetSet α` viewed as a subset of positive
integers has natural density `2 / α`. -/
theorem hasNaturalDensity_irrationalTargetSet {α : ℝ} (hα : Irrational α) (h5 : 5 < α) :
    HasNaturalDensity {n : ℕ | 0 < n ∧ (n : ℤ) ∈ irrationalTargetSet α} (2 / α) := by
  classical
  rw [hasNaturalDensity_def]
  have hα_pos : 0 < α := by linarith
  have hinv_irr : Irrational (1 / α) := by
    rw [one_div]
    exact hα.inv
  have hequi : Real.IsEquidistributedModOne (fun n : ℕ ↦ (n : ℝ) * (1 / α)) :=
    (Real.isEquidistributedModOne_nat_mul_iff (1 / α)).mpr hinv_irr
  rw [Real.isEquidistributedModOne_def] at hequi
  let a : ℝ := 1 / 2 - 1 / α
  let b : ℝ := 1 / 2 + 1 / α
  have hinv_lt : 1 / α < 1 / 5 := by
    rw [div_lt_div_iff₀ hα_pos (by norm_num)]
    linarith
  have ha0 : 0 < a := by dsimp only [a]; linarith
  have hab : a < b := by
    dsimp only [a, b]
    have : 0 < 1 / α := by positivity
    linarith
  have hb1 : b < 1 := by dsimp only [b]; linarith
  have hba : b - a = 2 / α := by dsimp only [a, b]; ring
  have hlim_closed := hequi a b ha0.le hab hb1.le
  rw [hba] at hlim_closed
  let K : ℕ := Nat.ceil ((3 / 2 : ℝ) * α) + 1
  have hfract_iff : ∀ n : ℕ, 0 < n →
      (a < Int.fract ((n : ℝ) * (1 / α)) ∧ Int.fract ((n : ℝ) * (1 / α)) < b ↔
        ∃ k : ℤ, |(n : ℝ) - ((k : ℝ) + 1 / 2) * α| < 1) := by
    intro n _
    let x : ℝ := (n : ℝ) * (1 / α)
    constructor
    · rintro ⟨ha_lt, hb_lt⟩
      refine ⟨⌊x⌋, ?_⟩
      have heq : (n : ℝ) - ((⌊x⌋ : ℝ) + 1 / 2) * α = α * (Int.fract x - 1 / 2) := by
        dsimp only [x, Int.fract]
        field_simp
        ring
      rw [heq, abs_mul, abs_of_pos hα_pos]
      have habs : |Int.fract x - 1 / 2| < 1 / α := by
        rw [abs_lt]
        dsimp only [a, b] at ha_lt hb_lt
        constructor <;> linarith
      calc α * |Int.fract x - 1 / 2| < α * (1 / α) := mul_lt_mul_of_pos_left habs hα_pos
        _ = 1 := by field_simp
    · rintro ⟨k, hk_lt⟩
      have heq : x - (k : ℝ) - 1 / 2 = ((n : ℝ) - ((k : ℝ) + 1 / 2) * α) / α := by
        dsimp only [x]
        field_simp
        ring
      have habs_x : |x - (k : ℝ) - 1 / 2| < 1 / α := by
        rw [heq, abs_div, abs_of_pos hα_pos]
        exact (div_lt_div_iff_of_pos_right hα_pos).mpr hk_lt
      rw [abs_lt] at habs_x
      have hx_lo : (k : ℝ) < x := by
        have : (k : ℝ) + a < x := by dsimp only [a]; linarith
        linarith
      have hx_hi : x < (k : ℝ) + 1 := by
        have : x < (k : ℝ) + b := by dsimp only [b]; linarith
        linarith
      have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨hx_lo.le, hx_hi⟩
      have hfr : Int.fract x = x - (k : ℝ) := by rw [Int.fract, hfl]
      rw [hfr]
      dsimp only [a, b]
      constructor <;> linarith
  have hmem_large : ∀ n : ℕ, K ≤ n →
      ((n : ℤ) ∈ irrationalTargetSet α ↔
        a < Int.fract ((n : ℝ) * (1 / α)) ∧ Int.fract ((n : ℝ) * (1 / α)) < b) := by
    intro n hnK
    have hn_pos : 0 < n := by omega
    have hK_real : (3 / 2 : ℝ) * α < (n : ℝ) := by
      have hceil : (3 / 2 : ℝ) * α ≤ (Nat.ceil ((3 / 2 : ℝ) * α) : ℝ) := Nat.le_ceil _
      have h1 : (Nat.ceil ((3 / 2 : ℝ) * α) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnK
      linarith
    rw [mem_irrationalTargetSet_iff]
    constructor
    · rintro ⟨_, k, _, hk_lt⟩
      exact (hfract_iff n hn_pos).mpr ⟨(k : ℤ), by simpa using hk_lt⟩
    · intro hfr
      obtain ⟨k, hk_lt⟩ := (hfract_iff n hn_pos).mp hfr
      have hk_gt0 : 0 < k := by
        by_contra hk0
        have hk_le0 : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
        have h1 : ((k : ℝ) + 1 / 2) * α ≤ (1 / 2 : ℝ) * α := by nlinarith
        have hlt : (n : ℝ) - ((k : ℝ) + 1 / 2) * α > α - 1 := by nlinarith
        have hlt1 : 1 < (n : ℝ) - ((k : ℝ) + 1 / 2) * α := by linarith
        rw [abs_lt] at hk_lt
        linarith
      refine ⟨by exact_mod_cast hn_pos, k.toNat, Int.lt_toNat.mpr hk_gt0, ?_⟩
      have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk_gt0.le
      simpa [hcast] using hk_lt
  have hno_eq (n : ℕ) :
      Int.fract ((n : ℝ) * (1 / α)) ≠ a ∧ Int.fract ((n : ℝ) * (1 / α)) ≠ b :=
    ⟨by simpa [a, sub_eq_add_neg, neg_div] using fract_mul_inv_ne_half_add_div hα hα_pos n (-1),
     by simpa [b] using fract_mul_inv_ne_half_add_div hα hα_pos n 1⟩
  have hfilter_eq : ∀ N : ℕ,
      ((Finset.Icc 1 N).filter fun n : ℕ ↦
        a ≤ Int.fract ((n : ℝ) * (1 / α)) ∧ Int.fract ((n : ℝ) * (1 / α)) ≤ b) =
      ((Finset.Icc 1 N).filter fun n : ℕ ↦
        a < Int.fract ((n : ℝ) * (1 / α)) ∧ Int.fract ((n : ℝ) * (1 / α)) < b) := by
    intro N
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hn, ha_le, hb_le⟩
      obtain ⟨hne_a, hne_b⟩ := hno_eq n
      exact ⟨hn, lt_of_le_of_ne ha_le hne_a.symm, lt_of_le_of_ne hb_le hne_b⟩
    · rintro ⟨hn, ha_lt, hb_lt⟩
      exact ⟨hn, ha_lt.le, hb_lt.le⟩
  have hcard_diff : ∀ N : ℕ, 1 ≤ N →
      |(Dynamics.prefixCardIcc {n : ℕ | 0 < n ∧ (n : ℤ) ∈ irrationalTargetSet α} N : ℝ) / (N : ℝ) -
        (((Finset.Icc 1 N).filter fun n : ℕ ↦
          a ≤ Int.fract ((n : ℝ) * (1 / α)) ∧ Int.fract ((n : ℝ) * (1 / α)) ≤ b).card : ℝ) /
          (N : ℝ)| ≤ (K : ℝ) / (N : ℝ) := by
    intro N hN
    let T : Set ℕ := {n : ℕ | 0 < n ∧ (n : ℤ) ∈ irrationalTargetSet α}
    let A : Finset ℕ := (Finset.Icc 1 N).filter fun n : ℕ ↦ n ∈ T
    have hA_card : Dynamics.prefixCardIcc T N = A.card := by
      rw [Dynamics.prefixCardIcc_def]
      have hset : T ∩ Set.Icc 1 N = (A : Set ℕ) := by
        ext n
        simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, A, Finset.mem_filter,
          Finset.mem_Icc]
        exact ⟨fun ⟨hnT, hn1⟩ ↦ ⟨hn1, hnT⟩, fun ⟨hn1, hnT⟩ ↦ ⟨hnT, hn1⟩⟩
      rw [hset, Set.ncard_coe_finset]
    rw [hA_card, hfilter_eq N]
    let B' : Finset ℕ := (Finset.Icc 1 N).filter fun n : ℕ ↦
      a < Int.fract ((n : ℝ) * (1 / α)) ∧ Int.fract ((n : ℝ) * (1 / α)) < b
    have hA_sub_B' : A ⊆ B' := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨hn.1, (hfract_iff n hn.1.1).mpr ?_⟩
      obtain ⟨_, k, _, hk_lt⟩ := (mem_irrationalTargetSet_iff α (n : ℤ)).mp hn.2.2
      exact ⟨(k : ℤ), by simpa using hk_lt⟩
    have hB'_sdiff_sub : B' \ A ⊆ Finset.Icc 1 K := by
      intro n hn
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_Icc]
      refine ⟨hn.1.1.1, ?_⟩
      by_contra hgt
      have hK_le : K ≤ n := by omega
      have hnT : n ∈ T := ⟨hn.1.1.1, (hmem_large n hK_le).mpr hn.1.2⟩
      exact hn.2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1.1, hnT⟩)
    have hle_AB : A.card ≤ B'.card := Finset.card_le_card hA_sub_B'
    have hdiff_nat : B'.card - A.card ≤ K := by
      have h1 : (B' \ A).card = B'.card - A.card := by
        rw [Finset.card_sdiff]
        simp [Finset.inter_eq_left.mpr hA_sub_B']
      rw [← h1]
      calc (B' \ A).card ≤ (Finset.Icc 1 K).card := Finset.card_le_card hB'_sdiff_sub
        _ = K := by rw [Nat.card_Icc]; omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hdiff_R : |(A.card : ℝ) - (B'.card : ℝ)| ≤ (K : ℝ) := by
      have h1 : (A.card : ℝ) ≤ (B'.card : ℝ) := by exact_mod_cast hle_AB
      have h2 : (B'.card : ℝ) - (A.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hdiff_nat
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact h2
    have heq_div : (A.card : ℝ) / (N : ℝ) - (B'.card : ℝ) / (N : ℝ) =
        ((A.card : ℝ) - (B'.card : ℝ)) / (N : ℝ) := by ring
    rw [heq_div, abs_div, abs_of_pos hN_pos]
    exact div_le_div_of_nonneg_right hdiff_R hN_pos.le
  rw [Metric.tendsto_atTop] at hlim_closed ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hlim_closed (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (tendsto_const_div_atTop_nhds_zero_nat (K : ℝ))
    (ε / 2) (half_pos hε)
  refine ⟨max 1 (max N₁ N₂), fun N hN ↦ ?_⟩
  have h1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN₁' : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN₂' : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hd1 := hcard_diff N h1
  have hd2 := hN₁ N hN₁'
  have hd3 := hN₂ N hN₂'
  rw [Real.dist_eq, sub_zero] at hd3
  rw [Real.dist_eq] at hd2 ⊢
  have hK_le_abs : (K : ℝ) / (N : ℝ) ≤ |(K : ℝ) / (N : ℝ)| := le_abs_self _
  have hlt1 : |(Dynamics.prefixCardIcc {n : ℕ | 0 < n ∧ (n : ℤ) ∈ irrationalTargetSet α} N : ℝ) /
      (N : ℝ) -
      (((Finset.Icc 1 N).filter fun n : ℕ ↦
        a ≤ Int.fract ((n : ℝ) * (1 / α)) ∧ Int.fract ((n : ℝ) * (1 / α)) ≤ b).card : ℝ) /
        (N : ℝ)| < ε / 2 :=
    lt_of_le_of_lt hd1 (lt_of_le_of_lt hK_le_abs hd3)
  have hsum := add_lt_add hlt1 hd2
  have htri :
      |(Dynamics.prefixCardIcc {n : ℕ | 0 < n ∧ (n : ℤ) ∈ irrationalTargetSet α} N : ℝ) /
          (N : ℝ) - 2 / α| ≤
        |(Dynamics.prefixCardIcc {n : ℕ | 0 < n ∧ (n : ℤ) ∈ irrationalTargetSet α} N : ℝ) /
            (N : ℝ) -
          (((Finset.Icc 1 N).filter fun n : ℕ ↦
            a ≤ Int.fract ((n : ℝ) * (1 / α)) ∧ Int.fract ((n : ℝ) * (1 / α)) ≤ b).card : ℝ) /
            (N : ℝ)| +
        |(((Finset.Icc 1 N).filter fun n : ℕ ↦
            a ≤ Int.fract ((n : ℝ) * (1 / α)) ∧ Int.fract ((n : ℝ) * (1 / α)) ≤ b).card : ℝ) /
            (N : ℝ) - 2 / α| := by
    exact abs_sub_le _ _ _
  linarith

/-- The set of positive-index Fibonacci numbers `{F_n : n ≥ 1}` viewed as a subset of `ℤ`. -/
def fibonacciDiffSet : Set ℤ :=
  {z : ℤ | ∃ n : ℕ, 0 < n ∧ z = (Nat.fib n : ℤ)}

/-- Definitional unfolding of `fibonacciDiffSet`. -/
theorem fibonacciDiffSet_def :
    fibonacciDiffSet = {z : ℤ | ∃ n : ℕ, 0 < n ∧ z = (Nat.fib n : ℤ)} := by
  rfl

/-- Membership characterization for `fibonacciDiffSet`. -/
theorem mem_fibonacciDiffSet_iff (z : ℤ) :
    z ∈ fibonacciDiffSet ↔ ∃ n : ℕ, 0 < n ∧ z = (Nat.fib n : ℤ) :=
  Iff.rfl

private lemma fib_pair_periodic_zero {m : ℕ} (hm : 2 ≤ m) :
    ∃ n : ℕ, 0 < n ∧ m ∣ Nat.fib n := by
  have : NeZero m := ⟨by omega⟩
  let pair : ℕ → ZMod m × ZMod m := fun n ↦ ((Nat.fib n : ZMod m), (Nat.fib (n + 1) : ZMod m))
  obtain ⟨i, j, hij_ne, hpair_eq⟩ := Finite.exists_ne_map_eq_of_infinite pair
  have h_ordered : ∀ {a b : ℕ}, a < b → pair a = pair b → ∃ n : ℕ, 0 < n ∧ m ∣ Nat.fib n := by
    intro a b hab hpair_ab
    let d : ℕ := b - a
    have hd_pos : 0 < d := by omega
    have hshift : ∀ r : ℕ, r ≤ a → pair (a - r) = pair (b - r) := by
      intro r hr
      induction r with
      | zero => simpa using hpair_ab
      | succ r ih =>
        have hprev := ih (Nat.le_of_succ_le hr)
        have ha_r : a - r = (a - (r + 1)) + 1 := by omega
        have hb_r : b - r = (b - (r + 1)) + 1 := by omega
        rw [ha_r, hb_r] at hprev
        have hp1 : (Nat.fib (a - (r + 1) + 1) : ZMod m) = (Nat.fib (b - (r + 1) + 1) : ZMod m) :=
          congrArg Prod.fst hprev
        have hp2 : (Nat.fib (a - (r + 1) + 2) : ZMod m) = (Nat.fib (b - (r + 1) + 2) : ZMod m) :=
          congrArg Prod.snd hprev
        have hfib_a : (Nat.fib (a - (r + 1)) : ZMod m) =
            (Nat.fib (a - (r + 1) + 2) : ZMod m) - (Nat.fib (a - (r + 1) + 1) : ZMod m) := by
          have hrec := @Nat.fib_add_two (a - (r + 1))
          have hrecZ : (Nat.fib (a - (r + 1) + 2) : ZMod m) =
              (Nat.fib (a - (r + 1)) : ZMod m) + (Nat.fib (a - (r + 1) + 1) : ZMod m) := by
            rw [hrec]
            push_cast
            rfl
          rw [hrecZ, add_sub_cancel_right]
        have hfib_b : (Nat.fib (b - (r + 1)) : ZMod m) =
            (Nat.fib (b - (r + 1) + 2) : ZMod m) - (Nat.fib (b - (r + 1) + 1) : ZMod m) := by
          have hrec := @Nat.fib_add_two (b - (r + 1))
          have hrecZ : (Nat.fib (b - (r + 1) + 2) : ZMod m) =
              (Nat.fib (b - (r + 1)) : ZMod m) + (Nat.fib (b - (r + 1) + 1) : ZMod m) := by
            rw [hrec]
            push_cast
            rfl
          rw [hrecZ, add_sub_cancel_right]
        change ((Nat.fib (a - (r + 1)) : ZMod m), (Nat.fib (a - (r + 1) + 1) : ZMod m)) =
            ((Nat.fib (b - (r + 1)) : ZMod m), (Nat.fib (b - (r + 1) + 1) : ZMod m))
        rw [hfib_a, hfib_b, hp1, hp2]
    have h0 := hshift a le_rfl
    have ha0 : a - a = 0 := by omega
    have hb0 : b - a = d := rfl
    rw [ha0, hb0] at h0
    have hd_zero : (Nat.fib d : ZMod m) = 0 := by
      have hfst : (Nat.fib 0 : ZMod m) = (Nat.fib d : ZMod m) := congrArg Prod.fst h0
      simpa [Nat.fib_zero] using hfst.symm
    exact ⟨d, hd_pos, (ZMod.natCast_eq_zero_iff (Nat.fib d) m).mp hd_zero⟩
  rcases lt_or_gt_of_ne hij_ne with hij | hji
  · exact h_ordered hij hpair_eq
  · exact h_ordered hji hpair_eq.symm

/-- The set of Fibonacci numbers `fibonacciDiffSet` is locally intersective. -/
theorem isLocallyIntersective_fibonacciDiffSet : IsLocallyIntersective fibonacciDiffSet := by
  rw [isLocallyIntersective_iff]
  intro m hm
  rcases eq_or_ne m 1 with rfl | hm1
  · refine ⟨1, (mem_fibonacciDiffSet_iff 1).mpr ⟨1, by decide, by decide⟩, by decide, by decide⟩
  · obtain ⟨n, hn_pos, hn_dvd⟩ := fib_pair_periodic_zero (by omega : 2 ≤ m)
    refine ⟨(Nat.fib n : ℤ), (mem_fibonacciDiffSet_iff _).mpr ⟨n, hn_pos, rfl⟩, ?_, ?_⟩
    · exact_mod_cast (Nat.fib_pos.mpr hn_pos).ne'
    · exact Int.natCast_dvd_natCast.mpr hn_dvd

end AdditionalExamples

end ForbiddenDifferences
