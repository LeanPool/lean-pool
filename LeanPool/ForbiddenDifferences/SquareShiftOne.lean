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

public import LeanPool.ForbiddenDifferences.Defs

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import LeanPool.ForbiddenDifferences.CliqueCertificate
import LeanPool.ForbiddenDifferences.PrimeFormula
import LeanPool.ForbiddenDifferences.RuzsaMeasure

/-!
# Exact Formula for Shifted-Square Forbidden Differences $S + 1$ and Intersectivity Measures

This module formalizes the exact formula for
`D(S + 1, N) = forbidDiffMax (shiftSet posSquareSet 1) N`, proving that for every `N : ℕ`,
`D(S + 1, N) = ⌈(N : ℝ) / 3⌉₊ + 1_E(N) + 1_{9, 24}(N)`, where
`E = {2, 3, 5, 6, 8, 9, 10, 11, 12, 17, 18, 20, 21, 23, 24, 25, 26, 27}`.
It also deduces `μ(ℙ) = 1 / 4` and `μ(S + 1) = 1 / 3` from `tendsto_forbidDiffMax_div`.

The lower bound uses prefixes of `{1, 2, 5, 8, 9, 16, 17, 20, 23, 24}` for `N ∈ E` and
`{3r + 1 : 3r + 1 ≤ N}` elsewhere. For `N ≤ 42`, upper bounds combine bitmask clique-cover and
branch-and-bound certificates (`card_le_of_checkUBCert` at `N ∈ {4, 7, 8, 15, 33, 36, 39, 42}`)
with `forbidDiffMax_add_le` and `forbidDiffMax_mono`. For `N > 42`, `forbidDiffMax_mul_add_le` on
`N = 15q + k` with `D(S + 1, 15) = 5` and
`k ∈ {0, 1, 32, 33, 4, 35, 36, 7, 38, 39, 40, 41, 42, 13, 14}` completes the proof under
standard Lean axioms.

## Main declarations

- `sqPlusOneExceptSet`, `sqPlusOneExceptSet_def`, `mem_sqPlusOneExceptSet_iff`,
  `sqPlusOneDoubleSet`, `sqPlusOneDoubleSet_def`, `mem_sqPlusOneDoubleSet_iff`: exceptional sets.
- `sqPlusOneFormula`, `sqPlusOneFormula_def`, `sqPlusOneFormula_eq_nat_div`: closed-form formula
  and its integer-division identity.
- `sqPlusOneFormula_le_forbidDiffMax`: lower bound on `forbidDiffMax (shiftSet posSquareSet 1) N`.
- `forbidDiffMax_posSquareSet_add_one_eight`, `forbidDiffMax_posSquareSet_add_one_fifteen`,
  `forbidDiffMax_posSquareSet_add_one_thirtyEight`, `not_subadditive_mod_fifteen_at_eight`:
  exact evaluations at `N = 8, 15, 38` and disproof of the modulo-`15` step at `k = 8`.
- `forbidDiffMax_posSquareSet_add_one_eq_formula`, `forbidDiffMax_posSquareSet_add_one`:
  exact formula for `forbidDiffMax (shiftSet posSquareSet 1) N`.
- `intersectivityMeasure_primeSet`, `intersectivityMeasure_posSquareSet_add_one`: exact
  intersectivity measures `μ(ℙ) = 1 / 4` and `μ(S + 1) = 1 / 3`.

## Source correspondence

Corresponds to `arXiv:2508.03650` (`ForbiddenDifferencesPaper4.tex`), exact formula for
`D(S + 1, N)` (`sform`) and the modulo-15 reduction in the exact-formulas section (`forms`).

## Formalization Notes

In `arXiv:2508.03650` (`ForbiddenDifferencesPaper4.tex`), in the proof of the `D(S + 1, N)` formula
(`sform` in `forms`), the modulo-`15` partition for `N > 42` lists
`k ∈ {0, 1, 32, 33, 4, 35, 36, 7, 8, 39, 40, 41, 42, 13, 14}` with `k ≡ N (mod 15)` to deduce
`D(S + 1, N) ≤ ⌈N / 3⌉` from `D(S + 1, 15) = 5` and subadditivity. However, `k = 8` belongs to
`E` with `D(S + 1, 8) = 4 > (8 + 2) / 3 = 3`, giving `5q + 4` instead of `5q + 3` for
`15q + 8`. Replacing `k = 8` by `k = 38` (`38 ≡ 8 (mod 15)`, `38 < N` whenever `N > 42` and
`N ≡ 8 (mod 15)`, and `D(S + 1, 38) = 13 = (38 + 2) / 3`) repairs the argument.
-/

public section

namespace ForbiddenDifferences

section FormulaDefinition

/-- Exceptional set $E = \{2, 3, 5, 6, 8, 9, 10, 11, 12, 17, 18, 20, 21, 23, 24, 25, 26, 27\}$
in the formula for $D(S + 1, N)$. -/
def sqPlusOneExceptSet : Finset ℕ :=
  {2, 3, 5, 6, 8, 9, 10, 11, 12, 17, 18, 20, 21, 23, 24, 25, 26, 27}

/-- Definitional unfolding of `sqPlusOneExceptSet`. -/
theorem sqPlusOneExceptSet_def :
    sqPlusOneExceptSet =
      ({2, 3, 5, 6, 8, 9, 10, 11, 12, 17, 18, 20, 21, 23, 24, 25, 26, 27} : Finset ℕ) := by
  rfl

/-- Elementwise membership characterization for `sqPlusOneExceptSet`. -/
theorem mem_sqPlusOneExceptSet_iff (N : ℕ) :
    N ∈ sqPlusOneExceptSet ↔
      N = 2 ∨ N = 3 ∨ N = 5 ∨ N = 6 ∨ N = 8 ∨ N = 9 ∨ N = 10 ∨ N = 11 ∨ N = 12 ∨
        N = 17 ∨ N = 18 ∨ N = 20 ∨ N = 21 ∨ N = 23 ∨ N = 24 ∨ N = 25 ∨ N = 26 ∨ N = 27 := by
  rw [sqPlusOneExceptSet_def]; simp

/-- Doubly-exceptional set $\{9, 24\}$ in the formula for $D(S + 1, N)$. -/
def sqPlusOneDoubleSet : Finset ℕ := {9, 24}

/-- Definitional unfolding of `sqPlusOneDoubleSet`. -/
theorem sqPlusOneDoubleSet_def : sqPlusOneDoubleSet = ({9, 24} : Finset ℕ) := by rfl

/-- Elementwise membership characterization for `sqPlusOneDoubleSet`. -/
theorem mem_sqPlusOneDoubleSet_iff (N : ℕ) : N ∈ sqPlusOneDoubleSet ↔ N = 9 ∨ N = 24 := by
  rw [sqPlusOneDoubleSet_def]; simp

/-- Closed-form value $\lceil N / 3 \rceil + \mathbf{1}_E(N) + \mathbf{1}_{\{9, 24\}}(N)$ for
$D(S + 1, N)$. -/
noncomputable def sqPlusOneFormula (N : ℕ) : ℕ :=
  ⌈(N : ℝ) / 3⌉₊ + (if N ∈ sqPlusOneExceptSet then 1 else 0) +
    (if N ∈ sqPlusOneDoubleSet then 1 else 0)

/-- Definitional unfolding of `sqPlusOneFormula`. -/
theorem sqPlusOneFormula_def (N : ℕ) :
    sqPlusOneFormula N =
      ⌈(N : ℝ) / 3⌉₊ + (if N ∈ sqPlusOneExceptSet then 1 else 0) +
        (if N ∈ sqPlusOneDoubleSet then 1 else 0) := by
  rfl

private lemma ceil_div_three_eq (N : ℕ) : ⌈(N : ℝ) / 3⌉₊ = (N + 2) / 3 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [Nat.ceil_eq_iff (by omega : (N + 2) / 3 ≠ 0)]
    have hlo : (((N + 2) / 3 - 1 : ℕ) : ℝ) * 3 < (N : ℝ) := by
      exact_mod_cast (by omega : ((N + 2) / 3 - 1) * 3 < N)
    have hhi : (N : ℝ) ≤ (((N + 2) / 3 : ℕ) : ℝ) * 3 := by
      exact_mod_cast (by omega : N ≤ ((N + 2) / 3) * 3)
    exact ⟨(lt_div_iff₀ (by norm_num)).mpr hlo, (div_le_iff₀ (by norm_num)).mpr hhi⟩

/-- Integer-division form of `sqPlusOneFormula N`. -/
theorem sqPlusOneFormula_eq_nat_div (N : ℕ) :
    sqPlusOneFormula N =
      (N + 2) / 3 + (if N ∈ sqPlusOneExceptSet then 1 else 0) +
        (if N ∈ sqPlusOneDoubleSet then 1 else 0) := by
  rw [sqPlusOneFormula_def, ceil_div_three_eq]

end FormulaDefinition

section ArithmeticHelpers

private lemma notMem_posSquareSet_add_one_of_le_one {z : ℤ} (hz : z ≤ 1) :
    z ∉ shiftSet posSquareSet 1 := by
  intro h
  obtain ⟨n, hn, _⟩ := (mem_posSquareSet_iff (z - 1)).mp
    ((mem_shiftSet_sub_iff posSquareSet 1 z).mp h)
  have hsq : (1 : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 n hn
  omega

private lemma notMem_posSquareSet_add_one_of_dvd_three {z : ℤ} (hz : z % 3 = 0) :
    z ∉ shiftSet posSquareSet 1 := by
  intro h
  obtain ⟨n, -, _⟩ := (mem_posSquareSet_iff (z - 1)).mp
    ((mem_shiftSet_sub_iff posSquareSet 1 z).mp h)
  let q : ℤ := (n : ℤ) / 3
  rcases (by omega : (n : ℤ) % 3 = 0 ∨ (n : ℤ) % 3 = 1 ∨ (n : ℤ) % 3 = 2) with h0 | h1 | h2
  · have : (n : ℤ) ^ 2 = 3 * (3 * q ^ 2) := by rw [show (n : ℤ) = 3 * q by omega]; ring
    omega
  · have : (n : ℤ) ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 := by
      rw [show (n : ℤ) = 3 * q + 1 by omega]; ring
    omega
  · have : (n : ℤ) ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 := by
      rw [show (n : ℤ) = 3 * q + 2 by omega]; ring
    omega

private lemma mem_posSquareSet_add_one_of_le_twentyFive {z : ℤ}
    (hz : z ∈ shiftSet posSquareSet 1) (hle : z ≤ 25) :
    z = 2 ∨ z = 5 ∨ z = 10 ∨ z = 17 := by
  obtain ⟨n, hn, _⟩ := (mem_posSquareSet_iff (z - 1)).mp
    ((mem_shiftSet_sub_iff posSquareSet 1 z).mp hz)
  have hnsq : n ^ 2 ≤ 24 := by exact_mod_cast (by omega : (n : ℤ) ^ 2 ≤ 24)
  have hnlt : n < 5 := by
    by_contra hge
    have h25 : 25 ≤ n ^ 2 :=
      (by decide : 25 = 5 ^ 2).trans_le (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2)
    omega
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl | rfl <;> omega

end ArithmeticHelpers

section LowerBound

private def modThreeOneSet (N : ℕ) : Finset ℕ :=
  (Finset.range ((N + 2) / 3)).image (fun r ↦ 3 * r + 1)

private lemma modThreeOneSet_subset (N : ℕ) : modThreeOneSet N ⊆ Finset.Icc 1 N := by
  intro x hx
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_range] at hr
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma modThreeOneSet_card (N : ℕ) : (modThreeOneSet N).card = (N + 2) / 3 := by
  have hinj : Function.Injective (fun r : ℕ ↦ 3 * r + 1) := fun _ _ h ↦ by dsimp only at h; omega
  rw [modThreeOneSet, Finset.card_image_of_injective _ hinj, Finset.card_range]

private lemma modThreeOneSet_diffFree (N : ℕ) :
    IsDiffFreeFinset (shiftSet posSquareSet 1) (modThreeOneSet N) := by
  rw [isDiffFreeFinset_def]
  intro a ha b hb _
  obtain ⟨r₁, -, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨r₂, -, rfl⟩ := Finset.mem_image.mp hb
  refine notMem_posSquareSet_add_one_of_dvd_three ?_
  have : ((3 * r₁ + 1 : ℕ) : ℤ) - ((3 * r₂ + 1 : ℕ) : ℤ) = 3 * ((r₁ : ℤ) - r₂) := by
    push_cast; ring
  omega

private def w24List : List ℕ := [1, 2, 5, 8, 9, 16, 17, 20, 23, 24]
private def w24Finset : Finset ℕ := w24List.toFinset
private lemma w24List_nodup : w24List.Nodup := by decide

private lemma w24List_diff_check :
    w24List.all (fun a ↦ w24List.all (fun b ↦
      !(decide (b < a) && decide ((a - b) ∈ ([2, 5, 10, 17] : List ℕ))))) = true := by decide

private lemma w24Finset_diffFree :
    IsDiffFreeFinset (shiftSet posSquareSet 1) w24Finset := by
  rw [isDiffFreeFinset_def]
  intro a ha b hb _
  rw [w24Finset, List.mem_toFinset] at ha hb
  rcases le_or_gt a b with hle | hlt
  · exact notMem_posSquareSet_add_one_of_le_one (by omega)
  · intro hmem
    have ha24 : a ≤ 24 := by
      simp only [w24List, List.mem_cons, List.not_mem_nil, or_false] at ha; omega
    have hb1 : 1 ≤ b := by
      simp only [w24List, List.mem_cons, List.not_mem_nil, or_false] at hb; omega
    have h4 := mem_posSquareSet_add_one_of_le_twentyFive hmem (by omega)
    have hd : a - b ∈ ([2, 5, 10, 17] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have hchk :=
      List.all_eq_true.mp (List.all_eq_true.mp w24List_diff_check a ha) b hb
    simp [hlt, hd] at hchk

private lemma w24_filter_subset (N : ℕ) : w24Finset.filter (· ≤ N) ⊆ Finset.Icc 1 N := by
  intro x hx
  rw [Finset.mem_filter, w24Finset, List.mem_toFinset] at hx
  have hx1 : 1 ≤ x := by
    simp only [w24List, List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  exact Finset.mem_Icc.mpr ⟨hx1, hx.2⟩

private lemma sqPlusOneExceptSet_witness_card_check :
    ([2, 3, 5, 6, 8, 9, 10, 11, 12, 17, 18, 20, 21, 23, 24, 25, 26, 27] : List ℕ).all
      (fun N ↦ decide ((N + 2) / 3 + 1 + (if N = 9 || N = 24 then 1 else 0) ≤
        (w24List.filter (· ≤ N)).length)) = true := by decide

private lemma w24_filter_card_ge {N : ℕ} (hE : N ∈ sqPlusOneExceptSet) :
    (N + 2) / 3 + 1 + (if N ∈ sqPlusOneDoubleSet then 1 else 0) ≤
      (w24Finset.filter (· ≤ N)).card := by
  have hNlist :
      N ∈ ([2, 3, 5, 6, 8, 9, 10, 11, 12, 17, 18, 20, 21, 23, 24, 25, 26, 27] : List ℕ) := by
    rw [mem_sqPlusOneExceptSet_iff] at hE
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hE
  have hchk :
      ((N + 2) / 3 + 1 + (if N = 9 || N = 24 then 1 else 0)) ≤
        (w24List.filter (· ≤ N)).length :=
    decide_eq_true_eq.mp (List.all_eq_true.mp sqPlusOneExceptSet_witness_card_check N hNlist)
  have hdouble :
      (if N ∈ sqPlusOneDoubleSet then 1 else 0) = if N = 9 || N = 24 then 1 else 0 := by
    by_cases h9 : N = 9 <;> by_cases h24 : N = 24 <;>
      simp [mem_sqPlusOneDoubleSet_iff, h9, h24]
  have hfilter : w24Finset.filter (· ≤ N) = (w24List.filter (· ≤ N)).toFinset := by
    ext x; simp [w24Finset]
  rw [hdouble, hfilter, List.toFinset_card_of_nodup (w24List_nodup.filter _)]
  exact hchk

/-- Lower bound $D(S + 1, N) \ge \lceil N / 3 \rceil + \mathbf{1}_E(N) + \mathbf{1}_{\{9, 24\}}(N)$
for all $N : \mathbb{N}$. -/
theorem sqPlusOneFormula_le_forbidDiffMax (N : ℕ) :
    sqPlusOneFormula N ≤ forbidDiffMax (shiftSet posSquareSet 1) N := by
  rw [sqPlusOneFormula_eq_nat_div]
  by_cases hE : N ∈ sqPlusOneExceptSet
  · simp only [hE, ↓reduceIte]
    exact (w24_filter_card_ge hE).trans
      (card_le_forbidDiffMax (w24_filter_subset N)
        (w24Finset_diffFree.subset (Finset.filter_subset _ _)))
  · have hD : N ∉ sqPlusOneDoubleSet := by
      rw [mem_sqPlusOneExceptSet_iff] at hE; rw [mem_sqPlusOneDoubleSet_iff]; omega
    simp only [hE, hD, ↓reduceIte, add_zero]
    rw [← modThreeOneSet_card N]
    exact card_le_forbidDiffMax (modThreeOneSet_subset N) (modThreeOneSet_diffFree N)

end LowerBound

section SmallCertificates

private def s1Diffs : List ℕ := [2, 5, 10, 17, 26, 37]

private lemma forbidDiffMax_posSquareSet_add_one_le_of_cert {N bound : ℕ} {cert : UBCert}
    (hN : N ≤ 64)
    (hcert : checkUBCert (maskFromDiffs s1Diffs) (initMask N) bound cert = true) :
    forbidDiffMax (shiftSet posSquareSet 1) N ≤ bound := by
  rw [forbidDiffMax_le_iff]
  intro A hsub hfree
  rw [isDiffFreeFinset_def] at hfree
  refine card_le_of_checkUBCert hN hsub (fun a ha b hb hab d hd heq ↦ ?_) hcert
  have hdmem : (d : ℤ) ∈ shiftSet posSquareSet 1 := by
    rw [mem_shiftSet_sub_iff, mem_posSquareSet_iff]
    simp only [s1Diffs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨2, by decide, by norm_num⟩
    · exact ⟨3, by decide, by norm_num⟩
    · exact ⟨4, by decide, by norm_num⟩
    · exact ⟨5, by decide, by norm_num⟩
    · exact ⟨6, by decide, by norm_num⟩
  exact hfree a ha b hb hab (heq ▸ hdmem)

private def certS1_33 : UBCert :=
  (.branch 5
    (.leaf [2114, 20, 270592, 541184, 135168, 69271552, 1108344832, 276824064, 553648128,
      4429185024])
    (.branch 6
      (.branch 12
        (.leaf [67108865, 8200, 524800, 34635776, 268697600, 2149580800, 16777216, 134217728,
          1073741824])
        (.leaf [5, 8200, 640, 1082368, 17317888, 138543104, 268697600, 2216689664, 1107296256,
          536870912]))
      (.branch 12
        (.branch 13
          (.leaf [67108865, 134217730, 528, 2162688, 17301504, 34603008, 268435456,
            2147483648, 4294967296])
          (.branch 21
            (.leaf [1, 10, 262400, 512, 34635776, 16777216, 4429185024, 1342177280])
            (.branch 18
              (.leaf [67108865, 8, 528, 2048, 33587200, 17301504, 4429185024, 1073741824,
                2147483648])
              (.branch 25
                (.leaf [67108865, 10, 528, 67584, 17301504, 268435456, 2147483648, 4294967296])
                (.branch 26
                  (.leaf [10, 1073741840, 256, 2048, 1081344, 524288, 8388608, 4429185024])
                  (.branch 11
                    (.leaf [1, 264, 1073741840, 1081344, 17301504, 8388608, 4429185024,
                      2147483648])
                    (.branch 30
                      (.branch 1
                        (.leaf [1, 256, 524800, 32768, 65536, 8388608, 16777216, 2147483648])
                        (.leaf [1, 264, 524800, 32768, 65536, 8388608, 16777216, 134217728,
                          2147483648]))
                      (.leaf [1, 10, 528, 256, 1081344, 65536, 17301504, 276824064,
                        4429185024, 2147483648]))))))))
        (.branch 13
          (.branch 19
            (.branch 27
              (.leaf [67108865, 16, 128, 65536, 1048576, 268435456, 2147483648])
              (.branch 26
                (.leaf [2, 16, 128, 1049600, 4299161600, 33554432])
                (.branch 20
                  (.leaf [1, 2, 16, 128, 65536, 268435456, 2147483648, 4294967296])
                  (.leaf [1025, 2, 16, 128, 65536, 4299161600, 33554432, 268435456,
                    2147483648]))))
            (.branch 26
              (.leaf [134217730, 20, 131200, 1049600, 16384, 4299161600, 33554432, 536870912])
              (.branch 27
                (.leaf [5, 16912, 16777344, 2162688, 1048576, 268435456, 2147483648])
                (.branch 14
                  (.leaf [5, 2, 131200, 1049600, 2097152, 4299161600, 33554432, 268435456,
                    536870912])
                  (.branch 2
                    (.leaf [2, 512, 1049600, 2162688, 4325376, 553648128, 33554432,
                      2147483648, 4294967296])
                    (.branch 22
                      (.leaf [1025, 2, 528, 128, 2162688, 33554432, 268435456, 2684354560])
                      (.leaf [1025, 2, 528, 131200, 2162688, 34603008, 553648128, 268435456,
                        2147483648, 4294967296])))))))
          (.branch 19
            (.leaf [1025, 10, 1073741840, 128, 262400, 67584, 34635776, 4433379328, 276824064,
              2214592512])
            (.branch 20
              (.leaf [5, 2050, 16912, 131200, 256, 69271552, 276824064, 553648128, 4429185024,
                2147483648])
              (.branch 26
                (.branch 27
                  (.leaf [20, 264, 128, 2048, 16384, 32768, 8650752, 1073741824])
                  (.branch 8
                    (.leaf [2050, 20, 131200, 16384, 4295000064, 4194304, 8388608, 536870912,
                      1073741824])
                    (.leaf [10, 20, 131200, 33792, 2048, 16384, 8650752, 4299161600,
                      1107296256, 536870912])))
                (.branch 27
                  (.leaf [5, 264, 16912, 16777344, 2164736, 32768, 277086208, 1073741824,
                    2147483648])
                  (.leaf [5, 10, 16912, 131200, 1280, 2164736, 33587200, 277086208, 20971520,
                    2684354560, 5368709120])))))))))

private def certS1_36 : UBCert :=
  (.branch 17
    (.branch 18
      (.leaf [20, 40, 2112, 16896, 1024, 2216689664, 553648128, 1107296256, 4294967296,
        8589934592])
      (.branch 6
        (.leaf [268435460, 40, 16896, 1049600, 1073750016, 2216689664, 553648128, 34393292800,
          8589934592])
        (.branch 30
          (.leaf [10, 4, 1056, 256, 2560, 81920, 10485760, 83886080, 2684354560, 8589934592])
          (.branch 3
            (.leaf [20, 2560, 1024, 81920, 10485760, 83886080, 34393292800, 8858370048,
              2147483648, 4294967296])
            (.branch 11
              (.leaf [20, 1056, 33554688, 16793600, 1048576, 8598323200, 2214592512,
                536870912, 4294967296, 34359738368])
              (.branch 26
                (.leaf [2, 20, 1056, 8448, 16384, 34603008, 8598323200, 536870912, 4294967296,
                  34359738368])
                (.branch 14
                  (.leaf [2, 268435460, 1056, 8448, 34603008, 10485760, 536870912, 4294967296,
                    42949672960])
                  (.leaf [2, 20, 1056, 8448, 34359738880, 2162688, 34603008, 8866758656,
                    553648128, 2147483648, 4294967296]))))))))
    (.branch 18
      (.branch 5
        (.leaf [20, 2112, 541184, 536875008, 69206016, 17196646400, 167772160, 5368709120,
          8589934592])
        (.branch 24
          (.leaf [5, 8, 80, 2560, 5120, 33587200, 2149580800, 4429185024, 1073741824,
            8589934592])
          (.branch 4
            (.leaf [1025, 536870920, 4224, 2048, 33587200, 524288, 4433379328, 2214592512,
              8589934592, 17179869184])
            (.branch 12
              (.leaf [67108865, 8, 2112, 524800, 33587200, 2149580800, 4429185024, 1073741824,
                8589934592, 17179869184])
              (.leaf [5, 536870920, 2112, 640, 33792, 540672, 2216689664, 4433379328,
                1107296256, 8589934592, 17179869184])))))
      (.branch 5
        (.leaf [2114, 20, 8448, 541184, 536875008, 69271552, 1108344832, 8866758656,
          17196646400, 4429185024, 34359738368])
        (.branch 6
          (.leaf [5, 8200, 640, 5120, 17317888, 34635776, 2216689664, 138412032, 1342177280,
            17716740096, 42949672960])
          (.branch 9
            (.leaf [5, 10, 1280, 4198400, 40960, 2162688, 1108344832, 8866758656, 17733517312,
              4429185024, 2147483648])
            (.branch 21
              (.branch 10
                (.leaf [10, 132, 1073750016, 16793600, 4299161600, 34393292800, 8858370048,
                  17716740096])
                (.leaf [5, 10, 4224, 8448, 16793600, 34635776, 4433379328, 1342177280,
                  17716740096, 42949672960]))
              (.branch 24
                (.branch 25
                  (.leaf [5, 10, 16, 5120, 10240, 8590000128, 268435456, 2147483648,
                    4294967296])
                  (.branch 10
                    (.leaf [10, 20, 10240, 8590000128, 276824064, 5368709120, 2147483648,
                      34359738368])
                    (.leaf [5, 10, 1073741840, 8448, 67584, 4096, 1081344, 8866758656,
                      4429185024, 2147483648, 34359738368])))
                (.branch 25
                  (.branch 2
                    (.leaf [10, 1024, 10240, 81920, 4299161600, 2214592512, 17716740096,
                      8589934592])
                    (.leaf [1025, 10, 16400, 4224, 10240, 67174400, 537395200, 4299161600,
                      8858370048, 2147483648, 17179869184]))
                  (.branch 2
                    (.leaf [10, 1280, 10240, 81920, 1081344, 4433379328, 8598323200,
                      2214592512, 17716740096, 35433480192])
                    (.branch 10
                      (.leaf [10, 16400, 8589934720, 10240, 67174400, 537395200, 4299161600,
                        276824064, 35433480192, 2147483648, 17179869184])
                      (.branch 13
                        (.leaf [67108865, 134217730, 16400, 4224, 8590000128, 537395200,
                          5242880, 268435456, 2147483648, 21474836480, 34359738368])
                        (.leaf [67108865, 10, 16400, 4224, 17179869440, 67584, 1081344,
                          537395200, 4433379328, 8866758656, 35433480192, 2147483648]))))))))))))

private def certS1_39 : UBCert :=
  (.branch 10
    (.leaf [10, 20, 67648, 640, 8658944, 17317888, 4325376, 2216689664, 35467034624,
      283736276992, 17716740096, 141733920768])
    (.branch 11
      (.branch 17
        (.leaf [20, 40, 262400, 16793600, 1108344832, 8598323200, 70934069248, 536870912,
          4294967296, 34359738368, 274877906944])
        (.branch 24
          (.leaf [5, 40, 1073741840, 262400, 274877911040, 34635776, 8598323200, 4429185024,
            70866960384, 34359738368])
          (.branch 25
            (.leaf [5, 40, 16400, 4224, 262144, 537395200, 4299161600, 70934069248,
              283467841536, 17179869184])
            (.branch 5
              (.leaf [20, 262400, 20480, 537395200, 1074790400, 8598323200, 68786585600,
                4429185024, 17179869184, 34359738368, 274877906944])
              (.leaf [5, 264, 16400, 4224, 1081344, 8650752, 537395200, 4433379328,
                70934069248, 35433480192, 283467841536, 17179869184])))))
      (.branch 17
        (.branch 18
          (.leaf [20, 40, 4294967360, 16896, 2216689664, 553648128, 1107296256, 283467841536,
            68719476736, 137438953472])
          (.branch 26
            (.leaf [10, 20, 32, 320, 8396800, 16384, 1108344832, 536870912, 141733920768,
              42949672960, 274877906944])
            (.branch 30
              (.leaf [10, 4, 2147483680, 320, 16896, 2162688, 8598323200, 553648128,
                343597383680, 137438953472])
              (.branch 3
                (.leaf [20, 65600, 16896, 10485760, 16777216, 34393292800, 283736276992,
                  70866960384, 141733920768])
                (.leaf [66, 20, 2147483680, 8448, 16896, 2162688, 34603008, 8866758656,
                  553648128, 141733920768, 34359738368, 343597383680])))))
        (.branch 18
          (.branch 19
            (.leaf [33, 8, 80, 4224, 33587200, 4433379328, 2214592512, 1073741824,
              283467841536, 17179869184, 137438953472])
            (.branch 31
              (.leaf [5, 8, 80, 640, 4198400, 33587200, 17196646400, 141868138496, 1073741824,
                274877906944])
              (.branch 32
                (.leaf [5, 40, 16912, 4224, 69206016, 553648128, 33554432, 283467841536,
                  68719476736])
                (.branch 4
                  (.leaf [33, 536870920, 4224, 33587200, 20971520, 68786585600, 137573171200,
                    283467841536, 17179869184])
                  (.branch 7
                    (.leaf [67108865, 536870920, 64, 16384, 33587200, 274880004096, 138412032,
                      1073741824, 85899345920, 137438953472])
                    (.leaf [5, 40, 64, 16896, 4198400, 33587200, 69206016, 17733517312,
                      137573171200, 1073741824, 283467841536, 68719476736]))))))
          (.branch 26
            (.branch 25
              (.leaf [10, 20, 160, 4294967360, 20480, 8192, 537395200, 4194304, 283467841536,
                17179869184, 137438953472])
              (.branch 32
                (.leaf [10, 20, 160, 8448, 20480, 537395200, 1048576, 8598323200, 34359738368,
                  274877906944])
                (.branch 3
                  (.leaf [20, 8388672, 4224, 540672, 32768, 138412032, 35433480192,
                    283467841536, 17179869184, 137438953472])
                  (.branch 12
                    (.leaf [66, 1073741840, 32800, 8448, 524288, 137440002048, 8598323200,
                      134217728, 17179869184, 34359738368])
                    (.leaf [66, 20, 160, 8448, 540672, 1081344, 138412032, 8598323200,
                      17716740096, 35433480192, 137438953472, 274877906944])))))
            (.branch 14
              (.branch 25
                (.leaf [5, 10, 160, 4294967360, 8192, 274880004096, 4194304, 8858370048,
                  17716740096, 68719476736, 137438953472])
                (.branch 32
                  (.leaf [5, 10, 160, 8448, 1048576, 10485760, 283736276992, 536870912,
                    34359738368, 68719476736])
                  (.branch 3
                    (.leaf [5, 8388672, 8589934720, 32768, 274880004096, 138412032,
                      1342177280, 85899345920, 171798691840])
                    (.leaf [5, 66, 160, 8448, 1081344, 10485760, 138412032, 1342177280,
                      17716740096, 42949672960, 343597383680, 137438953472]))))
              (.branch 25
                (.leaf [5, 10, 80, 160, 524800, 4198400, 8192, 2162688, 17733517312,
                  283736276992, 70866960384, 141733920768])
                (.branch 29
                  (.leaf [5, 66, 528, 160, 8448, 1081344, 2162688, 4299161600, 8866758656,
                    35433480192, 343597383680, 137438953472])
                  (.branch 32
                    (.leaf [5, 10, 528, 160, 8448, 274877911040, 2162688, 17301504, 1048576,
                      8866758656, 70866960384, 34359738368])
                    (.branch 33
                      (.leaf [5, 10, 80, 32800, 8448, 524800, 4198400, 1074790400, 2097152,
                        17196646400, 137573171200, 68719476736])
                      (.branch 2
                        (.leaf [10, 32800, 320, 34359738880, 8396800, 2162688, 5242880,
                          17196646400, 137573171200, 1073741824, 70866960384, 274877906944])
                        (.branch 5
                          (.leaf [66, 528, 8448, 274877911040, 2162688, 17301504, 1074790400,
                            276824064, 137573171200, 85899345920, 34359738368])
                          (.branch 21
                            (.leaf [137438953473, 10, 320, 640, 4198400, 40960, 1074790400,
                              17196646400, 134217728, 268435456, 34359738368, 68719476736])
                            (.branch 6
                              (.leaf [137438953473, 8200, 640, 4198400, 1081344, 17301504,
                                134217728, 1342177280, 70866960384, 17179869184, 34359738368,
                                274877906944])
                              (.branch 13
                                (.leaf [137438953473, 134217730, 528, 4224, 65536, 17301504,
                                  5242880, 275146342400, 70866960384, 17179869184,
                                  34359738368])
                                (.leaf [137438953473, 10, 528, 4224, 17179869440, 1081344,
                                  65536, 17301504, 138412032, 276824064, 35433480192,
                                  70866960384, 274877906944]))))))))))))))))

private def certS1_42 : UBCert :=
  (.branch 10
    (.branch 11
      (.leaf [20, 536870920, 131200, 17317888, 8650752, 4299161600, 35467034624, 2214592512,
        283467841536, 566935683072, 1099511627776, 2199023255552])
      (.branch 23
        (.leaf [10, 20, 640, 81920, 655360, 20971520, 2214592512, 567472553984, 5368709120,
          171798691840, 274877906944, 2199023255552])
        (.branch 24
          (.leaf [10, 20, 65600, 34359738880, 270336, 131072, 2149580800, 1107296256,
            283736276992, 141733920768, 549755813888, 1099511627776])
          (.branch 4
            (.leaf [10, 131200, 270336, 67174400, 537395200, 4299161600, 34393292800,
              283736276992, 2147483648, 566935683072, 137438953472, 1099511627776])
            (.leaf [10, 132, 65600, 541184, 270336, 4325376, 2216689664, 35467034624,
              283736276992, 567472553984, 141733920768, 1099511627776, 2199023255552])))))
    (.branch 11
      (.branch 17
        (.leaf [20, 40, 262400, 16793600, 1108344832, 8598323200, 70934069248, 550292684800,
          4294967296, 1133871366144, 274877906944, 2199023255552])
        (.branch 24
          (.leaf [5, 40, 1073741840, 262400, 274877911040, 34635776, 8598323200, 4429185024,
            70866960384, 1133871366144, 549755813888])
          (.branch 25
            (.leaf [5, 40, 16400, 4224, 262144, 537395200, 4299161600, 70934069248,
              283467841536, 566935683072, 1099511627776, 2199023255552])
            (.branch 29
              (.leaf [5, 16400, 160, 262400, 1081344, 4299161600, 8598323200, 68786585600,
                1134945107968, 274877906944, 2199023255552])
              (.branch 2
                (.leaf [40, 262400, 2147500032, 1081344, 4433379328, 8598323200, 68786585600,
                  1134945107968, 17179869184, 274877906944, 2199023255552])
                (.leaf [33, 264, 16400, 4224, 1081344, 8650752, 68720001024, 4433379328,
                  2214592512, 1134945107968, 283467841536, 566935683072, 2199023255552]))))))
      (.branch 14
        (.branch 13
          (.leaf [5, 66, 160, 138543104, 34603008, 69206016, 283736276992, 17716740096,
            141733920768, 34359738368, 2267742732288])
          (.branch 20
            (.leaf [5, 66, 160, 17179869440, 134348800, 10485760, 335544320, 550292684800,
              4294967296, 42949672960, 343597383680, 2199023255552])
            (.leaf [5, 10, 160, 320, 163840, 277086208, 69206016, 4433379328, 35467034624,
              567472553984, 283467841536, 2267742732288, 137438953472])))
        (.branch 17
          (.branch 18
            (.leaf [20, 40, 4294967360, 67109376, 2149580800, 553648128, 1107296256,
              283467841536, 2267742732288, 687194767360, 1099511627776])
            (.branch 30
              (.leaf [10, 549755813892, 2147483680, 320, 67109376, 2162688, 8598323200,
                553648128, 343597383680, 137438953472, 2199023255552])
              (.branch 3
                (.leaf [20, 65600, 67109376, 10485760, 2199040032768, 34393292800,
                  283736276992, 70866960384, 141733920768, 549755813888])
                (.leaf [66, 20, 2147483680, 8448, 67109376, 2162688, 34603008, 8866758656,
                  553648128, 141733920768, 1133871366144, 343597383680, 2748779069440]))))
          (.branch 18
            (.branch 29
              (.leaf [5, 80, 160, 67109376, 33587200, 274880004096, 4299161600, 1100585369600,
                8589934592, 2267742732288, 137438953472])
              (.branch 32
                (.leaf [5, 40, 528, 4224, 2621440, 83886080, 33554432, 10737418240,
                  343597383680, 2748779069440, 1099511627776])
                (.branch 2
                  (.leaf [40, 64, 67109376, 33587200, 2149580800, 20971520, 137573171200,
                    1100585369600, 283467841536, 85899345920, 2199023255552])
                  (.branch 5
                    (.leaf [80, 524800, 274877911040, 69206016, 17196646400, 167772160,
                      1100585369600, 8589934592, 2267742732288, 687194767360])
                    (.leaf [67108865, 1099511627784, 80, 640, 4198400, 33587200, 2621440,
                      17196646400, 137573171200, 1073741824, 10737418240, 343597383680,
                      2748779069440])))))
            (.branch 26
              (.branch 3
                (.leaf [20, 8388672, 4224, 33587200, 524288, 4433379328, 35433480192,
                  283467841536, 566935683072, 137438953472, 2199023255552])
                (.leaf [66, 20, 160, 8448, 4198400, 34635776, 537395200, 8598323200,
                  141868138496, 1134945107968, 566935683072, 274877906944, 2199023255552]))
              (.branch 29
                (.leaf [5, 66, 528, 160, 8448, 34635776, 2162688, 4299161600, 8866758656,
                  1134945107968, 343597383680, 137438953472, 2199023255552])
                (.branch 30
                  (.branch 5
                    (.leaf [66, 4100, 17179869440, 524800, 2162688, 8598323200, 2199040032768,
                      137573171200, 343597383680, 549755813888])
                    (.leaf [5, 10, 320, 640, 4198400, 2199023288320, 2162688, 17301504,
                      8598323200, 137573171200, 70866960384, 566935683072, 274877906944]))
                  (.branch 2
                    (.branch 3
                      (.leaf [65600, 34359738880, 33587200, 10485760, 20971520, 141868138496,
                        10737418240, 85899345920, 274877906944, 2199023255552])
                      (.leaf [66, 32800, 8448, 34359738880, 2162688, 5242880, 41943040,
                        17196646400, 141868138496, 10737418240, 343597383680, 1099511627776,
                        2199023255552]))
                    (.branch 22
                      (.leaf [137438953473, 10, 80, 640, 8448, 33587200, 2162688, 68720001024,
                        8866758656, 2201170739200, 17179869184, 1133871366144, 274877906944])
                      (.leaf [33, 10, 80, 640, 8448, 274877911040, 34635776, 2162688,
                        17301504, 8866758656, 141868138496, 2269890215936, 566935683072,
                        1133871366144])))))))))))

private lemma s1_4_le : forbidDiffMax (shiftSet posSquareSet 1) 4 ≤ 2 :=
  forbidDiffMax_posSquareSet_add_one_le_of_cert (by decide)
    (by decide : checkUBCert (maskFromDiffs s1Diffs) (initMask 4) 2 (.leaf [5, 10]) = true)

private lemma s1_7_le : forbidDiffMax (shiftSet posSquareSet 1) 7 ≤ 3 :=
  forbidDiffMax_posSquareSet_add_one_le_of_cert (by decide)
    (by decide : checkUBCert (maskFromDiffs s1Diffs) (initMask 7) 3
      (.branch 0 (.leaf [10, 80]) (.branch 1 (.leaf [20, 32]) (.leaf [20, 40, 64]))) = true)

private lemma s1_8_le : forbidDiffMax (shiftSet posSquareSet 1) 8 ≤ 4 :=
  forbidDiffMax_posSquareSet_add_one_le_of_cert (by decide)
    (by decide : checkUBCert (maskFromDiffs s1Diffs) (initMask 8) 4
      (.leaf [5, 10, 80, 160]) = true)

private lemma s1_15_le : forbidDiffMax (shiftSet posSquareSet 1) 15 ≤ 5 :=
  forbidDiffMax_posSquareSet_add_one_le_of_cert (by decide)
    (by decide : checkUBCert (maskFromDiffs s1Diffs) (initMask 15) 5
      (.branch 2 (.branch 3 (.leaf [2112, 16896, 1024]) (.leaf [2114, 1056, 8448, 16896]))
        (.branch 3 (.branch 9 (.leaf [1025, 64, 4096])
          (.branch 12 (.leaf [1, 80, 2048])
            (.branch 4 (.leaf [1025, 128, 2048]) (.leaf [1025, 2112, 128, 16384]))))
          (.leaf [1057, 2114, 16912, 4224, 8448]))) = true)

private lemma s1_33_le : forbidDiffMax (shiftSet posSquareSet 1) 33 ≤ 11 :=
  forbidDiffMax_posSquareSet_add_one_le_of_cert (by decide)
    (by decide : checkUBCert (maskFromDiffs s1Diffs) (initMask 33) 11 certS1_33 = true)

private lemma s1_36_le : forbidDiffMax (shiftSet posSquareSet 1) 36 ≤ 12 :=
  forbidDiffMax_posSquareSet_add_one_le_of_cert (by decide)
    (by decide : checkUBCert (maskFromDiffs s1Diffs) (initMask 36) 12 certS1_36 = true)

private lemma s1_39_le : forbidDiffMax (shiftSet posSquareSet 1) 39 ≤ 13 :=
  forbidDiffMax_posSquareSet_add_one_le_of_cert (by decide)
    (by decide : checkUBCert (maskFromDiffs s1Diffs) (initMask 39) 13 certS1_39 = true)

private lemma s1_42_le : forbidDiffMax (shiftSet posSquareSet 1) 42 ≤ 14 :=
  forbidDiffMax_posSquareSet_add_one_le_of_cert (by decide)
    (by decide : checkUBCert (maskFromDiffs s1Diffs) (initMask 42) 14 certS1_42 = true)

private lemma s1_add_le {a b ba bb : ℕ}
    (ha : forbidDiffMax (shiftSet posSquareSet 1) a ≤ ba)
    (hb : forbidDiffMax (shiftSet posSquareSet 1) b ≤ bb) :
    forbidDiffMax (shiftSet posSquareSet 1) (a + b) ≤ ba + bb :=
  (forbidDiffMax_add_le (shiftSet posSquareSet 1) a b).trans (Nat.add_le_add ha hb)

end SmallCertificates

section MainTheorem

private lemma forbidDiffMax_posSquareSet_add_one_le_of_le_fortyTwo {N : ℕ} (hN : N ≤ 42) :
    forbidDiffMax (shiftSet posSquareSet 1) N ≤ sqPlusOneFormula N := by
  rw [sqPlusOneFormula_eq_nat_div]
  simp only [mem_sqPlusOneExceptSet_iff, mem_sqPlusOneDoubleSet_iff]
  by_cases h0 : N = 0
  · subst h0; simp
  by_cases h1 : N ≤ 1
  · have hle := (forbidDiffMax_mono (shiftSet posSquareSet 1) h1).trans (forbidDiffMax_one _).le
    split_ifs <;> omega
  by_cases h4 : N ≤ 4
  · have hle := (forbidDiffMax_mono (shiftSet posSquareSet 1) h4).trans s1_4_le
    split_ifs <;> omega
  by_cases h7 : N ≤ 7
  · have hle := (forbidDiffMax_mono (shiftSet posSquareSet 1) h7).trans s1_7_le
    split_ifs <;> omega
  by_cases h8 : N ≤ 8
  · have hle := (forbidDiffMax_mono (shiftSet posSquareSet 1) h8).trans s1_8_le
    split_ifs <;> omega
  by_cases h15 : N ≤ 15
  · have hle := (forbidDiffMax_mono (shiftSet posSquareSet 1) h15).trans s1_15_le
    split_ifs <;> omega
  by_cases h16 : N ≤ 16
  · have hle := (forbidDiffMax_mono (shiftSet posSquareSet 1) h16).trans
      (s1_add_le s1_15_le (forbidDiffMax_one _).le)
    split_ifs <;> omega
  by_cases h19 : N ≤ 19
  · have hle :=
      (forbidDiffMax_mono (shiftSet posSquareSet 1) h19).trans (s1_add_le s1_15_le s1_4_le)
    split_ifs <;> omega
  by_cases h22 : N ≤ 22
  · have hle :=
      (forbidDiffMax_mono (shiftSet posSquareSet 1) h22).trans (s1_add_le s1_15_le s1_7_le)
    split_ifs <;> omega
  by_cases h23 : N ≤ 23
  · have hle :=
      (forbidDiffMax_mono (shiftSet posSquareSet 1) h23).trans (s1_add_le s1_15_le s1_8_le)
    split_ifs <;> omega
  by_cases h30 : N ≤ 30
  · have hle := (forbidDiffMax_mono (shiftSet posSquareSet 1) h30).trans
      (s1_add_le s1_15_le s1_15_le)
    split_ifs <;> omega
  by_cases h33 : N ≤ 33
  · have hle := (forbidDiffMax_mono (shiftSet posSquareSet 1) h33).trans s1_33_le
    split_ifs <;> omega
  by_cases h36 : N ≤ 36
  · have hle := (forbidDiffMax_mono (shiftSet posSquareSet 1) h36).trans s1_36_le
    split_ifs <;> omega
  by_cases h39 : N ≤ 39
  · have hle := (forbidDiffMax_mono (shiftSet posSquareSet 1) h39).trans s1_39_le
    split_ifs <;> omega
  have hle := (forbidDiffMax_mono (shiftSet posSquareSet 1) hN).trans s1_42_le
  split_ifs <;> omega

/-- Exact value $D(S + 1, 8) = 4$, illustrating that $8 \in E$ exceeds
$\lceil 8 / 3 \rceil = 3$. -/
theorem forbidDiffMax_posSquareSet_add_one_eight :
    forbidDiffMax (shiftSet posSquareSet 1) 8 = 4 := by
  apply le_antisymm s1_8_le
  have h := sqPlusOneFormula_le_forbidDiffMax 8
  rw [sqPlusOneFormula_eq_nat_div] at h
  simp only [(by decide : (8 : ℕ) ∈ sqPlusOneExceptSet),
    (by decide : (8 : ℕ) ∉ sqPlusOneDoubleSet), ↓reduceIte] at h
  omega

/-- Exact value $D(S + 1, 15) = 5$. -/
theorem forbidDiffMax_posSquareSet_add_one_fifteen :
    forbidDiffMax (shiftSet posSquareSet 1) 15 = 5 := by
  apply le_antisymm s1_15_le
  have h := sqPlusOneFormula_le_forbidDiffMax 15
  rw [sqPlusOneFormula_eq_nat_div] at h
  simp only [(by decide : (15 : ℕ) ∉ sqPlusOneExceptSet),
    (by decide : (15 : ℕ) ∉ sqPlusOneDoubleSet), ↓reduceIte] at h
  omega

/-- Exact value $D(S + 1, 38) = 13$, giving the repaired remainder $k = 38 \equiv 8 \pmod{15}$
satisfying $D(S + 1, 38) = (38 + 2) / 3 = 13$. -/
theorem forbidDiffMax_posSquareSet_add_one_thirtyEight :
    forbidDiffMax (shiftSet posSquareSet 1) 38 = 13 := by
  apply le_antisymm
    ((forbidDiffMax_mono (shiftSet posSquareSet 1) (by decide : 38 ≤ 39)).trans s1_39_le)
  have h := sqPlusOneFormula_le_forbidDiffMax 38
  rw [sqPlusOneFormula_eq_nat_div] at h
  simp only [(by decide : (38 : ℕ) ∉ sqPlusOneExceptSet),
    (by decide : (38 : ℕ) ∉ sqPlusOneDoubleSet), ↓reduceIte] at h
  omega

/-- Disproof of the modulo-$15$ subadditivity bound at $k = 8$: for every $q : \mathbb{N}$,
$q D(S + 1, 15) + D(S + 1, 8) = 5q + 4 > \lceil (15q + 8) / 3 \rceil = 5q + 3$. -/
theorem not_subadditive_mod_fifteen_at_eight (q : ℕ) :
    ¬ (q * forbidDiffMax (shiftSet posSquareSet 1) 15 +
        forbidDiffMax (shiftSet posSquareSet 1) 8 ≤
          ⌈((q * 15 + 8 : ℕ) : ℝ) / 3⌉₊) := by
  rw [forbidDiffMax_posSquareSet_add_one_fifteen, forbidDiffMax_posSquareSet_add_one_eight,
    ceil_div_three_eq]
  omega

private lemma forbidDiffMax_posSquareSet_add_one_step_fifteen {N k : ℕ}
    (hkN : k ≤ N) (hk42 : k ≤ 42) (hmod : (N - k) % 15 = 0)
    (hkE : k ∉ sqPlusOneExceptSet) (hNE : N ∉ sqPlusOneExceptSet)
    (heq : ((N - k) / 15) * 5 + (k + 2) / 3 = (N + 2) / 3) :
    forbidDiffMax (shiftSet posSquareSet 1) N ≤ sqPlusOneFormula N := by
  have hkD : k ∉ sqPlusOneDoubleSet := by
    rw [mem_sqPlusOneExceptSet_iff] at hkE; rw [mem_sqPlusOneDoubleSet_iff]; omega
  have hND : N ∉ sqPlusOneDoubleSet := by
    rw [mem_sqPlusOneExceptSet_iff] at hNE; rw [mem_sqPlusOneDoubleSet_iff]; omega
  rw [sqPlusOneFormula_eq_nat_div]
  simp only [hNE, hND, ↓reduceIte, add_zero, ← heq]
  have hfk : sqPlusOneFormula k = (k + 2) / 3 := by
    rw [sqPlusOneFormula_eq_nat_div]; simp only [hkE, hkD, ↓reduceIte, add_zero]
  calc forbidDiffMax (shiftSet posSquareSet 1) N
      = forbidDiffMax (shiftSet posSquareSet 1) (((N - k) / 15) * 15 + k) := by
        rw [show ((N - k) / 15) * 15 + k = N by omega]
    _ ≤ ((N - k) / 15) * forbidDiffMax (shiftSet posSquareSet 1) 15 +
          forbidDiffMax (shiftSet posSquareSet 1) k :=
        forbidDiffMax_mul_add_le (shiftSet posSquareSet 1) ((N - k) / 15) 15 k
    _ = ((N - k) / 15) * 5 + forbidDiffMax (shiftSet posSquareSet 1) k := by
        rw [forbidDiffMax_posSquareSet_add_one_fifteen]
    _ ≤ ((N - k) / 15) * 5 + sqPlusOneFormula k :=
        Nat.add_le_add_left (forbidDiffMax_posSquareSet_add_one_le_of_le_fortyTwo hk42) _
    _ = ((N - k) / 15) * 5 + (k + 2) / 3 := by rw [hfk]

/-- Exact formula for shifted-square forbidden differences in terms of `sqPlusOneFormula`. -/
theorem forbidDiffMax_posSquareSet_add_one_eq_formula (N : ℕ) :
    forbidDiffMax (shiftSet posSquareSet 1) N = sqPlusOneFormula N := by
  apply le_antisymm _ (sqPlusOneFormula_le_forbidDiffMax N)
  by_cases hN : N ≤ 42
  · exact forbidDiffMax_posSquareSet_add_one_le_of_le_fortyTwo hN
  · have hNE : N ∉ sqPlusOneExceptSet := by rw [mem_sqPlusOneExceptSet_iff]; omega
    have hstep := fun (k : ℕ) (hkN : k ≤ N) (hk42 : k ≤ 42) (hmod : (N - k) % 15 = 0)
        (hkE : k ∉ sqPlusOneExceptSet) (heq : ((N - k) / 15) * 5 + (k + 2) / 3 = (N + 2) / 3) ↦
      forbidDiffMax_posSquareSet_add_one_step_fifteen hkN hk42 hmod hkE hNE heq
    have hmod : N % 15 = 0 ∨ N % 15 = 1 ∨ N % 15 = 2 ∨ N % 15 = 3 ∨ N % 15 = 4 ∨
        N % 15 = 5 ∨ N % 15 = 6 ∨ N % 15 = 7 ∨ N % 15 = 8 ∨ N % 15 = 9 ∨
        N % 15 = 10 ∨ N % 15 = 11 ∨ N % 15 = 12 ∨ N % 15 = 13 ∨ N % 15 = 14 := by omega
    rcases hmod with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact hstep 0 (by omega) (by decide) (by omega) (by decide) (by omega)
    · exact hstep 1 (by omega) (by decide) (by omega) (by decide) (by omega)
    · exact hstep 32 (by omega) (by decide) (by omega) (by decide) (by omega)
    · exact hstep 33 (by omega) (by decide) (by omega) (by decide) (by omega)
    · exact hstep 4 (by omega) (by decide) (by omega) (by decide) (by omega)
    · exact hstep 35 (by omega) (by decide) (by omega) (by decide) (by omega)
    · exact hstep 36 (by omega) (by decide) (by omega) (by decide) (by omega)
    · exact hstep 7 (by omega) (by decide) (by omega) (by decide) (by omega)
    · exact hstep 38 (by omega) (by decide) (by omega) (by decide) (by omega)
    · exact hstep 39 (by omega) (by decide) (by omega) (by decide) (by omega)
    · exact hstep 40 (by omega) (by decide) (by omega) (by decide) (by omega)
    · exact hstep 41 (by omega) (by decide) (by omega) (by decide) (by omega)
    · exact hstep 42 (by omega) (by decide) (by omega) (by decide) (by omega)
    · exact hstep 13 (by omega) (by decide) (by omega) (by decide) (by omega)
    · exact hstep 14 (by omega) (by decide) (by omega) (by decide) (by omega)

/-- Exact formula for $D(S + 1, N)$: for all $N : \mathbb{N}$,
$D(S + 1, N) = \lceil N / 3 \rceil + \mathbf{1}_E(N) + \mathbf{1}_{\{9, 24\}}(N)$, where
$E = \{2, 3, 5, 6, 8, 9, 10, 11, 12, 17, 18, 20, 21, 23, 24, 25, 26, 27\}$. -/
theorem forbidDiffMax_posSquareSet_add_one (N : ℕ) :
    forbidDiffMax (shiftSet posSquareSet 1) N =
      ⌈(N : ℝ) / 3⌉₊ + (if N ∈ sqPlusOneExceptSet then 1 else 0) +
        (if N ∈ sqPlusOneDoubleSet then 1 else 0) :=
  (forbidDiffMax_posSquareSet_add_one_eq_formula N).trans (sqPlusOneFormula_def N)

end MainTheorem

section IntersectivityMeasure

private lemma tendsto_nat_add_div_const_mul (d a : ℕ) (hd : 0 < d) :
    Filter.Tendsto (fun N : ℕ ↦ (((N + a) / d : ℕ) : ℝ) / (N : ℝ)) Filter.atTop
      (nhds (1 / (d : ℝ))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := exists_nat_gt (((a + d : ℕ) : ℝ) / ε)
  refine Filter.eventually_atTop.mpr ⟨max K 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right K 1) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmul_pos : (0 : ℝ) < (d : ℝ) * (N : ℝ) := mul_pos hd_pos hN_pos
  have hdiv_hi : d * ((N + a) / d) ≤ N + a := Nat.mul_div_le (N + a) d
  have hdiv_lo : N + a < d * ((N + a) / d) + d := by
    have hrem := Nat.mod_lt (N + a) hd
    have hadd := Nat.div_add_mod (N + a) d
    omega
  have h1 : (d : ℝ) * (((N + a) / d : ℕ) : ℝ) ≤ (N : ℝ) + (a : ℝ) := by exact_mod_cast hdiv_hi
  have h2 : (N : ℝ) + (a : ℝ) < (d : ℝ) * (((N + a) / d : ℕ) : ℝ) + (d : ℝ) := by
    exact_mod_cast hdiv_lo
  have habs : |(d : ℝ) * (((N + a) / d : ℕ) : ℝ) - (N : ℝ)| ≤ (a : ℝ) + (d : ℝ) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hKN : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left K 1) hN
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlt_epsN : (a : ℝ) + (d : ℝ) < ε * (N : ℝ) := by
    have hK' : ((a + d : ℕ) : ℝ) < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
    push_cast at hK'
    have hmul : (K : ℝ) * ε ≤ (N : ℝ) * ε := mul_le_mul_of_nonneg_right hKN hε.le
    linarith
  have hlt_eps_dN : (a : ℝ) + (d : ℝ) < ε * ((d : ℝ) * (N : ℝ)) := by
    have hmul : ε * (N : ℝ) ≤ ε * ((d : ℝ) * (N : ℝ)) := by
      calc ε * (N : ℝ) = (ε * (N : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (ε * (N : ℝ)) * (d : ℝ) := mul_le_mul_of_nonneg_left hd1 (by positivity)
        _ = ε * ((d : ℝ) * (N : ℝ)) := by ring
    linarith
  have heq : (((N + a) / d : ℕ) : ℝ) / (N : ℝ) - 1 / (d : ℝ) =
      ((d : ℝ) * (((N + a) / d : ℕ) : ℝ) - (N : ℝ)) / ((d : ℝ) * (N : ℝ)) := by
    field_simp
  rw [Real.dist_eq, heq, abs_div, abs_of_pos hmul_pos, div_lt_iff₀ hmul_pos]
  linarith

private lemma intersectivityMeasure_eq_of_tendsto {X : Set ℤ} {g : ℕ → ℝ} {c : ℝ}
    (hev : ∀ᶠ N : ℕ in Filter.atTop, (forbidDiffMax X N : ℝ) / (N : ℝ) = g N)
    (hg : Filter.Tendsto g Filter.atTop (nhds c)) :
    intersectivityMeasure X = c := by
  by_contra hne
  have hr : 0 < |intersectivityMeasure X - c| / 2 :=
    div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) two_pos
  have h1 := Metric.tendsto_nhds.mp ((tendsto_forbidDiffMax_div X).congr' hev) _ hr
  have h2 := Metric.tendsto_nhds.mp hg _ hr
  obtain ⟨N, hN1, hN2⟩ := (h1.and h2).exists
  rw [Real.dist_eq] at hN1 hN2
  have htri : |intersectivityMeasure X - c| ≤
      |g N - intersectivityMeasure X| + |g N - c| := by
    rw [abs_sub_comm (g N) (intersectivityMeasure X)]
    exact abs_sub_le (intersectivityMeasure X) (g N) c
  linarith

/-- Exact intersectivity measure of the primes: $\mu(\mathbb{P}) = 1 / 4$. -/
theorem intersectivityMeasure_primeSet : intersectivityMeasure primeSet = 1 / 4 := by
  refine intersectivityMeasure_eq_of_tendsto
      (g := fun N : ℕ ↦ (((N + 3) / 4 : ℕ) : ℝ) / (N : ℝ)) ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨13, fun N hN ↦ ?_⟩
    have hE : N ∉ primeExceptSet := by rw [mem_primeExceptSet_iff]; omega
    rw [forbidDiffMax_primeSet_eq_primeFormula N, primeFormula_eq_nat_div]
    simp only [hE, ↓reduceIte, add_zero]
  · simpa using tendsto_nat_add_div_const_mul 4 3 (by decide : 0 < 4)

/-- Exact intersectivity measure of the shifted squares $S + 1$: $\mu(S + 1) = 1 / 3$. -/
theorem intersectivityMeasure_posSquareSet_add_one :
    intersectivityMeasure (shiftSet posSquareSet 1) = 1 / 3 := by
  refine intersectivityMeasure_eq_of_tendsto
      (g := fun N : ℕ ↦ (((N + 2) / 3 : ℕ) : ℝ) / (N : ℝ)) ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨28, fun N hN ↦ ?_⟩
    have hE : N ∉ sqPlusOneExceptSet := by rw [mem_sqPlusOneExceptSet_iff]; omega
    have hD : N ∉ sqPlusOneDoubleSet := by rw [mem_sqPlusOneDoubleSet_iff]; omega
    rw [forbidDiffMax_posSquareSet_add_one_eq_formula N, sqPlusOneFormula_eq_nat_div]
    simp only [hE, hD, ↓reduceIte, add_zero]
  · simpa using tendsto_nat_add_div_const_mul 3 2 (by decide : 0 < 3)

end IntersectivityMeasure

end ForbiddenDifferences
