/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.BinomialMoments
import Mathlib.Tactic

/-! Quantitative convolution of two binomial laws when one component has
sufficient variance. The proof uses a central window instead of a local CLT. -/

@[expose] public section
open Finset Real
namespace IrregularRegular

/-- The exact mass of the sum of two independent binomial variables. -/
noncomputable def convolutionMass (n m k : ℕ) (p q : ℝ) : ℝ := by
  classical
  exact ∑ i ∈ range (m + 1), ∑ j ∈ range (n + 1),
    if j + i = k then binMass n j p * binMass m i q else 0

theorem convolutionMass_comm (n m k : ℕ) (p q : ℝ) :
    convolutionMass n m k p q = convolutionMass m n k q p := by
  unfold convolutionMass
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [add_comm i j, mul_comm]

theorem binVariance_nonneg (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    0 ≤ binVariance n p :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hp (sub_nonneg.mpr hq))

theorem binVariance_le_means (n : ℕ) (p : ℝ) :
    binVariance n p ≤ (n : ℝ) * p ∧ binVariance n p ≤ (n : ℝ) - (n : ℝ) * p := by
  have hN : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg p]) hN
  · have hh : p * (1 - p) ≤ 1 - p := by nlinarith only [sq_nonneg (1 - p)]
    exact (mul_le_mul_of_nonneg_left hh hN).trans_eq (by ring)

/-- The larger-variance binomial absorbs the deviation and every point of the
other binomial's central window. -/
theorem convolutionMass_ge_of_large_variance (K : ℝ) (hK : 0 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ n m k : ℕ, ∀ p q : ℝ,
      0 < p → p < 1 → 0 ≤ q → q ≤ 1 →
      binVariance m q ≤ binVariance n p → 2 * K + 32 ≤ binVariance n p →
      |(k : ℝ) - (n : ℝ) * p - (m : ℝ) * q| ≤ K →
      c / sqrt (binVariance n p + 1) ≤ convolutionMass n m k p q := by
  obtain ⟨c, hc, hlocal⟩ := binMass_ge_of_standardized_error (K ^ 2 * 2 + 16) (by positivity)
  refine ⟨3 * c / 4, by positivity, ?_⟩
  intro n m k p q hp hp' hq hq' hcmp hbig herr
  classical
  let V := binVariance n p
  let W := binVariance m q
  let R := 2 * sqrt (W + 1)
  let S := (range (m + 1)).filter (fun i : ℕ => |(i : ℝ) - (m : ℝ) * q| ≤ R)
  have hV : 0 < V := by change 2 * K + 32 ≤ V at hbig; linarith only [hbig, hK]
  have hVOne : 1 ≤ V := by change 2 * K + 32 ≤ V at hbig; linarith only [hbig, hK]
  have hW : 0 ≤ W := binVariance_nonneg m hq hq'
  have hRnon : 0 ≤ R := by dsimp [R]; positivity
  have hR2 : R ^ 2 = 4 * (W + 1) := by
    dsimp [R]
    rw [mul_pow, sq_sqrt (by linarith only [hW])]
    norm_num
  have hRle : R ≤ V / 2 := by
    change W ≤ V at hcmp
    change 2 * K + 32 ≤ V at hbig
    have hV32 : 32 ≤ V := by linarith only [hbig, hK]
    have hprod := mul_nonneg (show 0 ≤ V - 32 by linarith only [hV32])
      (show 0 ≤ V + 16 by linarith only [hV])
    have hsq : R ^ 2 ≤ (V / 2) ^ 2 := by nlinarith only [hR2, hcmp, hprod]
    by_contra! ht
    have hM := mul_pos (show 0 < R - V / 2 by linarith only [ht])
      (show 0 < R + V / 2 by linarith only [hRnon, hV])
    nlinarith only [hM, hsq]
  have hKR : K + R ≤ V := by change 2 * K + 32 ≤ V at hbig; linarith only [hRle, hbig]
  have hcentral : 3 / 4 ≤ ∑ i ∈ S, binMass m i q := central_binMass m hq hq'
  let L := c / sqrt (V + 1)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hterm (i : ℕ) (hi : i ∈ S) :
      L * binMass m i q ≤ ∑ j ∈ range (n + 1),
        if j + i = k then binMass n j p * binMass m i q else 0 := by
    have hiR : |(i : ℝ) - (m : ℝ) * q| ≤ R := (mem_filter.mp hi).2
    have hjR : |(k : ℝ) - (i : ℝ) - (n : ℝ) * p| ≤ K + R := by
      have hh := abs_sub ((k : ℝ) - (n : ℝ) * p - (m : ℝ) * q) ((i : ℝ) - (m : ℝ) * q)
      rw [show (k : ℝ) - (n : ℝ) * p - (m : ℝ) * q - ((i : ℝ) - (m : ℝ) * q) =
        (k : ℝ) - (i : ℝ) - (n : ℝ) * p by ring] at hh
      exact hh.trans (add_le_add herr hiR)
    have hmean := binVariance_le_means n p
    change V ≤ (n : ℝ) * p ∧ V ≤ (n : ℝ) - (n : ℝ) * p at hmean
    have hji : i ≤ k := by
      have hh : (i : ℝ) ≤ k := by linarith only [(abs_le.mp hjR).1, hmean.1, hKR]
      exact_mod_cast hh
    let j := k - i
    have hjE : (j : ℝ) = (k : ℝ) - (i : ℝ) := Nat.cast_sub hji
    have hjN : j ≤ n := by
      have hh : (j : ℝ) ≤ n := by linarith only [(abs_le.mp hjR).2, hmean.2, hKR, hjE]
      exact_mod_cast hh
    have hsq : ((j : ℝ) - (n : ℝ) * p) ^ 2 ≤ (K ^ 2 * 2 + 16) * V := by
      have hK0 : 0 ≤ K + R := add_nonneg hK hRnon
      have hf := pow_le_pow_left₀ (abs_nonneg ((k : ℝ) - (i : ℝ) - (n : ℝ) * p)) hjR 2
      rw [sq_abs, ← hjE] at hf
      have hP := sq_nonneg (K - R)
      have hKmul := mul_le_mul_of_nonneg_left hVOne (show 0 ≤ 2 * K ^ 2 by positivity)
      change W ≤ V at hcmp
      nlinarith only [hf, hP, hKmul, hR2, hcmp, hVOne]
    have hloc : L ≤ binMass n j p := hlocal n j hjN p hp hp' hV hsq
    have hjk : j + i = k := Nat.sub_add_cancel hji
    have hjmem : j ∈ range (n + 1) := mem_range.mpr (Nat.lt_succ_of_le hjN)
    refine (mul_le_mul_of_nonneg_right hloc (binMass_nonneg m i hq hq')).trans ?_
    simpa only [ite_eq_left hjk] using
      (single_le_sum (f := fun j => if j + i = k then binMass n j p * binMass m i q else 0)
        (fun j _ => by
          split
          · exact mul_nonneg (binMass_nonneg n j hp.le hp'.le) (binMass_nonneg m i hq hq')
          · exact le_rfl) hjmem)
  change 3 * c / 4 / sqrt (V + 1) ≤ convolutionMass n m k p q
  calc
    _ = L * (3 / 4) := by dsimp [L]; ring
    _ ≤ L * (∑ i ∈ S, binMass m i q) := mul_le_mul_of_nonneg_left hcentral hL
    _ ≤ convolutionMass n m k p q := by
      rw [mul_sum, convolutionMass]
      refine (sum_le_sum hterm).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
      intro i _ _
      exact sum_nonneg fun j _ => by
        split
        · exact mul_nonneg (binMass_nonneg n j hp.le hp'.le) (binMass_nonneg m i hq hq')
        · exact le_rfl

theorem convolutionMass_term {n m k i j : ℕ} {p q : ℝ}
    (hi : i ≤ m) (hj : j ≤ n) (hij : j + i = k)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    binMass n j p * binMass m i q ≤ convolutionMass n m k p q := by
  unfold convolutionMass
  have hnon (u v : ℕ) : 0 ≤ (if v + u = k then binMass n v p * binMass m u q else 0) := by
    split
    · exact mul_nonneg (binMass_nonneg n v hp hp') (binMass_nonneg m u hq hq')
    · exact le_rfl
  have h := single_le_sum (f := fun v => if v + i = k then binMass n v p * binMass m i q else 0)
    (fun v _ => hnon i v) (mem_range.mpr (Nat.lt_succ_of_le hj))
  exact (by simpa only [ite_eq_left hij] using h : _ ≤ _).trans
    (single_le_sum (fun u _ => sum_nonneg (fun v _ => hnon u v)) (mem_range.mpr (Nat.lt_succ_of_le
      hi)))

/-- Complementing both binomial variables complements their sum. -/
theorem convolutionMass_symm {n m k : ℕ} (hk : k ≤ n + m) (p q : ℝ) :
    convolutionMass n m (n + m - k) (1 - p) (1 - q) = convolutionMass n m k p q := by
  unfold convolutionMass
  refine sum_bij (fun i _ => m - i) (fun i hi => mem_range.mpr (by omega)) ?_ ?_ ?_
  · intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    omega
  · intro j hj
    have hj' := mem_range.mp hj
    exact ⟨m - j, mem_range.mpr (by omega), by omega⟩
  · intro i hi
    have hi' : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
    refine sum_bij (fun j _ => n - j) (fun j hj => mem_range.mpr (by omega)) ?_ ?_ ?_
    · intro j hj l hl he
      have hj' := mem_range.mp hj
      have hl' := mem_range.mp hl
      omega
    · intro j hj
      have hj' := mem_range.mp hj
      exact ⟨n - j, mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
      have he : j + i = n + m - k ↔ (n - j) + (m - i) = k := by omega
      by_cases h : j + i = n + m - k
      · have hn := binMass_symm (Nat.sub_le n j) p
        have hm := binMass_symm (Nat.sub_le m i) q
        rw [Nat.sub_sub_self hj'] at hn
        rw [Nat.sub_sub_self hi'] at hm
        simp only [ite_eq_left h, ite_eq_left (he.mp h), hn, hm]
      · simp only [ite_eq_right h, ite_eq_right (fun h' => h (he.mpr h'))]

end IrregularRegular
