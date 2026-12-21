/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/

/- Lean Pool moved this file from lean-hadwiger and ported it to its pinned Mathlib. -/
module

public import LeanPool.Hadwiger.Covering
public import LeanPool.Hadwiger.Cube

/-!
# The asymptotic covering bound

The scale is the one chosen in the paper. Elementary inequalities give a uniform
linear remainder inside the factor of two to the dimension.
-/

open Filter Set
open scoped ENat ENNReal Topology

namespace Hadwiger

public section

/-- The scale used in the proof of Theorem 2. -/
@[expose]
noncomputable def asymptoticScale (d : ℕ) : ℝ := 1 / ((d : ℝ) * Real.log (d : ℝ))

private theorem exp_le_one_add_two_mul {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  calc
    Real.exp x ≤ 1 / (1 - x) := Real.exp_bound_div_one_sub_of_interval hx (by linarith)
    _ ≤ 1 + 2 * x := by
      apply (div_le_iff₀ hpos).mpr
      nlinarith [mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith)]

/-- The explicit bound has the second logarithmic term and an absolute linear remainder. -/
theorem explicitCoveringBound_le_asymptotic (d : ℕ) (hd : 1 ≤ d)
    (hLog : 4 ≤ Real.log (d : ℝ)) :
    asymptoticScale d ∈ Ioo (0 : ℝ) (1 / 2) ∧
      (explicitCoveringBound d (asymptoticScale d) : ℝ) ≤
        (2 : ℝ) ^ d * ((d : ℝ) * Real.log (d : ℝ) +
          d * Real.log (Real.log (d : ℝ)) + 23 * d) := by
  let L := Real.log (d : ℝ)
  let δ := asymptoticScale d
  let a := (2 - 2 * δ) / (1 - 2 * δ)
  let b := Real.log (4 / δ + 2)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := zero_lt_one.trans_le hdR
  have hL : 4 ≤ L := hLog
  have hL0 : 0 < L := by linarith
  have hDL : 4 ≤ (d : ℝ) * L := hL.trans (le_mul_of_one_le_left hL0.le hdR)
  have hδeq : δ = 1 / ((d : ℝ) * L) := rfl
  have hδ0 : 0 < δ := by rw [hδeq]; positivity
  have hδ4 : δ ≤ 1 / 4 := by
    rw [hδeq]
    exact one_div_le_one_div_of_le (by norm_num) hDL
  have hr : 0 < 1 - 2 * δ := by linarith
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hr.le
  have ha : a ≤ 2 * Real.exp (2 * δ) := calc
    a ≤ 2 * (1 + 2 * δ) := by
      apply (div_le_iff₀ hr).mpr
      nlinarith [mul_nonneg hδ0.le (show 0 ≤ 1 - 4 * δ by linarith)]
    _ ≤ _ := by gcongr; linarith [Real.add_one_le_exp (2 * δ)]
  have he : (d : ℝ) * (2 * δ) = 2 / L := by
    rw [hδeq]
    field_simp [hd0.ne', hL0.ne']
  have hp : a ^ d ≤ 2 ^ d * (1 + 4 / L) := calc
    a ^ d ≤ (2 * Real.exp (2 * δ)) ^ d := pow_le_pow_left₀ ha0 ha _
    _ = 2 ^ d * Real.exp (2 / L) := by rw [mul_pow, ← Real.exp_natCast_mul, he]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hx : 2 / L ≤ 1 / 2 := (div_le_iff₀ hL0).mpr (by linarith)
      have h := exp_le_one_add_two_mul (by positivity : 0 ≤ 2 / L) hx
      convert h using 1; ring
  have hb0 : 0 ≤ b := by
    apply Real.log_nonneg
    linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hδ0.le]
  have hb : b ≤ L + Real.log L + 5 := by
    have hδinv : 4 / δ = 4 * (d : ℝ) * L := by
      rw [hδeq]
      field_simp
    calc
      b ≤ Real.log (6 * (d : ℝ) * L) := by
        apply Real.log_le_log (by positivity)
        rw [hδinv]
        nlinarith only [hDL]
      _ = Real.log 6 + L + Real.log L := by
        rw [Real.log_mul (by positivity) hL0.ne', Real.log_mul (by norm_num) hd0.ne']
      _ ≤ L + Real.log L + 5 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (6:ℝ))]
  have hB : L + Real.log L + 5 ≤ 4 * L := by
    linarith [Real.log_le_sub_one_of_pos hL0]
  have hprod : (1 + 4 / L) * (L + Real.log L + 5) ≤ L + Real.log L + 21 := by
    have h : (L + Real.log L + 5) / L ≤ 4 := (div_le_iff₀ hL0).mpr hB
    calc
      _ = L + Real.log L + 5 + 4 * ((L + Real.log L + 5) / L) := by ring
      _ ≤ _ := by linarith
  have hmain : (d : ℝ) * a ^ d * b ≤ 2 ^ d * (d * (L + Real.log L + 21)) := calc
    (d : ℝ) * a ^ d * b ≤ d * (2 ^ d * (1 + 4 / L)) * (L + Real.log L + 5) := by
      gcongr
    _ = 2 ^ d * (d * ((1 + 4 / L) * (L + Real.log L + 5))) := by ring
    _ ≤ _ := by gcongr
  have hCeil := Nat.ceil_lt_add_one (show 0 ≤ (d : ℝ) * a ^ d * b by positivity)
  have hp1 : 1 ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hAbsorb : 1 ≤ (2 : ℝ) ^ d * d := one_le_mul_of_one_le_of_one_le hp1 hdR
  refine ⟨⟨hδ0, by linarith⟩, ?_⟩
  have hcast : (explicitCoveringBound d δ : ℝ) = 1 + (⌈(d : ℝ) * a ^ d * b⌉₊ : ℝ) := by
    simp [explicitCoveringBound, a, b]
  rw [hcast]
  have hchange : (2 : ℝ) ^ d * (d * L + d * Real.log L + 23 * d) =
      2 ^ d * (d * (L + Real.log L + 21)) + 2 * (2 ^ d * d) := by ring
  change _ ≤ (2 : ℝ) ^ d * (d * L + d * Real.log L + 23 * d)
  rw [hchange]
  linarith only [hmain, hAbsorb, hCeil]

/-- Proposition 3 bounds the supremum of homothetic covering numbers at each scale. -/
theorem worstCaseCoveringNumber_le_explicit {d : ℕ} (hd : 0 < d)
    {δ : ℝ} (hδ : δ ∈ Ioo 0 (1 / 2)) :
    worstCaseCoveringNumber d ≤ (explicitCoveringBound d δ : ℕ∞) := by
  apply iSup_le
  intro K
  refine (homotheticCoveringNumber_le K.val (r := 1 - δ) ⟨?_, ?_⟩).trans ?_
  · linarith [hδ.2]
  · linarith [hδ.1]
  · have hDim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by simpa using hd
    simpa using translativeCoveringNumber_le_explicit K.val K.property hDim hδ

/-- Theorem 2 with an absolute constant of 23 for the linear remainder. -/
theorem eventually_worstCaseCoveringNumber_le :
    ∀ᶠ d : ℕ in atTop,
      (worstCaseCoveringNumber d : ℝ≥0∞) ≤
        ENNReal.ofReal ((2 : ℝ) ^ d * ((d : ℝ) * Real.log (d : ℝ) +
          d * Real.log (Real.log (d : ℝ)) + 23 * d)) := by
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), ht.eventually_ge_atTop (4 : ℝ)] with d hd hLog
  obtain ⟨hδ, hBound⟩ := explicitCoveringBound_le_asymptotic d hd hLog
  have hd0 : 0 < d := hd
  exact (ENat.toENNReal_mono (worstCaseCoveringNumber_le_explicit hd0 hδ)).trans
    (by simpa using ENNReal.ofReal_le_ofReal hBound)

/-- The optimal exponential rate expressed with an eventual polynomial prefactor. -/
theorem eventually_worstCaseCoveringNumber_rate :
    ∀ᶠ d : ℕ in atTop, (2 : ℝ≥0∞) ^ d ≤ (worstCaseCoveringNumber d : ℝ≥0∞) ∧
      (worstCaseCoveringNumber d : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ d * (d : ℝ) ^ 3) := by
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_worstCaseCoveringNumber_le,
    eventually_ge_atTop (23 : ℕ), ht.eventually_ge_atTop (4 : ℝ)] with d hB hd hL
  change 4 ≤ Real.log (d : ℝ) at hL
  have hdR : (23 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hL0 : 0 < Real.log (d : ℝ) := by linarith
  have hA := Real.log_le_sub_one_of_pos hd0
  have hB' := Real.log_le_sub_one_of_pos hL0
  refine ⟨?_, hB.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · simpa using ENat.toENNReal_mono (pow_two_le_worstCaseCoveringNumber d)
  · gcongr
    calc
      (d : ℝ) * Real.log (d : ℝ) + d * Real.log (Real.log (d : ℝ)) + 23 * d ≤ d * (3 * d) := by
        rw [← mul_add, mul_comm 23 (d : ℝ), ← mul_add]
        gcongr
        linarith
      _ ≤ (d : ℝ) ^ 3 := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (by nlinarith) hd0.le

end

end Hadwiger
