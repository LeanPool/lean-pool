/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.Gh
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Properties of `j_{t₀}` (`lem:jc`)

Lemma `lem:jc` and its proof: for
`t₀, τ ∈ [0,1]` and `p > 2`, the functions `g_{t₀}`, `h_{t₀}`, `j_{t₀}` of `eq:gh`
(`ratioG`, `ratioH`, `ratioJ`) satisfy

* (j1) `|g_{t₀}(τ)| ≤ |τ - t₀|` and `|h_{t₀}(τ)| ≤ |τ - t₀|`;
* (j2) `j_{t₀}(τ) ≥ 0`, with equality exactly when `τ = t₀`;
* (j3) `p j_{t₀}(τ) = τ^{p-1}(1-t₀)^p + (1-τ)^{p-1}t₀^p - τ^{p-1}(1-τ)^{p-1}`, and its
  consequence `eq:j-diff` for `j_{t₀} - j_{1/2}`.

The helpers evaluate the interval integrals by `integral_rpow` (after the substitution
`s ↦ 1 - s`), write `j_{t₀}(τ)` as one interval integral whose integrand has the sign of `τ - s`,
and bound the integrands by `1` on `[0,1]`.
-/

public section

namespace PLaplace.Paper

section A2Helpers

/-- `∫_a^b s^{p-1} ds = (b^p - a^p)/p` for `p > 2`. -/
theorem A2_integral_rpow (p : ℝ) (hp : 2 < p) (a b : ℝ) :
    ∫ s in a..b, s ^ (p - 1) = (b ^ p - a ^ p) / p := by
  rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel]

/-- `∫_a^b (1-s)^{p-1} ds = ((1-a)^p - (1-b)^p)/p` for `p > 2`. -/
theorem A2_integral_one_sub_rpow (p : ℝ) (hp : 2 < p) (a b : ℝ) :
    ∫ s in a..b, (1 - s) ^ (p - 1) = ((1 - a) ^ p - (1 - b) ^ p) / p := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (p - 1)) 1,
    A2_integral_rpow p hp]

/-- `x^p = x^{p-1} x` for `x ≥ 0` and `p > 2`. -/
theorem A2_rpow_eq_mul (p : ℝ) (hp : 2 < p) {x : ℝ} (hx : 0 ≤ x) :
    x ^ p = x ^ (p - 1) * x := by
  have h := Real.rpow_add_one' hx (y := p - 1) (by linarith)
  rwa [sub_add_cancel] at h

/-- `(1/2)^p = 2^{-p}`. -/
theorem A2_half_rpow (p : ℝ) : ((1 : ℝ) / 2) ^ p = (2 : ℝ) ^ (-p) := by
  rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]

/-- (j3): `p j_{t₀}(τ) = τ^{p-1}(1-t₀)^p + (1-τ)^{p-1}t₀^p - τ^{p-1}(1-τ)^{p-1}`. -/
theorem A2_j3 (p : ℝ) (hp : 2 < p) (t₀ τ : unitInterval) :
    p * ratioJ p hp t₀ τ = (τ : ℝ) ^ (p - 1) * (1 - (t₀ : ℝ)) ^ p +
        (1 - (τ : ℝ)) ^ (p - 1) * (t₀ : ℝ) ^ p - (τ : ℝ) ^ (p - 1) * (1 - (τ : ℝ)) ^ (p - 1) := by
  have hp0 : p ≠ 0 := by linarith
  have hτ0 : (0 : ℝ) ≤ τ := τ.property.1
  have hτ1 : (0 : ℝ) ≤ 1 - τ := sub_nonneg.mpr τ.property.2
  unfold ratioJ ratioG ratioH
  rw [A2_integral_rpow p hp, A2_integral_one_sub_rpow p hp, A2_rpow_eq_mul p hp hτ0,
    A2_rpow_eq_mul p hp hτ1]
  field_simp
  ring

/-- A point of the oriented segment `Ι t₀ τ` between two points of `[0,1]` lies in `[0,1]`. -/
theorem A2_mem_of_mem_uIoc {t₀ τ : unitInterval} {s : ℝ} (hs : s ∈ Set.uIoc (t₀ : ℝ) τ) :
    0 ≤ s ∧ s ≤ 1 := by
  have h0 := t₀.property.1
  have h1 := t₀.property.2
  have h2 := τ.property.1
  have h3 := τ.property.2
  rcases Set.mem_uIoc.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

/-- (j1) for `g`: `|g_{t₀}(τ)| ≤ |τ - t₀|`. -/
theorem A2_j1G (p : ℝ) (hp : 2 < p) (t₀ τ : unitInterval) :
    |ratioG p hp t₀ τ| ≤ |(τ : ℝ) - t₀| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (t₀ : ℝ)) (b := (τ : ℝ))
    (C := 1) (f := fun s : ℝ => (1 - s) ^ (p - 1)) (fun s hs => by
      obtain ⟨hs0, hs1⟩ := A2_mem_of_mem_uIoc hs
      have h1s : (0 : ℝ) ≤ 1 - s := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h1s _)]
      exact Real.rpow_le_one h1s (by linarith) (by linarith))
  rw [Real.norm_eq_abs, one_mul] at h
  exact h

/-- (j1) for `h`: `|h_{t₀}(τ)| ≤ |τ - t₀|`. -/
theorem A2_j1H (p : ℝ) (hp : 2 < p) (t₀ τ : unitInterval) :
    |ratioH p hp t₀ τ| ≤ |(τ : ℝ) - t₀| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (t₀ : ℝ)) (b := (τ : ℝ))
    (C := 1) (f := fun s : ℝ => s ^ (p - 1)) (fun s hs => by
      obtain ⟨hs0, hs1⟩ := A2_mem_of_mem_uIoc hs
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hs0 _)]
      exact Real.rpow_le_one hs0 hs1 (by linarith))
  rw [Real.norm_eq_abs, one_mul] at h
  unfold ratioH
  rw [abs_neg]
  exact h

/-- `j_{t₀}(τ) = ∫_{t₀}^τ [τ^{p-1}(1-s)^{p-1} - (1-τ)^{p-1}s^{p-1}] ds`. -/
theorem A2_ratioJ_eq_integral (p : ℝ) (hp : 2 < p) (t₀ τ : unitInterval) :
    ratioJ p hp t₀ τ = ∫ s in (t₀ : ℝ)..(τ : ℝ),
      ((τ : ℝ) ^ (p - 1) * (1 - s) ^ (p - 1) - (1 - (τ : ℝ)) ^ (p - 1) * s ^ (p - 1)) := by
  have hc : Continuous fun s : ℝ => s ^ (p - 1) := Real.continuous_rpow_const (by linarith)
  have hc' : Continuous fun s : ℝ => (1 - s) ^ (p - 1) :=
    hc.comp (continuous_const.sub continuous_id)
  rw [intervalIntegral.integral_sub ((hc'.const_mul _).intervalIntegrable _ _)
    ((hc.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  unfold ratioJ ratioG ratioH
  ring

/-- For `0 ≤ s < τ ≤ 1`, the integrand of `A2_ratioJ_eq_integral` is positive. -/
theorem A2_integrand_pos (p : ℝ) (hp : 2 < p) {τ s : ℝ} (hs0 : 0 ≤ s) (hsτ : s < τ)
    (hτ1 : τ ≤ 1) : 0 < τ ^ (p - 1) * (1 - s) ^ (p - 1) - (1 - τ) ^ (p - 1) * s ^ (p - 1) := by
  have h1s : 0 ≤ 1 - s := by linarith
  have h1τ : 0 ≤ 1 - τ := by linarith
  rw [← Real.mul_rpow (by linarith) h1s, ← Real.mul_rpow h1τ hs0, sub_pos]
  exact Real.rpow_lt_rpow (mul_nonneg h1τ hs0) (by nlinarith) (by linarith)

/-- For `0 ≤ τ < s ≤ 1`, the integrand of `A2_ratioJ_eq_integral` is negative. -/
theorem A2_integrand_neg (p : ℝ) (hp : 2 < p) {τ s : ℝ} (hτ0 : 0 ≤ τ) (hτs : τ < s)
    (hs1 : s ≤ 1) : τ ^ (p - 1) * (1 - s) ^ (p - 1) - (1 - τ) ^ (p - 1) * s ^ (p - 1) < 0 := by
  have h1s : 0 ≤ 1 - s := by linarith
  have h1τ : 0 ≤ 1 - τ := by linarith
  rw [← Real.mul_rpow hτ0 h1s, ← Real.mul_rpow h1τ (by linarith), sub_neg]
  exact Real.rpow_lt_rpow (mul_nonneg hτ0 h1s) (by nlinarith) (by linarith)

/-- (j2), strict part: `j_{t₀}(τ) > 0` for `τ ≠ t₀`. -/
theorem A2_ratioJ_pos (p : ℝ) (hp : 2 < p) {t₀ τ : unitInterval} (hne : τ ≠ t₀) :
    0 < ratioJ p hp t₀ τ := by
  have hc : Continuous fun s : ℝ => s ^ (p - 1) := Real.continuous_rpow_const (by linarith)
  have hF : Continuous fun s : ℝ =>
      (τ : ℝ) ^ (p - 1) * (1 - s) ^ (p - 1) - (1 - (τ : ℝ)) ^ (p - 1) * s ^ (p - 1) :=
    ((hc.comp (continuous_const.sub continuous_id)).const_mul _).sub (hc.const_mul _)
  have ht0 := t₀.property.1
  have ht1 := t₀.property.2
  have hτ0 := τ.property.1
  have hτ1 := τ.property.2
  rw [A2_ratioJ_eq_integral]
  rcases lt_or_gt_of_ne (fun h : (t₀ : ℝ) = τ => hne (Subtype.ext h.symm)) with h | h
  · exact intervalIntegral.intervalIntegral_pos_of_pos_on (hF.intervalIntegrable _ _)
      (fun s hs => A2_integrand_pos p hp (by linarith [hs.1]) hs.2 hτ1) h
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hF.neg.intervalIntegrable _ _)
      (fun s hs => neg_pos.mpr (A2_integrand_neg p hp hτ0 hs.1 (by linarith [hs.2]))) h

/-- (j2), zero part: `j_{t₀}(t₀) = 0`. -/
theorem A2_ratioJ_self (p : ℝ) (hp : 2 < p) (t₀ : unitInterval) : ratioJ p hp t₀ t₀ = 0 := by
  rw [A2_ratioJ_eq_integral, intervalIntegral.integral_same]

end A2Helpers

/-- `lem:jc`: the bounds (j1), the sign and zero set (j2), and the formula
(j3) with its consequence (`eq:j-diff`). -/
theorem lem_jc (p : ℝ) (hp : 2 < p) (t₀ τ : unitInterval) :
    -- (j1)
    (|ratioG p hp t₀ τ| ≤ |(τ : ℝ) - t₀| ∧ |ratioH p hp t₀ τ| ≤ |(τ : ℝ) - t₀|) ∧
    -- (j2)
    (0 ≤ ratioJ p hp t₀ τ ∧ (ratioJ p hp t₀ τ = 0 ↔ τ = t₀)) ∧
    -- (j3)
    p * ratioJ p hp t₀ τ = (τ : ℝ) ^ (p - 1) * (1 - (t₀ : ℝ)) ^ p +
        (1 - (τ : ℝ)) ^ (p - 1) * (t₀ : ℝ) ^ p - (τ : ℝ) ^ (p - 1) * (1 - (τ : ℝ)) ^ (p - 1) ∧
    p * (ratioJ p hp t₀ τ - ratioJ p hp ⟨1 / 2, by norm_num, by norm_num⟩ τ) =
      (τ : ℝ) ^ (p - 1) * ((1 - (t₀ : ℝ)) ^ p - (2 : ℝ) ^ (-p)) +
        (1 - (τ : ℝ)) ^ (p - 1) * ((t₀ : ℝ) ^ p - (2 : ℝ) ^ (-p)) := by
  refine ⟨⟨A2_j1G p hp t₀ τ, A2_j1H p hp t₀ τ⟩, ⟨?_, ?_⟩, A2_j3 p hp t₀ τ, ?_⟩
  · by_cases h : τ = t₀
    · subst h
      exact (A2_ratioJ_self p hp τ).ge
    · exact (A2_ratioJ_pos p hp h).le
  · constructor
    · intro h0
      by_contra hne
      exact (A2_ratioJ_pos p hp hne).ne' h0
    · rintro rfl
      exact A2_ratioJ_self p hp τ
  · rw [mul_sub, A2_j3 p hp t₀ τ, A2_j3 p hp ⟨1 / 2, by norm_num, by norm_num⟩ τ]
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    simp only [hhalf, A2_half_rpow]
    ring

end PLaplace.Paper

end
