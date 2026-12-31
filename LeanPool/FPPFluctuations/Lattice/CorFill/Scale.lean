/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring

/-! Scale constraints for the fine tests. The same concentration parameter is used in
the lower test and in every segment of the subdivided upper chord. -/

public section

open Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

private theorem scaledChordCost_le {B ε L h d : ℝ}
    (hB : 0 < B) (hε : 0 < ε) (hL : 0 < L) (hh : 1 ≤ h) (hd : 0 ≤ d) (hdh : d ≤ h)
    (hscale : (8 * B / ε * L) ^ 4 ≤ h) :
    B * (1 + d) ^ (3 / 4 : ℝ) ≤ (ε * h / L) / 4 := by
  have hh₀ : 0 < h := zero_lt_one.trans_le hh
  have hfour : 8 * B / ε * L ≤ h ^ (1 / 4 : ℝ) := by
    have hpow := Real.rpow_le_rpow (by positivity) hscale (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast_mul (by positivity : 0 ≤ 8 * B / ε * L),
      show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at hpow
  have hcost : (1 + d) ^ (3 / 4 : ℝ) ≤ 2 * h ^ (3 / 4 : ℝ) := by
    refine (Real.rpow_le_rpow (by positivity) (show 1 + d ≤ 2 * h by linarith)
      (by norm_num : (0 : ℝ) ≤ 3 / 4)).trans ?_
    rw [Real.mul_rpow (by norm_num) hh₀.le]
    gcongr
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (x := 2) (by norm_num) (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have hprod := mul_le_mul_of_nonneg_left hfour (Real.rpow_nonneg hh₀.le (3 / 4))
  rw [← Real.rpow_add hh₀, show (3 / 4 + 1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hprod
  have hscaled := mul_le_mul_of_nonneg_right hprod hε.le
  field_simp at hscaled
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  apply (le_div_iff₀ hL).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 4 * L * B), hscaled]

private theorem rate_bound_of_inv_le {v Q h c : ℝ} (hv₀ : 0 < v) (hvQh : Q * v ≤ h)
    (hc : 0 < c) (hQc : c⁻¹ ≤ Q) : v ≤ c * h := by
  have h' : (1 : ℝ) ≤ Q * c := by
    have hh' := mul_le_mul_of_nonneg_right hQc hc.le
    rwa [inv_mul_cancel₀ hc.ne'] at hh'
  have h'' := mul_le_mul_of_nonneg_right h' hv₀.le
  have h''' := mul_le_mul_of_nonneg_left hvQh hc.le
  nlinarith only [h'', h''']

theorem corFill_fine_scales {a B M c₀ c₁ : ℝ} (ha : 0 < a) (hB : 0 < B) (hM : 0 < M)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (K : ℕ) (hK : 10 ≤ K) :
    ∃ U Q T : ℝ, 0 < U ∧ 1 ≤ Q ∧ 1 ≤ T ∧
      ∀ {L h : ℝ}, 2 ≤ L → T * L ^ (8 : ℕ) ≤ h →
        let ℓ := ⌈L * h⌉₊
        let v := h / (Q * L ^ (4 : ℕ))
        ∃ (m n : ℕ) (δ d : ℝ),
          1 ≤ m ∧ 2 * m ≤ 10 * ℓ ∧ 2 * m ≤ K * ℓ ∧ 0 < n ∧
          1 ≤ v ∧ Real.sqrt h / Q ≤ v ∧
          v ≤ c₀ * m ∧ v ≤ c₁ * ℓ ∧
          6 * (K * ℓ : ℝ) / n + 3 ≤ d ∧ B * d + δ ≤ a * m ∧
          B * (Real.sqrt (d * v) + v + (1 + d) ^ (3 / 4 : ℝ)) ≤ δ ∧
          M * (Real.sqrt (ℓ * v) + v) ≤ h ∧ B * m + n * (B + δ) ≤ U * h := by
  let τ := min 1 (a / (4 * B))
  let ε := min 1 (a / 4)
  let S := 1 + 24 * K / τ
  let Q := 1 + (4 * B / ε)^2 + 4 * B / ε + (4 * M)^2 + 2 * M + c₀⁻¹ + c₁⁻¹
  let W := 8 * B / ε
  let T := 1 + 6 / τ + Q^2 + W^4
  let U := 2 * B + (S + 1) * (B + ε)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hQparts : 1 ≤ Q ∧ (4 * B / ε)^2 ≤ Q ∧ 4 * B / ε ≤ Q ∧
      (4 * M)^2 ≤ Q ∧ 2 * M ≤ Q ∧ c₀⁻¹ ≤ Q ∧ c₁⁻¹ ≤ Q := by
    have h₁ : 0 ≤ 4 * B / ε := by positivity
    have h₂ : 0 ≤ c₀⁻¹ := by positivity
    have h₃ : 0 ≤ c₁⁻¹ := by positivity
    dsimp only [Q]
    repeat' constructor
    all_goals linarith only [sq_nonneg (4 * B / ε), sq_nonneg (4 * M), h₁, h₂, h₃, hM]
  obtain ⟨hQ, hQBsq, hQB, hQMsq, hQM, hQc₀, hQc₁⟩ := hQparts
  have hQ₀ : 0 < Q := by linarith
  have hTparts : 1 ≤ T ∧ 6 / τ ≤ T ∧ Q^2 ≤ T ∧ W^4 ≤ T := by
    have h₁ : 0 ≤ 6 / τ := by positivity
    have h₂ : 0 ≤ W^4 := by positivity
    dsimp only [T]
    repeat' constructor
    all_goals linarith only [h₁, h₂, sq_nonneg Q]
  obtain ⟨hT, hTτ, hTQ, hTW⟩ := hTparts
  refine ⟨U, Q, T, by dsimp [U]; positivity, hQ, hT, ?_⟩
  intro L h hL hh ℓ v
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ : 0 < L := by linarith
  have hL4 : 1 ≤ L ^ (4 : ℕ) := one_le_pow₀ hL₁
  have hL8 : 1 ≤ L ^ (8 : ℕ) := one_le_pow₀ hL₁
  have hLpow (j : ℕ) (hj : j ≤ 8) : L ^ j ≤ L ^ (8 : ℕ) := pow_le_pow_right₀ hL₁ hj
  have hTh : T ≤ h := (le_mul_of_one_le_right (by linarith) hL8).trans hh
  have hhL : L ^ (8 : ℕ) ≤ h := (le_mul_of_one_le_left (by positivity) hT).trans hh
  have hLh : L ≤ h := (pow_one L ▸ hLpow 1 (by decide)).trans hhL
  have hh₁ : 1 ≤ h := hT.trans hTh
  have hh₀ : 0 < h := by linarith
  have hmlo : h ≤ (⌈h⌉₊ : ℝ) := Nat.le_ceil h
  have hmhi : (⌈h⌉₊ : ℝ) ≤ 2 * h := by linarith [Nat.ceil_lt_add_one hh₀.le]
  let m := ⌈h⌉₊
  let n := ⌈S * L⌉₊
  let δ := ε * h / L
  let d := τ * h
  have hm : 1 ≤ m := by exact_mod_cast (hh₁.trans hmlo)
  have hml : m ≤ ℓ := Nat.ceil_mono (le_mul_of_one_le_left hh₀.le hL₁)
  have hell : (ℓ : ℝ) ≤ 2 * L * h := by
    have hceil := Nat.ceil_lt_add_one (mul_nonneg hL₀.le hh₀.le)
    dsimp only [ℓ]
    nlinarith only [hceil, le_mul_of_one_le_left hh₀.le hL₁, hh₁]
  have helh : h ≤ (ℓ : ℝ) := hmlo.trans (by exact_mod_cast hml)
  have hnlo : S * L ≤ (n : ℝ) := Nat.le_ceil _
  have hn₀ : (0 : ℝ) < n := (mul_pos hS hL₀).trans_le hnlo
  have hn : 0 < n := by exact_mod_cast hn₀
  have hnhi : (n : ℝ) ≤ (S + 1) * L := by
    have hceil := Nat.ceil_lt_add_one (mul_nonneg hS.le hL₀.le)
    dsimp only [n]
    linarith only [hceil, hL₁]
  have hτ₁ : τ ≤ 1 := min_le_left ..
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hdh : d ≤ h := mul_le_of_le_one_left hh₀.le hτ₁
  have hvQ : v * (Q * L ^ (4 : ℕ)) = h := by
    dsimp only [v]
    field_simp
  have hv₀ : 0 < v := by dsimp only [v]; positivity
  have hvQh : Q * v ≤ h := by
    rw [← hvQ]
    nlinarith only [mul_le_mul_of_nonneg_left hL4 (by positivity : 0 ≤ Q * v)]
  have hsqrtL : L ^ (4 : ℕ) ≤ Real.sqrt h := by
    apply (Real.le_sqrt (by positivity) hh₀.le).mpr
    rwa [← pow_mul]
  have hvlow : Real.sqrt h / Q ≤ v := by
    apply (div_le_iff₀ hQ₀).mpr
    have hs := mul_le_mul_of_nonneg_left hsqrtL (Real.sqrt_nonneg h)
    rw [← pow_two, Real.sq_sqrt hh₀.le] at hs
    apply le_of_mul_le_mul_right _ (by positivity : 0 < L ^ (4 : ℕ))
    nlinarith only [hs, hvQ]
  have hv₁ : 1 ≤ v := by
    have hq : Q ≤ Real.sqrt h := by
      apply (Real.le_sqrt hQ₀.le hh₀.le).mpr
      exact hTQ.trans hTh
    exact ((le_div_iff₀ hQ₀).mpr (by simpa only [one_mul] using hq)).trans hvlow
  have hv₀m : v ≤ c₀ * m := (rate_bound_of_inv_le hv₀ hvQh hc₀ hQc₀).trans
    (mul_le_mul_of_nonneg_left hmlo hc₀.le)
  have hv₁ℓ : v ≤ c₁ * ℓ := (rate_bound_of_inv_le hv₀ hvQh hc₁ hQc₁).trans
    (mul_le_mul_of_nonneg_left helh hc₁.le)
  have hstep : 6 * (K * ℓ : ℝ) / n + 3 ≤ d := by
    have hSτ : 24 * (K : ℝ) ≤ τ * S := by
      dsimp only [S]
      rw [mul_add, mul_one, mul_div_cancel₀ _ hτ.ne']
      linarith
    have hτh : 6 ≤ τ * h := by
      have h := (div_le_iff₀ hτ).mp (show 6 / τ ≤ h from
        hTτ.trans hTh)
      linarith
    have hseg : 6 * (K * ℓ : ℝ) / n ≤ τ * h / 2 := by
      apply (div_le_iff₀ hn₀).mpr
      have h₁ := mul_le_mul_of_nonneg_left hell (by positivity : 0 ≤ 6 * (K : ℝ))
      have h₂ := mul_le_mul_of_nonneg_left hnlo (by positivity : 0 ≤ τ * h / 2)
      have h₃ := mul_le_mul_of_nonneg_right hSτ (by positivity : 0 ≤ L * h)
      nlinarith only [h₁, h₂, h₃]
    dsimp only [d]
    linarith
  have hcost : B * d + δ ≤ a * m := by
    have hτ' : τ * B ≤ a / 4 := by
      have hw := (le_div_iff₀ (show 0 < 4 * B by positivity)).mp (min_le_right 1 (a / (4 * B)))
      change τ * (4 * B) ≤ a at hw
      linarith
    have hε' : ε ≤ a / 4 := min_le_right ..
    have hδ : δ ≤ ε * h := by dsimp only [δ]; exact div_le_self (by positivity) hL₁
    have h₁ := mul_le_mul_of_nonneg_right hτ' hh₀.le
    have h₂ := mul_le_mul_of_nonneg_right hε' hh₀.le
    have h₃ := mul_le_mul_of_nonneg_left hmlo ha.le
    change B * (τ * h) + δ ≤ a * (m : ℝ)
    nlinarith only [hδ, h₁, h₂, h₃, mul_nonneg ha.le hh₀.le]
  have hroot (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ h) :
      Real.sqrt (z * v) ≤ h / (4 * B / ε * L) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hLsq : L ^ (2 : ℕ) ≤ L ^ (4 : ℕ) := pow_le_pow_right₀ hL₁ (by decide)
    have hcoef := mul_le_mul hQBsq hLsq (by positivity) hQ₀.le
    rw [div_pow]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ h * v * (Q * L ^ (4 : ℕ)) := by
        rw [mul_pow]
        gcongr
      _ = h ^ 2 := by rw [mul_assoc, hvQ, sq]
  have hrootB : B * Real.sqrt (d * v) ≤ δ / 4 := by
    have h := mul_le_mul_of_nonneg_left (hroot d hd hdh) hB.le
    convert h using 1
    dsimp only [δ]
    field_simp
  have hvB : B * v ≤ δ / 4 := by
    have hL' : L ≤ L ^ (4 : ℕ) := by
      simpa only [pow_one] using pow_le_pow_right₀ hL₁ (show 1 ≤ 4 by decide)
    have h' := mul_le_mul_of_nonneg_left
      (mul_le_mul hQB hL' hL₀.le hQ₀.le) hv₀.le
    rw [hvQ] at h'
    dsimp only [δ]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    apply (le_div_iff₀ hL₀).mpr
    have h'' := mul_le_mul_of_nonneg_right h' hε.le
    field_simp at h''
    nlinarith only [h'']
  have hmeanB : B * (1 + d) ^ (3 / 4 : ℝ) ≤ δ / 4 := by
    apply scaledChordCost_le hB hε hL₀ hh₁ hd hdh
    change (W * L) ^ 4 ≤ h
    rw [mul_pow]
    exact (mul_le_mul hTW (hLpow 4 (by decide)) (by positivity) (by linarith)).trans hh
  have hlowert : M * (Real.sqrt (ℓ * v) + v) ≤ h := by
    have hL' : L ≤ L ^ (4 : ℕ) := by
      simpa only [pow_one] using pow_le_pow_right₀ hL₁ (show 1 ≤ 4 by decide)
    have hcoef := mul_le_mul hQMsq hL' hL₀.le hQ₀.le
    have hroot' : Real.sqrt (ℓ * v) ≤ h / (2 * M) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [div_pow]
      apply (le_div_iff₀ (by positivity)).mpr
      have h₁ := mul_le_mul_of_nonneg_right hell (by positivity : 0 ≤ v * (2 * M)^2)
      have h₂ := mul_le_mul_of_nonneg_left hcoef (by positivity : 0 ≤ h * v)
      nlinarith only [h₁, h₂, congrArg (h * ·) hvQ, mul_nonneg (by positivity : 0 ≤
        h * L * v) (sq_nonneg M)]
    have h₁ := mul_le_mul_of_nonneg_left hroot' hM.le
    field_simp at h₁
    have h₂ := mul_le_mul_of_nonneg_right hQM hv₀.le
    nlinarith only [h₁, h₂, hvQh]
  have hub : B * m + n * (B + δ) ≤ U * h := by
    have hδ₀ : 0 ≤ δ := by dsimp only [δ]; positivity
    have heq : L * δ = ε * h := by dsimp only [δ]; field_simp
    have h₁ := mul_le_mul_of_nonneg_left hmhi hB.le
    have h₂ := mul_le_mul_of_nonneg_right hnhi (show 0 ≤ B + δ by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hLh (show 0 ≤ (S + 1) * B by positivity)
    have h₄ := mul_le_mul_of_nonneg_left heq.le (show 0 ≤ S + 1 by positivity)
    dsimp only [U]
    nlinarith only [h₁, h₂, h₃, h₄]
  refine ⟨m, n, δ, d, hm, by omega, ?_, hn, hv₁, hvlow, hv₀m, hv₁ℓ,
    hstep, hcost, ?_, hlowert, hub⟩
  · exact (Nat.mul_le_mul_left 2 hml).trans (Nat.mul_le_mul_right ℓ (by omega))
  · have hδ₀ : 0 ≤ δ := by dsimp only [δ]; positivity
    nlinarith only [hrootB, hvB, hmeanB, hδ₀]

end FPPLattice
