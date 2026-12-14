/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Good.Scales
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Asymptotic
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Sizes
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Scale comparisons for the strip diameter and the pointwise mark mass (pl:4385–4400). -/

public section

open Filter

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- All fixed repair and encounter slacks fit within the tolerance of the long-strip estimate. -/
theorem good_long_slack {g c h : ℝ} (hg : 0 < g) (hc : 0 < c) (hh : 0 < h) (A B : ℝ) :
    ∀ᶠ n : ℝ in atTop,
      max (Real.log n ^ A) (Real.log n ^ B) * (g * n ^ (-(1 / 200 : ℝ))) ≤
        n ^ (-(1 / 1000 : ℝ)) * (c * n ^ (h / 100 / 10)) := by
  let b : ℝ := h / 100 / 10 + 1 / 200 - 1 / 1000
  have hb : 0 < b := by dsimp only [b]; linarith
  filter_upwards [repair_eventually_log_rpow_le A hb (div_pos hc hg),
    repair_eventually_log_rpow_le B hb (div_pos hc hg), eventually_ge_atTop (1 : ℝ)]
    with n ha hb hn
  have hn₀ := zero_lt_one.trans_le hn
  calc
    _ ≤ (c / g * n ^ b) * (g * n ^ (-(1 / 200 : ℝ))) :=
      mul_le_mul_of_nonneg_right (max_le ha hb) (by positivity)
    _ = _ := by
      rw [mul_mul_mul_comm, div_mul_cancel₀ _ hg.ne', ← Real.rpow_add hn₀,
        mul_left_comm, ← Real.rpow_add hn₀]
      congr 2
      dsimp only [b]
      ring

/-- The selected cuts lie in the interior interval where the long-strip diameter applies. -/
theorem good_long_cut_times {h he : ℝ} (hh : 0 < h) (hhe : h < he / 2) :
    ∀ᶠ n : ℝ in atTop, ∀ N u : ℝ, N ≤ 3 * n ^ (1 + h / 100) →
      n ^ (1 - h / 16) ≤ u → u < N / 2 →
      N * n ^ (-he) ≤ u ∧ u ≤ N - N * n ^ (-he) := by
  let b := he - h / 100 - h / 16
  have hb : 0 < b := by dsimp only [b]; linarith
  filter_upwards [(tendsto_rpow_atTop hb).eventually_ge_atTop 3, eventually_ge_atTop (1 : ℝ)]
    with n hn hn₁ N u hN hu hu'
  have hn₀ := zero_lt_one.trans_le hn₁
  have h : N * n ^ (-he) ≤ u := calc
    _ ≤ (3 * n ^ (1 + h / 100)) * n ^ (-he) := by gcongr
    _ = 3 * n ^ (1 + h / 100 - he) := by rw [mul_assoc, ← Real.rpow_add hn₀, sub_eq_add_neg]
    _ ≤ n ^ b * n ^ (1 + h / 100 - he) := by gcongr
    _ = n ^ (1 - h / 16) := by
      rw [← Real.rpow_add hn₀, show b + (1 + h / 100 - he) = 1 - h / 16 by dsimp only [b]; ring]
    _ ≤ u := hu
  exact ⟨h, by linarith only [h, hu']⟩

/-- The initial height range lies inside one primed strip width. -/
theorem good_long_start_width {h c : ℝ} (hh : 0 < h) (hc : 0 < c) :
    ∀ᶠ n : ℝ in atTop, n ^ (h / 20000) ≤ c ^ 2 * n ^ (h / 100 / 5) := by
  let b : ℝ := h / 100 / 5 - h / 20000
  have hb : 0 < b := by dsimp only [b]; linarith
  filter_upwards [(tendsto_rpow_atTop hb).eventually_ge_atTop ((c ^ 2)⁻¹),
    eventually_ge_atTop (1 : ℝ)] with n hn hn₁
  have hn₀ := zero_lt_one.trans_le hn₁
  have hh' : 1 ≤ c ^ 2 * n ^ b := by
    have := mul_le_mul_of_nonneg_left hn (sq_nonneg c)
    rwa [mul_inv_cancel₀ (pow_ne_zero _ hc.ne')] at this
  calc
    _ ≤ (c ^ 2 * n ^ b) * n ^ (h / 20000) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hh' (Real.rpow_nonneg hn₀.le _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hn₀]; congr 2; dsimp only [b]; ring

/-- A primed width at the strip scale is controlled by its radius-`r` width comparison. -/
theorem good_long_modulus {h he c C : ℝ} (hh : 0 < h) (hhe : h < he / 2)
    (hh' : h < 1 / 10000) (hc : 0 < c) (_hC : 0 < C) (A : ℝ) :
    ∀ᶠ n : ℝ in atTop,
      n ^ (-he) * (C ^ 2 * n ^ (h / 100 + h / 4)) +
        (Real.log n ^ A + 1) * ((c ^ 2)⁻¹ * n ^ (-(1 / 20 - h / 4) / 5)) ≤ n ^ (-(h / 2)) := by
  let b := he - (h / 100 + h / 4) - h / 2
  let d := (1 / 20 - h / 4) / 5 - h / 2
  have hb : 0 < b := by dsimp only [b]; linarith
  have hd : 0 < d := by dsimp only [d]; linarith
  filter_upwards [(tendsto_rpow_atTop hb).eventually_ge_atTop (2 * C ^ 2),
    (tendsto_rpow_atTop hd).eventually_ge_atTop (4 / c ^ 2),
    repair_eventually_log_rpow_le A hd (show 0 < c ^ 2 / 4 by positivity),
    eventually_ge_atTop (1 : ℝ)] with n hn hb₁ hd₁ hn₁
  have hn₀ := zero_lt_one.trans_le hn₁
  have h₁ : n ^ (-he) * (C ^ 2 * n ^ (h / 100 + h / 4)) ≤ (1 / 2) * n ^ (-(h / 2)) := by
    calc
      _ = C ^ 2 * (n ^ (-b) * n ^ (-(h / 2))) := by
        rw [mul_left_comm, ← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
        congr 2
        dsimp only [b]
        ring
      _ ≤ _ := by
        rw [← mul_assoc, Real.rpow_neg hn₀.le, ← div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          ((div_le_iff₀ (Real.rpow_pos_of_pos hn₀ b)).mpr (by linarith only [hn]))
          (Real.rpow_nonneg hn₀.le _)
  have hd₂ : 1 ≤ c ^ 2 / 4 * n ^ d := by
    have hmul := mul_le_mul_of_nonneg_right hb₁ (sq_nonneg c)
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hc.ne')] at hmul
    rw [div_mul_eq_mul_div, mul_comm (c ^ 2)]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by simpa only [one_mul] using hmul)
  have h₂ : (Real.log n ^ A + 1) * ((c ^ 2)⁻¹ * n ^ (-(1 / 20 - h / 4) / 5)) ≤
      (1 / 2) * n ^ (-(h / 2)) := by
    calc
      _ ≤ (c ^ 2 / 4 * n ^ d + c ^ 2 / 4 * n ^ d) *
          ((c ^ 2)⁻¹ * n ^ (-(1 / 20 - h / 4) / 5)) := by gcongr
      _ = (c ^ 2 / 2 * n ^ d) * ((c ^ 2)⁻¹ * n ^ (-(1 / 20 - h / 4) / 5)) := by ring
      _ = _ := by
        rw [mul_mul_mul_comm, ← Real.rpow_add hn₀, show d + -(1 / 20 - h / 4) / 5 = -(h / 2) by
          dsimp only [d]; ring]
        congr 1
        field_simp
  linarith only [h₁, h₂]

private theorem good_scaleR_nonneg (μ : PtNorm 1) (s t : ℝ) : 0 ≤ scaleR μ s t := by
  unfold scaleR
  exact Real.sSup_nonneg fun _ h => h.1.le

/-- Width comparison obtained by squaring the corresponding fluctuation scale comparison. -/
theorem good_scaleW_le_of_scaleR_le (μ : PtNorm 1) {r s t tq C : ℝ}
    (h : scaleR μ r t ≤ C * scaleR μ s tq) :
    scaleW μ r t ≤ C ^ 2 * scaleW μ s tq := by
  unfold scaleW
  rw [← mul_pow]
  exact pow_le_pow_left₀ (good_scaleR_nonneg μ ..) h 2

/-- A lower comparison for fluctuation units gives the corresponding lower width comparison. -/
theorem good_scaleW_lower (μ : PtNorm 1) {r s t tq C : ℝ} (hC : 0 ≤ C)
    (h : C * scaleR μ r t ≤ scaleR μ s tq) :
    C ^ 2 * scaleW μ r t ≤ scaleW μ s tq := by
  unfold scaleW
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hC (good_scaleR_nonneg μ ..)) h 2

/-- With a positive fluctuation-scale growth lower bound, a layer width eventually exceeds two. -/
theorem good_large_layer_width (μ : PtNorm 1) {c : ℝ} (hc : 0 < c)
    (hg : ∀ t : ℝ, |t| ≤ 1 → ∀ L : ℝ, 1 ≤ L →
      c * L ^ (1 / 4 : ℝ) ≤ scaleR μ L t) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 1 → 2 ≤ scaleW μ ((k : ℝ) ^ 19) t := by
  obtain ⟨K, hK⟩ := repair_eventually_pow_nat (p := 19) (by decide)
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop (2 / c))
  refine ⟨max 1 K, fun k hk t ht => ?_⟩
  have hk₁ : 1 ≤ k := by omega
  have hL : 1 ≤ (k : ℝ) ^ 19 := one_le_pow₀ (by exact_mod_cast hk₁)
  have hcL : 2 ≤ c * ((k : ℝ) ^ 19) ^ (1 / 4 : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp (hK k (by omega))
  have hs := hcL.trans (hg t ht ((k : ℝ) ^ 19) hL)
  unfold scaleW
  nlinarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ scaleR μ ((k : ℝ) ^ 19) t by positivity),
    hs]

/-- At one site the deterministic layer bound is at most nine times the squared
lag polylogarithm once the layer width exceeds two. -/
theorem good_layer_mass_constant (μ : PtNorm 1) {k : ℕ} (t B : ℝ)
    (hB : 0 ≤ B) (hlog : 1 ≤ Real.log ((k : ℝ) ^ 20)) (hW : 2 ≤ scaleW μ ((k : ℝ) ^ 19) t) :
    1 + 4 * (lagWindow μ t B (k ^ 20) (k ^ 19)) ^ 2 / (respShift μ k t : ℝ) ≤
      9 * Real.log ((k : ℝ) ^ 20) ^ (2 * B) := by
  let ℓ := Real.log ((k : ℝ) ^ 20)
  let W := scaleW μ ((k : ℝ) ^ 19) t
  let d := respShift μ k t
  change 2 ≤ W at hW
  change 1 ≤ ℓ at hlog
  have hdpos : 0 < (d : ℝ) := by
    have h : 1 ≤ d := Nat.le_floor (by simp only [Nat.cast_one]; linarith only [hW])
    exact_mod_cast (show 0 < d by omega)
  have hWd : W ≤ 2 * d := by
    have h := Nat.lt_floor_add_one W
    change W < (d : ℝ) + 1 at h
    linarith only [hW, h]
  have hpow : 1 ≤ ℓ ^ (2 * B) := Real.one_le_rpow hlog (by positivity)
  have he : (lagWindow μ t B (k ^ 20) (k ^ 19)) ^ 2 = ℓ ^ (2 * B) * W := by
    simp only [lagWindow, Nat.cast_pow, mul_pow, W, scaleW]
    rw [mul_comm (2 : ℝ), Real.rpow_mul (by linarith only [hlog] : 0 ≤ ℓ), Real.rpow_ofNat]
  rw [he]
  have hdiv : 4 * (ℓ ^ (2 * B) * W) / d ≤ 8 * ℓ ^ (2 * B) := by
    apply (div_le_iff₀ hdpos).mpr
    have h := mul_le_mul_of_nonneg_left hWd (Real.rpow_nonneg (by linarith only [hlog]) (2 * B))
    linarith only [h]
  linarith only [hdiv, hpow]

end FPPCurvature
