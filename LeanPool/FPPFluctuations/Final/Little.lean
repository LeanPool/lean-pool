/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Shift.Defs
public import LeanPool.FPPFluctuations.Record.Defs
public import LeanPool.FPPFluctuations.Exp.Defs
public import LeanPool.FPPFluctuations.Flat.Defs
import LeanPool.FPPFluctuations.Flat.Basic
import LeanPool.FPPFluctuations.Final.Little.Restriction
import LeanPool.FPPFluctuations.Final.Little.Variance
import LeanPool.FPPFluctuations.Record.Basic
import LeanPool.FPPFluctuations.Shift.Basic
import LeanPool.FPPFluctuations.Strip.Metric
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Vanishing normalized variance of the flat strip cost along large records -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory ProbabilityTheory Filter Topology Set
open FPPFluctuations.Strip FPPFluctuations.Record FPPFluctuations.Shift
open FPPFluctuations.Exp FPPFluctuations.Flat
open scoped ENNReal

namespace FPPFluctuations.Final

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- All finite moments of the strip cost exist, by its deterministic linear bound at fixed width. -/
theorem memLp_flatRV_final (X : Setting.{u} 1) {m M : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {n : ℝ} (hn : 1 ≤ n) (a : ℝ) (p : ℝ≥0∞) :
    MemLp (flatRV X M n a) p X.P := by
  apply (memLp_top_of_bound (measurable_flatRV X hm hX n a hn).aestronglyMeasurable (M * n) ?_
    ).mono_exponent le_top
  filter_upwards with ω
  have hσ : DensityBounds m M (X.ρ ω) :=
    ⟨hm, X.measurable_ρ.comp (measurable_const.prodMk measurable_id),
      fun x => (hX ω x).1, fun x => (hX ω x).2⟩
  have hb := toTerminal_bounds hσ (pt_zero_mem_strip (zero_le_one.trans hn) a)
  change m * (n - 0) ≤ flatRV X M n a ω ∧ flatRV X M n a ω ≤ M * (n - 0) at hb
  rw [sub_zero] at hb
  rw [Real.norm_eq_abs, abs_of_nonneg ((mul_nonneg hm.le (zero_le_one.trans hn)).trans hb.1)]
  exact hb.2

private theorem flat_normalized_variance_le (X : Setting.{u} 1) {m M n Q W C A H p : ℝ}
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hn : 1 ≤ n) (hQ : 0 < Q) (hW : 0 ≤ W) (hH : 0 < H) (hHW : 2 < H * W) (hp : 0 ≤ p)
    (hinc : ∀ a b : ℝ, (∫ ω, (flatRV X M n a ω - flatRV X M n b ω) ^ 2 ∂X.P) ≤
      C * (1 + |a - b|))
    (hfour : (∫ ω, (flatRV X M n 0 ω - n) ^ 4 ∂X.P) ≤ (A * Q) ^ 4)
    (hescape : ∀ a : ℝ, X.P (flatEscape X M n a (H * W)) ≤ ENNReal.ofReal p) :
    (∫ ω, (flatRV X M n 0 ω - ∫ ξ, flatRV X M n 0 ξ ∂X.P) ^ 2 ∂X.P) / Q ^ 2 ≤
      14 * (2 * (A ^ 4 / H ^ 2) + 8 * H ^ 2 * p) +
        6 * (C * (1 + 4 * (H * W)) / Q ^ 2) := by
  let Z (a : ℝ) (ω : X.Ω) := (flatRV X M n a ω - n) / Q
  let normalize (x : ℝ) := (x - n) / Q
  let clip (x : ℝ) := flatClip H (normalize x)
  let a := 4 * (H * W)
  have hN : Measurable normalize := (measurable_id.sub_const _).div_const _
  have hn' := zero_lt_one.trans_le hn
  have hb : 0 ≤ H * W := mul_nonneg hH.le hW
  have hM : X.IsUpperBound M := fun ω x => (hX ω x).2
  obtain ⟨U, hU, hUae⟩ := exists_flatTubeCost_version X hM hn' hb (a := 0)
  obtain ⟨V, hV, hVae⟩ := exists_flatTubeCost_version X hM hn' hb (a := a)
  have hInd := (indepFun_flatTube_versions X hHW hU hV).comp
    ((measurable_flatClip H).comp hN) ((measurable_flatClip H).comp hN)
  have hZ (y : ℝ) (r : ℝ≥0∞) : MemLp (Z y) r X.P := by
    simpa only [Z, div_eq_mul_inv, Pi.sub_apply] using
      ((memLp_flatRV_final X hm hX hn y r).sub (memLp_const n)).mul_const Q⁻¹
  have hZ₄ (y : ℝ) : Integrable (fun ω => Z y ω ^ 4) X.P := by
    simpa only [Real.norm_eq_abs, (show Even (4 : ℕ) by decide).pow_abs] using (hZ y
      4).integrable_norm_pow'
  have hfour₀ : (∫ ω, Z 0 ω ^ 4 ∂X.P) ≤ A ^ 4 := by
    simp only [Z, div_pow]
    rw [integral_div]
    exact (div_le_iff₀ (pow_pos hQ _)).mpr (by simpa only [mul_pow] using hfour)
  have hfour' (y : ℝ) : (∫ ω, Z y ω ^ 4 ∂X.P) ≤ A ^ 4 := by
    have h := ((identDistrib_flatRV X hm hX n y hn).comp (hN.pow_const 4)).integral_eq
    change (∫ ω, Z y ω ^ 4 ∂X.P) = ∫ ω, Z 0 ω ^ 4 ∂X.P at h
    exact h.le.trans hfour₀
  have hclipLp {G : X.Ω → ℝ} (hG : Measurable G) : MemLp (clip ∘ G) 2 X.P :=
    (memLp_top_of_bound (((measurable_flatClip H).comp hN).comp hG).aestronglyMeasurable H
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        exact flatClip_abs_le hH.le _)).mono_exponent le_top
  have herr {y : ℝ} {G : X.Ω → ℝ} (hG : Measurable G)
      (hGae : ∀ᵐ ω ∂X.P, ω ∉ flatEscape X M n y (H * W) → G ω = flatRV X M n y ω) :
      (∫ ω, (Z y ω - clip (G ω)) ^ 2 ∂X.P) ≤ 2 * (A ^ 4 / H ^ 2) + 8 * H ^ 2 * p := by
    have heq : ∀ᵐ ω ∂X.P, ω ∉ flatEscape X M n y (H * W) → normalize (G ω) = Z y ω :=
      hGae.mono fun ω hω hgood => congrArg normalize (hω hgood)
    have h := integral_sq_sub_flatClip_le hH hp (hN.comp hG).aemeasurable
      (hZ y 2) (hZ₄ y) heq (hescape y)
    have hbnd := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hfour' y) (sq_nonneg H)) (show (0 : ℝ) ≤ 2 by norm_num)
    exact h.trans (add_le_add_left hbnd (8 * H ^ 2 * p))
  have hUm := hU.mono (X.info_le _) le_rfl
  have hVm := hV.mono (X.info_le _) le_rfl
  have hvar := variance_le_of_indepFun_approx (hZ 0 2) (hZ a 2) (hclipLp hUm) (hclipLp hVm) hInd
  have hdiff : (∫ ω, (Z 0 ω - Z a ω) ^ 2 ∂X.P) ≤ C * (1 + 4 * (H * W)) / Q ^ 2 := by
    have heq (ω : X.Ω) : (Z 0 ω - Z a ω) ^ 2 =
        (flatRV X M n 0 ω - flatRV X M n a ω) ^ 2 / Q ^ 2 := by
      rw [← div_pow]
      congr 1
      dsimp [Z]
      rw [← sub_div]
      ring_nf
    simp_rw [heq]
    rw [integral_div]
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hi := div_le_div_of_nonneg_right (hinc 0 a) (sq_nonneg Q)
    simpa only [zero_sub, abs_neg, abs_of_nonneg ha] using hi
  have hnormVar : variance (Z 0) X.P =
      (∫ ω, (flatRV X M n 0 ω - ∫ ξ, flatRV X M n 0 ξ ∂X.P) ^ 2 ∂X.P) / Q ^ 2 := by
    simp only [Z, div_eq_mul_inv, variance_mul_const]
    rw [variance_sub_const (measurable_flatRV X hm hX n 0 hn).aestronglyMeasurable,
      variance_eq_integral (measurable_flatRV X hm hX n 0 hn), inv_pow]
  rw [← hnormVar]
  simp only [Function.comp_apply] at hvar
  linarith only [hvar, herr hUm hUae, herr hVm hVae, hdiff]

private theorem flat_scale_ratio_eq {n Q : ℝ} (hn : 0 < n) (hQ : 0 < Q) :
    Real.sqrt (n * Q) / Q ^ 2 = Real.sqrt ((Q / n ^ ((1 : ℝ) / 3)) ^ 3)⁻¹ := by
  have hn3 : (n ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = n := by
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
  apply (pow_left_inj₀ (div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
    (Real.sqrt_nonneg _) two_ne_zero).1
  rw [div_pow, Real.sq_sqrt (mul_nonneg hn.le hQ.le),
    Real.sq_sqrt (inv_nonneg.mpr (pow_nonneg
      (div_nonneg hQ.le (Real.rpow_nonneg hn.le _)) _)), div_pow, hn3, inv_div]
  field_simp

/-- **(little)** (l.797–805), conditional on (flatinc) and the two FLAT-1 estimates. -/
theorem tendsto_variance_flatRV_div_of_flatinc_of_flat (m M : ℝ) (X : Setting.{u} 1)
    (_hnorm : X.IsNormalized) (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hinc : ∃ C : ℝ, ∀ n : ℝ, 1 ≤ n → ∀ a b : ℝ,
      ∫ ω, (flatRV X M n a ω - flatRV X M n b ω) ^ 2 ∂X.P ≤ C * (1 + |a - b|))
    (hfour : ∃ C n₀ : ℝ, ∀ n : ℝ, n₀ ≤ n → IsRecord X n →
      ∫ ω, (flatRV X M n 0 ω - n) ^ 4 ∂X.P ≤ (C * envelope X n) ^ 4)
    (hescape : ∃ C c₀ H₀ : ℝ, 0 < c₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℝ,
      ∀ n : ℝ, n₀ ≤ n → IsRecord X n → ∀ a : ℝ,
        X.P (flatEscape X M n a (H * wScale X n)) ≤
          ENNReal.ofReal (C * Real.exp (-(c₀ * H ^ 2)) + ε))
    (n : ℕ → ℝ) (hn : Tendsto n atTop atTop) (hrec : ∀ k, IsRecord X (n k))
    (hbig : Tendsto (fun k => qScale X (n k) / n k ^ ((1 : ℝ) / 3)) atTop atTop) :
    Tendsto (fun k => (∫ ω, (flatRV X M (n k) 0 ω - ∫ ω', flatRV X M (n k) 0 ω' ∂X.P) ^ 2 ∂X.P) /
      envelope X (n k) ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hinc
  obtain ⟨A, n₄, h₄⟩ := hfour
  obtain ⟨B, c, H₀, hc, hesc⟩ := hescape
  let Q : ℕ → ℝ := fun k => envelope X (n k)
  let W : ℕ → ℝ := fun k => wScale X (n k)
  have hQ (k : ℕ) : 1 ≤ Q k :=
    (Real.one_le_rpow (hrec k).1 (by norm_num [rhoExp])).trans (trialScale_envelope X (hrec
      k).1).2.1
  have hQtop : Tendsto Q atTop atTop := by
    refine tendsto_atTop_mono ?_ hbig
    intro k
    rw [(hrec k).2]
    exact div_le_self (zero_le_one.trans (hQ k))
      (Real.one_le_rpow (hrec k).1 (by norm_num))
  have hWtop : Tendsto W atTop atTop := by
    apply Real.tendsto_sqrt_atTop.comp
    exact tendsto_atTop_mono (fun k => le_mul_of_one_le_right
      (zero_le_one.trans (hrec k).1) (hQ k)) hn
  have hsmall : Tendsto (fun k => W k / Q k ^ 2) atTop (𝓝 0) := by
    have h₃ := (tendsto_pow_atTop (α := ℝ) (n := 3) (by decide)).comp hbig
    have hs := h₃.inv_tendsto_atTop.sqrt
    rw [Real.sqrt_zero] at hs
    refine hs.congr fun k => ?_
    rw [show W k = Real.sqrt (n k * Q k) from rfl, flat_scale_ratio_eq
      (zero_lt_one.trans_le (hrec k).1) (zero_lt_one.trans_le (hQ k))]
    simp only [Pi.inv_apply, Function.comp_apply, (hrec k).2, Q]
  have hInv : Tendsto (fun k => (Q k ^ 2)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).comp hQtop).inv_tendsto_atTop
  have htail : Tendsto (fun H : ℝ => 14 * (2 * (A ^ 4 / H ^ 2) +
      8 * H ^ 2 * (|B| * Real.exp (-(c * H ^ 2))))) atTop (𝓝 0) := by
    have h₁ := tendsto_const_nhds (x := A ^ 4) |>.mul
      ((tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).inv_tendsto_atTop)
    have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) c hc).comp
      (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide))
    have he' : Tendsto (fun H : ℝ => H ^ 2 * Real.exp (-(c * H ^ 2))) atTop (𝓝 0) := by
      refine he.congr fun x => ?_
      simp only [Function.comp_apply, Real.rpow_one, neg_mul]
    have he'' := tendsto_const_nhds (x := 8 * |B|) |>.mul he'
    have h := tendsto_const_nhds (x := (14 : ℝ)) |>.mul
      ((tendsto_const_nhds (x := (2 : ℝ)) |>.mul h₁).add he'')
    rw [show (14 : ℝ) * (2 * (A ^ 4 * 0) + (8 * |B|) * 0) = 0 by ring] at h
    refine h.congr fun H => ?_
    dsimp
    rw [div_eq_mul_inv]
    ring
  refine tendsto_order.2 ⟨fun z hz => Eventually.of_forall fun k => hz.trans_le ?_, ?_⟩
  · exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  · intro z hz
    obtain ⟨H, ht⟩ := eventually_atTop.1
      (htail.eventually (gt_mem_nhds (show 0 < z / 3 by positivity)))
    let h := max (max H H₀) 1
    have hh : 0 < h := zero_lt_one.trans_le (le_max_right _ _)
    have hHh : H ≤ h := (le_max_left _ _).trans (le_max_left _ _)
    have hH₀h : H₀ ≤ h := (le_max_right _ _).trans (le_max_left _ _)
    let ε := z / (336 * h ^ 2)
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hεeq : 14 * (8 * h ^ 2 * ε) = z / 3 := by
      dsimp [ε]
      field_simp
      ring
    obtain ⟨n₀, h₀⟩ := hesc h hH₀h ε hε
    have hincr : Tendsto (fun k => 6 * (C * (1 + 4 * (h * W k)) / Q k ^ 2)) atTop (𝓝 0) := by
      have hlim := tendsto_const_nhds (x := 6 * C) |>.mul
        (hInv.add (tendsto_const_nhds (x := 4 * h) |>.mul hsmall))
      rw [show 6 * C * (0 + (4 * h) * 0) = 0 by ring] at hlim
      refine hlim.congr fun k => ?_
      simp only [div_eq_mul_inv]
      ring
    filter_upwards [hn.eventually_ge_atTop n₄, hn.eventually_ge_atTop n₀,
      hWtop.eventually_gt_atTop (2 / h),
      hincr.eventually (gt_mem_nhds (show 0 < z / 3 by positivity))] with k hk₄ hk₀ hkW hkinc
    have hHW : 2 < h * W k := by
      rw [mul_comm]
      exact (div_lt_iff₀ hh).mp hkW
    have hp : 0 ≤ |B| * Real.exp (-(c * h ^ 2)) + ε := by positivity
    have he (a : ℝ) :
        X.P (flatEscape X M (n k) a (h * W k)) ≤ ENNReal.ofReal (|B| * Real.exp (-(c * h ^ 2)) + ε)
          :=
      (h₀ (n k) hk₀ (hrec k) a).trans (ENNReal.ofReal_le_ofReal (add_le_add_left
        (mul_le_mul_of_nonneg_right (le_abs_self B) (Real.exp_pos _).le) ε))
    have hbnd := flat_normalized_variance_le X (W := W k) hm hX (hrec k).1 (zero_lt_one.trans_le
      (hQ k))
      (Real.sqrt_nonneg _) hh hHW hp (hC (n k) (hrec k).1) (h₄ (n k) hk₄ (hrec k)) he
    exact hbnd.trans_lt (by linarith only [ht h hHh, hεeq, hkinc])

end FPPFluctuations.Final
