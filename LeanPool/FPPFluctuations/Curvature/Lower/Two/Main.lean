/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Lattice.PowTree.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Curvature.Lower.Two.Chords
import LeanPool.FPPFluctuations.Curvature.Lower.Two.StripMoments
import LeanPool.FPPFluctuations.Curvature.Upper.Scales.Bounds
import LeanPool.FPPFluctuations.Curvature.Upper.Smooth.Useful
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPFluctuations.Lattice.PowWidth.Regularity
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The two extreme slopes control the expected absolute strip error, as in
`f:two` (pl:1671–1675). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

private theorem two_eventually_log_le_rpow (S : ℝ) :
    ∀ᶠ m : ℕ in atTop, Real.log m ^ S ≤ (m : ℝ) ^ (1 / 10 : ℝ) := by
  have h := ((isLittleO_log_rpow_rpow_atTop S (by norm_num : (0 : ℝ) < 1 / 10)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound zero_lt_one
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with m hm hm₁
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm₁
  simpa only [Function.comp_apply, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hmR) S),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) (1 / 10 : ℝ))] using hm

private theorem two_envelope_le (μ : PtNorm 1) (J : ℝ) (hJ : 0 < J)
    (hshift : ∀ t t' A s : ℝ, 0 < A → 1 ≤ s →
      envelopeB μ (1 / 10) A s t' ≤
        J * (envelopeB μ (1 / 10) A s t + A * Real.sqrt (s * |t' - t|)))
    {m n s v R : ℝ} (hm : 1 ≤ m) (hmn : m ≤ n) (hv : m * |v - s| ≤ R) :
    envelopeB μ (1 / 10) 1 m v ≤ J * (envelopeB μ (1 / 10) 1 n s + Real.sqrt R) := by
  have hmpos := zero_lt_one.trans_le hm
  have hratio : 1 ≤ n / m := (le_div_iff₀ hmpos).mpr (by simpa only [one_mul] using hmn)
  have ht := (envelopeB_time μ (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num) (by norm_num : (0 : ℝ) < 1) hm hratio s).1
  rw [div_mul_cancel₀ _ hmpos.ne'] at ht
  have hB := (scaleRA_spec μ zero_lt_one hmpos s).1.trans_le
    (scaleRA_le_envelopeB μ (by norm_num : (0 : ℝ) < 1 / 10) zero_lt_one hm s)
  have hmono : envelopeB μ (1 / 10) 1 m s ≤ envelopeB μ (1 / 10) 1 n s :=
    (le_mul_of_one_le_left hB.le (Real.one_le_rpow hratio (by norm_num))).trans ht
  exact (by simpa only [one_mul] using hshift s v 1 m zero_lt_one hm :
    envelopeB μ (1 / 10) 1 m v ≤ J * (envelopeB μ (1 / 10) 1 m s + Real.sqrt (m * |v - s|))).trans
      (mul_le_mul_of_nonneg_left (add_le_add hmono (Real.sqrt_le_sqrt hv)) hJ.le)

/-- `f:two` (pl:1671–1675): joining two chords of slopes `t±`.
`ℓ_t(z_a − s_i) = n g(t) + p (a − i − n t)`. -/
theorem integral_abs_stripTime_sub_tangent_le_of_inputs
    (h_passageTime_moments_le_envelopeB :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hF : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
        (_hρ' : ρ < 1 / 2) (K : ℝ),
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ K * n →
        MemLp (fun ω => (passageTime ω 0 (vtx n y) : ℝ)) 2 P ∧
        (∫ ω, |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)| ∂P) ≤
          C * envelopeB μ ρ 1 n ((y : ℝ) / n) ∧
        evariance (fun ω => (passageTime ω 0 (vtx n y) : ℝ)) P ≤
          ENNReal.ofReal ((C * envelopeB μ ρ 1 n ((y : ℝ) / n)) ^ 2))
    (h_measure_stripTime_gt_passageTime_add_le_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (κ : ℝ) (_hκ : 0 < κ),
      ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, ∃ Cq : ℝ, 0 < Cq ∧ ∀ n : ℕ, 2 ≤ n → ∀ a i z : ℤ,
        |deriv (slopeCost μ) (((z : ℝ) - i) / n)| ≤ μ.1 (pt2 0 1) - κ →
          P {ω | (passageTime ω (vtx a i) (vtx (a + n) z) : ℝ≥0∞) +
                ENNReal.ofReal (C * Real.log n ^ C) <
              stripTime a (a + n) ω (vtx a i) (vtx (a + n) z)} ≤
            ENNReal.ofReal (Cq * (n : ℝ) ^ (-q)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (c₀ C₀ κ T : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hκ : 0 < κ) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ t w : ℝ,
      |t| ≤ T → (n : ℝ) ^ c₀ ≤ w → w ≤ C₀ * n →
      |deriv (slopeCost μ) t| ≤ μ.1 (pt2 0 1) - 2 * κ →
      |deriv (slopeCost μ) (t - w / (2 * n)) - deriv (slopeCost μ) t| ≤ (Real.log n ^ 40)⁻¹ →
      |deriv (slopeCost μ) (t + w / (2 * n)) - deriv (slopeCost μ) t| ≤ (Real.log n ^ 40)⁻¹ →
      ∀ i a : ℤ, |(i : ℝ)| ≤ w / 8 → |(a : ℝ) - n * t| ≤ w / 8 →
        let X := fun ω : Config 1 => (stripTime 0 n ω (vtx 0 i) (vtx n a)).toReal -
          (n * slopeCost μ t + deriv (slopeCost μ) t * ((a : ℝ) - i - n * t))
        Integrable X P ∧ (∫ ω, |X ω| ∂P) ≤ C * powErrorScale μ n t w := by
  let M := μ.1 (pt2 0 1)
  have hM : 0 ≤ M := apply_nonneg _ _
  let R := (1 + C₀) / 2
  have hR : 0 < R := by dsimp [R]; positivity
  let K₀ := T + C₀ / 2
  let K := K₀ + R
  have hK : 0 ≤ K := by dsimp [K, K₀]; positivity
  have hρ : (0 : ℝ) < 1 / 10 := by norm_num
  have hρ' : (1 / 10 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨A, hA, hfree⟩ :=
    h_passageTime_moments_le_envelopeB F hU P hP μ hμ _ hρ hρ' K
  obtain ⟨S, hS, hstrip⟩ :=
    h_measure_stripTime_gt_passageTime_add_le_of_useful F hU P hP μ hμ κ hκ
  obtain ⟨Q, hQ, htail⟩ := hstrip 2
  obtain ⟨B, hB, hpositive⟩ := two_strip_positive_error_le F hU P hP K Q hK hQ.le
  obtain ⟨J, hJ, hshift⟩ := envelopeB_shift μ hρ hρ'.le
  obtain ⟨c, _, hc, _, hlower⟩ := envelopeB_bounds_of_abs_le μ hρ hρ' K₀
  have hregular := (secondDiff_le_rpow_and_isC1HolderOnCircle F hU P hP μ hμ
    (1 / 4) (by norm_num) (by norm_num)).2.1
  norm_num at hregular
  obtain ⟨hd, D, hD, hholder⟩ := pow_slopeCost_deriv_holder μ hregular
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨Nlog, hNlog⟩ := eventually_atTop.mp (two_eventually_log_le_rpow S)
  have hcloseEventually : ∀ᶠ m : ℕ in atTop, D * (R / m) ^ (1 / 4 : ℝ) ≤ κ / 2 := by
    have hh : Tendsto (fun m : ℕ => (D * R ^ (1 / 4 : ℝ)) * (m : ℝ) ^ (- (1 / 4) : ℝ)) atTop (𝓝 0)
    := by
      simpa only [mul_zero, Function.comp_apply] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
          hcast).const_mul (D * R ^ (1 / 4 : ℝ))
    have hh' := hh.eventually (eventually_le_nhds (show 0 < κ / 2 by positivity))
    filter_upwards [hh'] with m hm
    rw [Real.div_rpow hR.le (Nat.cast_nonneg m), div_eq_mul_inv, ← mul_assoc]
    simpa only [Real.rpow_neg (Nat.cast_nonneg m)] using hm
  obtain ⟨Nclose, hNclose⟩ := eventually_atTop.mp hcloseEventually
  have hflatEventually : ∀ᶠ n : ℕ in atTop, (Real.log n ^ 40)⁻¹ ≤ κ / 2 := by
    have hh := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 40)).comp
      (Real.tendsto_log_atTop.comp hcast)
    filter_upwards [hh.eventually (eventually_le_nhds (show 0 < κ / 2 by positivity)),
        eventually_ge_atTop (1 : ℕ)] with n hn hn₁
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
    simpa only [Function.comp_apply, Real.rpow_neg (Real.log_nonneg hnR), Real.rpow_ofNat] using hn
  obtain ⟨Nflat, hNflat⟩ := eventually_atTop.mp hflatEventually
  let L := A * J * Real.sqrt R + S + B
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let C := 2 * (2 * A * J + 1 + (2 * L + 4 * M * R) / c)
  have hC : 0 < C := by dsimp [C]; positivity
  let N := max 12 (max Nflat (8 * max Nlog Nclose))
  refine ⟨C, hC, N, (by decide : 2 ≤ 12).trans (le_max_left ..), ?_⟩
  intro n hn t w ht hw hwn hp hf₁ hf₂ i a hi ha
  have hn₁₂ : 12 ≤ n := (le_max_left ..).trans hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hw₀ : 0 < w := zero_lt_one.trans_le ((Real.one_le_rpow hn₁ hc₀.le).trans hw)
  obtain ⟨m, l, j, hml, hmratio, hlratio, hm, hl, he₁, he₂⟩ :=
    two_exists_rounded_chords n hn₁₂ t w C₀ hw₀ hwn i a hi ha
  let t₁ := t - w / (2 * n)
  let t₂ := t + w / (2 * n)
  have hwidth : |w / (2 * n)| ≤ C₀ / 2 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity : 0 < 2 * (n : ℝ))]
    linarith only [hwn]
  have ht₁ : |t₁| ≤ K₀ := (abs_sub _ _).trans (add_le_add ht hwidth)
  have ht₂ : |t₂| ≤ K₀ := (abs_add_le ..).trans (add_le_add ht hwidth)
  have hflat : (Real.log n ^ 40)⁻¹ ≤ κ / 2 := hNflat n
    ((le_max_left _ _).trans ((le_max_right 12 _).trans hn))
  have hs₁ : |deriv (slopeCost μ) t₁| ≤ M - 3 * κ / 2 := by
    have hh := abs_sub_le (deriv (slopeCost μ) t₁) (deriv (slopeCost μ) t) 0
    rw [sub_zero, sub_zero] at hh
    linarith only [hh, hp, hf₁, hflat]
  have hs₂ : |deriv (slopeCost μ) t₂| ≤ M - 3 * κ / 2 := by
    have hh := abs_sub_le (deriv (slopeCost μ) t₂) (deriv (slopeCost μ) t) 0
    rw [sub_zero, sub_zero] at hh
    linarith only [hh, hp, hf₂, hflat]
  have hsmall {r : ℕ} (hr : (n : ℝ) / 8 ≤ r) : max Nlog Nclose ≤ r := by
    have hh : 8 * max Nlog Nclose ≤ n :=
      (le_max_right Nflat _).trans ((le_max_right 12 _).trans hn)
    have hhR : (8 : ℝ) * (max Nlog Nclose : ℕ) ≤ n := by exact_mod_cast hh
    exact_mod_cast (show ((max Nlog Nclose : ℕ) : ℝ) ≤ r by linarith only [hr, hhR])
  let E := n * max (slopeCost μ t₁ - slopeCost μ t - deriv (slopeCost μ) t * (t₁ - t))
    (slopeCost μ t₂ - slopeCost μ t - deriv (slopeCost μ) t * (t₂ - t))
  have hE : 0 ≤ E := by
    have h := sub_nonneg.mpr (powTree_slope_support μ (hd t) t₁)
    exact mul_nonneg hn₀.le (le_trans (by linarith only [h]) (le_max_left _ _))
  let H := powErrorScale μ n t w
  have hH : H = E + envelopeB μ (1 / 10) 1 n t₁ + envelopeB μ (1 / 10) 1 n t₂ := by
    dsimp only [H, powErrorScale, E]
    rw [show t₁ - t = -(w / (2 * n)) by dsimp [t₁]; ring,
      show t₂ - t = w / (2 * n) by dsimp [t₂]; ring, mul_neg, sub_neg_eq_add]
  have hb₁ := (hlower t₁ ht₁ 1 n le_rfl hn₁).1
  have hb₂ := (hlower t₂ ht₂ 1 n le_rfl hn₁).1
  simp only [one_pow, mul_one] at hb₁ hb₂
  have hnr : 1 ≤ (n : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow hn₁ hρ.le
  have hB₁ : 0 ≤ envelopeB μ (1 / 10) 1 n t₁ := (by positivity : 0 ≤ c * (n : ℝ) ^ (1 / 10 :
  ℝ)).trans hb₁
  have hB₂ : 0 ≤ envelopeB μ (1 / 10) 1 n t₂ := (by positivity : 0 ≤ c * (n : ℝ) ^ (1 / 10 :
  ℝ)).trans hb₂
  have hHscale : (n : ℝ) ^ (1 / 10 : ℝ) ≤ H / c := by
    apply (le_div_iff₀ hc).mpr
    linarith only [hH, hE, hB₂, hb₁]
  have hone : 1 ≤ H / c := hnr.trans hHscale
  have hEupper : E ≤ H := by linarith only [hH, hB₁, hB₂]
  have hchord (r : ℕ) (hr : 2 ≤ r) (hrn : r ≤ n) (hratio : (n : ℝ) / 8 ≤ r)
      (b k y : ℤ) (s : ℝ) (hs : |s| ≤ K₀)
      (hd' : |deriv (slopeCost μ) s| ≤ M - 3 * κ / 2)
      (he : |(y : ℝ) - k - r * s| ≤ R) :
      (∫ ω, max ((stripTime b (b + r) ω (vtx b k) (vtx (b + r) y)).toReal -
          r * slopeCost μ (((y : ℝ) - k) / r)) 0 ∂P) ≤
        A * J * envelopeB μ (1 / 10) 1 n s + L * (H / c) := by
    let v := ((y : ℝ) - k) / r
    have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    have hr₀ := zero_lt_one.trans_le hr₁
    have hid : (r : ℝ) * |v - s| = |(y : ℝ) - k - r * s| := by
      have hh : (r : ℝ) * (v - s) = (y : ℝ) - k - r * s := by dsimp [v]; field_simp
      rw [← hh, abs_mul, abs_of_pos hr₀]
    have hdist : |v - s| ≤ R / r := (le_div_iff₀ hr₀).mpr (by simpa only [mul_comm _ (r : ℝ), hid]
    using he)
    have hclose := (hholder v s).trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdist (by norm_num))
      hD.le).trans
        (hNclose r ((le_max_right _ _).trans (hsmall hratio))))
    have hvder : |deriv (slopeCost μ) v| ≤ M - κ := by
      have hh := abs_sub_le (deriv (slopeCost μ) v) (deriv (slopeCost μ) s) 0
      rw [sub_zero, sub_zero] at hh
      linarith only [hh, hd', hclose]
    have hv : |(y : ℝ) - k| ≤ K * r := by
      have hh := abs_sub_le ((y : ℝ) - k) ((r : ℝ) * s) 0
      rw [sub_zero, sub_zero, abs_mul, abs_of_pos hr₀] at hh
      have hs' := mul_le_mul_of_nonneg_left hs hr₀.le
      have hR' := le_mul_of_one_le_right hR.le hr₁
      dsimp only [K]
      linarith only [hh, he, hs', hR']
    have hv' : |((y - k : ℤ) : ℝ)| ≤ K * r := by simpa only [Int.cast_sub] using hv
    have hl := hpositive r hr b k y hv (S * Real.log r ^ S) (r * slopeCost μ v)
      (by positivity) (htail r hr b k y hvder)
    rw [two_integral_abs_free_translate F P hP] at hl
    have hf := (hfree r (by omega) (y - k) hv').2.1
    rw [Int.cast_sub] at hf
    have hrnR : (r : ℝ) ≤ n := by exact_mod_cast hrn
    have heB := two_envelope_le μ J hJ hshift hr₁ hrnR (hid.le.trans he)
    have hfr := hf.trans (mul_le_mul_of_nonneg_left heB hA.le)
    have hlog := (hNlog r ((le_max_left _ _).trans (hsmall hratio))).trans
      (Real.rpow_le_rpow (Nat.cast_nonneg r) hrnR hρ.le)
    have hterm₁ := mul_le_mul_of_nonneg_left (hone : 1 ≤ H / c)
      (show 0 ≤ A * J * Real.sqrt R by positivity)
    have hterm₂ := mul_le_mul_of_nonneg_left (hlog.trans hHscale) hS.le
    have hterm₃ := mul_le_mul_of_nonneg_left hone hB
    change (∫ ω, max ((stripTime b (b + r) ω (vtx b k) (vtx (b + r) y)).toReal -
      r * slopeCost μ v) 0 ∂P) ≤ _
    dsimp only [L]
    linarith only [hl, hfr, hterm₁, hterm₂, hterm₃]
  have hadd : (m : ℤ) + (l : ℤ) = n := by exact_mod_cast hml
  have haddR : (m : ℝ) + (l : ℝ) = n := by exact_mod_cast hml
  have he₁' : |(j : ℝ) - i - m * t₁| ≤ R := he₁.trans (by dsimp [R]; linarith only [hC₀])
  have he₂' : |(a : ℝ) - j - l * t₂| ≤ R := he₂
  have hb₁' := hchord m hm (by omega) hmratio 0 i j t₁ ht₁ hs₁ he₁'
  have hb₂' := hchord l hl (by omega) hlratio (m : ℤ) j a t₂ ht₂ hs₂ he₂'
  rw [zero_add] at hb₁'
  rw [hadd] at hb₂'
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlpos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hg := two_rounded_norms_sub_tangent_le μ (t := t) hmpos hlpos he₁' he₂'
  rw [haddR, show (j : ℝ) - i + ((a : ℝ) - j) = a - i by ring] at hg
  have hcomb := two_integral_abs_of_chords F hU P hP μ hμ m l n hm hl hml i j a t
    (m * slopeCost μ (((j : ℝ) - i) / m)) (l * slopeCost μ (((a : ℝ) - j) / l))
    (E + 4 * M * R) (hd t) (add_nonneg hE (by positivity)) hg
  refine ⟨hcomb.1, hcomb.2.trans ?_⟩
  have hu₁ := mul_le_mul_of_nonneg_left
    (show envelopeB μ (1 / 10) 1 n t₁ ≤ H by linarith only [hH, hE, hB₂])
    (mul_nonneg hA.le hJ.le)
  have hu₂ := mul_le_mul_of_nonneg_left
    (show envelopeB μ (1 / 10) 1 n t₂ ≤ H by linarith only [hH, hE, hB₁])
    (mul_nonneg hA.le hJ.le)
  have hu₃ := mul_le_mul_of_nonneg_left hone (show 0 ≤ 4 * M * R by positivity)
  change _ ≤ C * H
  calc
    _ ≤ 2 * (2 * (A * J * H + L * (H / c)) + H + 4 * M * R * (H / c)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      linarith only [hb₁', hb₂', hu₁, hu₂, hu₃, hEupper]
    _ = _ := by dsimp only [C]; ring

end FPPCurvature
