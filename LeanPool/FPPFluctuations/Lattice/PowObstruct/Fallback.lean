/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.PowDirect
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Free
import LeanPool.FPPFluctuations.Lattice.PowObstruct.Costs
import LeanPool.FPPFluctuations.Lattice.PowObstruct.Windows
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.PowTree.FarTail
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPFluctuations.Lattice.PowWidth.Regularity
import LeanPool.FPPFluctuations.Lattice.RegDouble.Chart
import LeanPool.FPPFluctuations.Lattice.Symm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Measure.Real
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges

/-!
Admissible parameters at lengths outside the small-error case. The gain theorem is
quantified over sequences, so it needs lag mass even at lengths that the obstruction
already handles by the large-error inequality.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

open CurvatureVariance

private theorem pow_obstruct_inv_sq_mul (x : ℝ) (hx : 0 < x) :
    x * x⁻¹ ^ 2 = x⁻¹ := by
  rw [pow_two, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]

private theorem pow_obstruct_fallback_pins
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    (hder : deriv (slopeCost μ) 0 = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧
      ∀ k : ℤ, ∃ E : Set (Config 1), P E ≤ 1 / 8 ∧
        ∀ {lam : ℝ}, 0 ≤ lam →
          ∀ ω ∉ E, ∀ z : ℝ, powPinCost μ n 0 0 lam k 0 ω = z →
            |z| ≤ B * (n : ℝ) ^ (4 / 5 : ℝ) + lam * |(k : ℝ)| := by
  classical
  obtain ⟨L, hL, hlower⟩ := pow_endpoint_uniform_lower F hexp
    (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ hμ
  obtain ⟨U, hU, hupper⟩ := pow_endpoint_strip_upper F hexp hatom P hP μ hμ hC1
  obtain ⟨N, _, hfar⟩ := powTree_exists_far_bad_event F hexp hatom P hP μ hμ
  have hd := (pow_slopeCost_deriv_holder μ hC1).1 0
  let K := max L U
  have hK : 0 < K := hU.trans_le (le_max_right ..)
  refine ⟨max 2 U, by positivity, ?_⟩
  have hpow := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hlower, hupper, eventually_ge_atTop N, hnat.eventually_ge_atTop (64 * K),
    hpow.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 16))]
    with n ⟨hn, hl⟩ ⟨_, hu⟩ hnN hKn hsmall
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith only [hn₂]
  refine ⟨hn, fun k => ?_⟩
  obtain ⟨B, _, hB, hfar'⟩ := hfar n hnN 0 (by norm_num) hd k
  let I := Finset.Icc (k - (n : ℤ)) (k + (n : ℤ))
  let D (y : ℤ) := {ω : Config 1 | ∃ s : ℤ, powEndpointTime n ω s y <
      n * slopeCost μ (((y : ℝ) - s) / n) - (n + |(y : ℝ) - s|) ^ (4 / 5 : ℝ)}
  let A := {ω : Config 1 |
    (n : ℝ) * slopeCost μ 0 + U * (n : ℝ) ^ (4 / 5 : ℝ) < powEndpointTime n ω k k}
  let E := (A ∪ ⋃ y ∈ I, D y) ∪ B
  have hA : P A ≤ ENNReal.ofReal (K * (n : ℝ)⁻¹ ^ 2) := by
    have h := hu k k (by rw [sub_self, abs_zero]; positivity)
    rw [sub_self, zero_div] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right ..) (by
      positivity)))
  have hD (y : ℤ) : P (D y) ≤ ENNReal.ofReal (K * (n : ℝ)⁻¹ ^ 2) :=
    (hl y).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left ..) (by
      positivity)))
  have hCard : I.card = 2 * n + 1 := by
    rw [Int.card_Icc]
    omega
  have hBD : P B ≤ ENNReal.ofReal ((n : ℝ) ^ (-5 : ℝ)) := by
    have h := ENNReal.ofReal_le_ofReal hB
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P B)] at h
  have hE : P E ≤ 1 / 8 := by
    have hsum : (∑ y ∈ I, P (D y)) ≤
        (I.card : ℝ≥0∞) * ENNReal.ofReal (K * (n : ℝ)⁻¹ ^ 2) := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := I) (fun y _ => hD y))
    refine (measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add hA ((measure_biUnion_finset_le I D).trans hsum)))
        hBD)
      |>.trans ?_
    have hI : (I.card : ℝ) + 1 ≤ 4 * (n : ℝ) := by
      rw [hCard]
      push_cast
      linarith only [hn₂]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg I.card),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (ENNReal.ofReal_le_ofReal (q := 1 / 8) ?_).trans_eq (by norm_num
      [ENNReal.ofReal_div_of_pos])
    have hmul := mul_le_mul_of_nonneg_right hI (show 0 ≤ K * (n : ℝ)⁻¹ ^ 2 by positivity)
    have hco : 4 * (n : ℝ) * (K * (n : ℝ)⁻¹ ^ 2) = 4 * K / n := by
      rw [div_eq_mul_inv, show 4 * (n : ℝ) * (K * (n : ℝ)⁻¹ ^ 2) =
        (4 * K) * ((n : ℝ) * (n : ℝ)⁻¹ ^ 2) by ring, pow_obstruct_inv_sq_mul _ hn₀]
    have hval : 4 * K / n ≤ 1 / 16 := (div_le_iff₀ hn₀).mpr (by linarith only [hKn])
    change (n : ℝ) ^ (-5 : ℝ) ≤ 1 / 16 at hsmall
    linarith only [hmul.trans_eq hco, hval, hsmall]
  refine ⟨E, hE, fun {lam} hlam ω hω z hz => ?_⟩
  have hprice : powPinCost μ n 0 0 lam k 0 ω =
      ⨅ y : ℤ, ((powEndpointTime n ω k y - n * slopeCost μ 0 + lam * |(y : ℝ)| : ℝ) : EReal) := by
    unfold powPinCost termCost
    congr 1
    funext y
    rw [← pow_endpoint_time_coe hn ω k y, ← EReal.coe_add]
    congr 1
    norm_num
    ring
  have hlo (y : ℤ) : -(2 * (n : ℝ) ^ (4 / 5 : ℝ)) ≤
      powEndpointTime n ω k y - n * slopeCost μ 0 + lam * |(y : ℝ)| := by
    rcases le_or_gt |(y : ℝ) - k| ((n : ℝ) / 4) with hy | hy
    · have hI : y ∈ I := by
        have h₁ : (k : ℝ) - n ≤ y := by linarith only [(abs_le.mp hy).1, hn₀]
        have h₂ : (y : ℝ) ≤ k + n := by linarith only [(abs_le.mp hy).2, hn₀]
        exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
      have hgood : ω ∉ D y := fun h =>
        hω (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨y, hI, h⟩)))
      have ht := le_of_not_gt (fun h => hgood ⟨k, h⟩)
      have hs := powTree_slope_support μ hd (((y : ℝ) - k) / n)
      rw [hder, zero_mul, add_zero] at hs
      have hdev : ((n : ℝ) + |(y : ℝ) - k|) ^ (4 / 5 : ℝ) ≤ 2 * (n : ℝ) ^ (4 / 5 : ℝ) := by
        refine (Real.rpow_le_rpow (by positivity) (show (n : ℝ) + |(y : ℝ) - k| ≤ 2 * n by
          linarith only [hy, hn₀]) (by norm_num)).trans ?_
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn₀.le]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (4 / 5 : ℝ) ≤ 1)
      linarith only [ht, mul_le_mul_of_nonneg_left hs hn₀.le, hdev,
        mul_nonneg hlam (abs_nonneg (y : ℝ))]
    · have ht := hfar' ω (fun h => hω (Or.inr h)) y (by simpa only [mul_zero, sub_zero] using hy)
      rw [powTree_point_vtx_sub, powTree_tangent_pt2, hder, zero_mul,
        add_zero, Int.cast_natCast, Int.cast_zero, sub_zero] at ht
      have hstrip := ENNReal.toReal_mono
        (stripTime_lt_top (by exact_mod_cast hn) ω
          (show InStrip 0 n (vtx 0 k) from ⟨le_rfl, Int.natCast_nonneg n⟩)
          (show InStrip 0 n (vtx n y) from ⟨Int.natCast_nonneg n, le_rfl⟩)).ne
        (passageTime_le_stripTime 0 n ω (vtx 0 k) (vtx n y))
      rw [ENNReal.coe_toReal] at hstrip
      change _ ≤ powEndpointTime n ω k y at hstrip
      linarith only [ht.trans hstrip, mul_nonneg hlam (abs_nonneg (y : ℝ)),
        Real.rpow_nonneg hn₀.le (4 / 5 : ℝ)]
  have hzlo : -(2 * (n : ℝ) ^ (4 / 5 : ℝ)) ≤ z := by
    have h : ((-(2 * (n : ℝ) ^ (4 / 5 : ℝ)) : ℝ) : EReal) ≤ powPinCost μ n 0 0 lam k 0 ω := by
      rw [hprice]
      exact le_iInf fun y => EReal.coe_le_coe_iff.mpr (hlo y)
    exact EReal.coe_le_coe_iff.mp (hz ▸ h)
  have hzhi : z ≤ powEndpointTime n ω k k - n * slopeCost μ 0 + lam * |(k : ℝ)| :=
    EReal.coe_le_coe_iff.mp (by rw [← hz, hprice]; exact iInf_le _ k)
  have hhi : powEndpointTime n ω k k ≤ n * slopeCost μ 0 + U * (n : ℝ) ^ (4 / 5 : ℝ) :=
    le_of_not_gt (fun h => hω (Or.inl (Or.inl h)))
  have hp := Real.rpow_nonneg hn₀.le (4 / 5 : ℝ)
  have hleft := mul_le_mul_of_nonneg_right (le_max_left (2 : ℝ) U) hp
  have hright := mul_le_mul_of_nonneg_right (le_max_right (2 : ℝ) U) hp
  exact abs_le.mpr ⟨by linarith only [hzlo, hleft, mul_nonneg hlam (abs_nonneg (k : ℝ))],
    by linarith only [hzhi, hhi, hright]⟩

theorem pow_obstruct_rpow_ratio (u v : ℝ) (huv : u < v) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ u / (n : ℝ) ^ v) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr huv)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  change (n : ℝ) ^ (-(v - u)) = (n : ℝ) ^ u / (n : ℝ) ^ v
  rw [← Real.rpow_sub hn₀, neg_sub]

/-- Supply a single full sequence of admissible gain parameters along the horizontal axis. -/
theorem pow_obstruct_fallback
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    {κ eta c₀ : ℝ} (hκ : 0 < κ) (heta : 0 < eta) (hetaκ : eta ≤ κ)
    (hgap : 4 * κ ≤ μ.val (pt2 0 1)) (hc₀ : c₀ ≤ 9 / 10) :
    ∃ (w lam H : ℕ → ℝ) (i : ℕ → ℤ),
      deriv (slopeCost μ) 0 = 0 ∧
      Tendsto (fun n => w n / n) atTop (𝓝 0) ∧ Tendsto (fun n => H n / w n) atTop (𝓝 0) ∧
      (∀ᶠ n : ℕ in atTop, (n : ℝ) ^ c₀ ≤ w n ∧ |(i n : ℝ)| ≤ w n / 8 ∧
        w n / 100 ≤ -(i n : ℝ) ∧ 0 ≤ w n ∧
        (Real.log n) ^ (-4 : ℝ) ≤ lam n ∧ lam n ≤ eta ∧ 10 ≤ H n ∧ PowSlowWindow n 0 (w n) μ) ∧
      ∀ᶠ n in atTop,
        (3 / 4 : ℝ≥0∞) ≤ P {ω |
          |(powPinCost μ n 0 (deriv (slopeCost μ) 0) (lam n) (i n) 0 ω).toReal -
            (powPinCost μ n 0 (deriv (slopeCost μ) 0) (lam n) 0 0 ω).toReal| ≤ H n - 3} := by
  obtain ⟨hd, C, hC, hholder⟩ := pow_slopeCost_deriv_holder μ hC1
  have hder : deriv (slopeCost μ) 0 = 0 := by
    have h := regDouble_deriv_neg μ hd (timeConstant_refl F P hP μ hμ 1) 0
    rw [neg_zero] at h
    linarith only [h]
  obtain ⟨B, hB, hpin⟩ := pow_obstruct_fallback_pins F hexp hatom P hP μ hμ hC1 hder
  let w (n : ℕ) := (n : ℝ) ^ (9 / 10 : ℝ)
  let lam (n : ℕ) := (Real.log n) ^ (-4 : ℝ)
  let H (n : ℕ) := 2 * B * (n : ℝ) ^ (4 / 5 : ℝ) + 2 * lam n * w n + 10
  let i (n : ℕ) := powObstructStart (w n) 1 0
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlam : Tendsto lam atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4)).comp
    (Real.tendsto_log_atTop.comp hnat)
  have hw : Tendsto (fun n => w n / n) atTop (𝓝 0) := by
    simpa only [w, Real.rpow_one] using pow_obstruct_rpow_ratio (9 / 10) 1 (by norm_num)
  have hH : Tendsto (fun n => H n / w n) atTop (𝓝 0) := by
    have h₁ := (pow_obstruct_rpow_ratio (4 / 5) (9 / 10) (by norm_num)).const_mul (2 * B)
    have h₂ : Tendsto (fun n => 2 * lam n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hlam.const_mul (2 : ℝ)
    have h₃ := (pow_obstruct_rpow_ratio 0 (9 / 10) (by norm_num)).const_mul 10
    have hh := (h₁.add h₂).add h₃
    rw [mul_zero, mul_zero, add_zero, add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hw₀ : 0 < w n := Real.rpow_pos_of_pos hn₀ _
    change 2 * B * ((n : ℝ) ^ (4 / 5 : ℝ) / w n) + 2 * lam n +
      10 * ((n : ℝ) ^ (0 : ℝ) / w n) = _
    rw [Real.rpow_zero, mul_one_div, ← mul_div_assoc, eq_div_iff hw₀.ne']
    field_simp
    ring
  have hlogbig := (Real.tendsto_log_atTop.comp hnat).eventually_ge_atTop 1
  have hsmall := ((isLittleO_log_rpow_rpow_atTop 50 (by norm_num : (0 : ℝ) < 1 / 40)).comp_tendsto
    hnat).bound (inv_pos.mpr hC)
  have hwbig := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp
    hnat).eventually_ge_atTop 400
  have hdata : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ c₀ ≤ w n ∧ |(i n : ℝ)| ≤ w n / 8 ∧
      w n / 100 ≤ -(i n : ℝ) ∧ 0 ≤ w n ∧
      (Real.log n) ^ (-4 : ℝ) ≤ lam n ∧ lam n ≤ eta ∧ 10 ≤ H n ∧ PowSlowWindow n 0 (w n) μ := by
    filter_upwards [hlogbig, hsmall, hlam.eventually (eventually_le_nhds heta),
      hwbig, eventually_ge_atTop (2 : ℕ)] with n hlog hsmall hlam₁ hwbig hn
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hn₀ := zero_lt_one.trans_le hn₁
    have hl : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog
    have hlam₀ : 0 ≤ lam n := Real.rpow_nonneg hl.le _
    have hw₀ : 0 ≤ w n := Real.rpow_nonneg hn₀.le _
    have hstart := pow_obstruct_start_bounds (w := w n) (m := 1) (r := 0)
      le_rfl (by simpa only [Nat.cast_one, mul_one, Function.comp_apply, w] using hwbig)
        (Nat.zero_le _)
    refine ⟨Real.rpow_le_rpow_of_exponent_le hn₁ hc₀, hstart.1, hstart.2, hw₀, le_rfl,
      hlam₁, ?_, hn, fun u hu => ?_⟩
    · change 10 ≤ 2 * B * (n : ℝ) ^ (4 / 5 : ℝ) + 2 * lam n * w n + 10
      exact le_add_of_nonneg_left (add_nonneg (by positivity) (by positivity))
    · have hu' : |u| ≤ (n : ℝ) ^ (-1 / 10 : ℝ) := by
        apply hu.trans
        rw [show (-1 / 10 : ℝ) = 9 / 10 - 1 by norm_num, Real.rpow_sub hn₀, Real.rpow_one]
        exact div_le_div_of_nonneg_left hw₀ hn₀ (by linarith only [hn₀])
      simp only [Function.comp_apply, Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hn₀.le _)] at hsmall
      have htimes : C * (Real.log n) ^ (50 : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ) := by
        rw [inv_mul_eq_div] at hsmall
        exact by simpa only [mul_comm] using (le_div_iff₀ hC).mp hsmall
      have he : C * (n : ℝ) ^ (-1 / 40 : ℝ) ≤ (Real.log n) ^ (-50 : ℝ) := by
        rw [show (-1 / 40 : ℝ) = -(1 / 40) by ring, Real.rpow_neg hn₀.le, Real.rpow_neg hl.le,
          ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hn₀ _), inv_mul_eq_div,
          le_div_iff₀ (Real.rpow_pos_of_pos hl _)]
        exact htimes
      calc
        _ ≤ C * |u| ^ (1 / 4 : ℝ) := by simpa only [zero_add, sub_zero] using hholder u 0
        _ ≤ C * ((n : ℝ) ^ (-1 / 10 : ℝ)) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hu' (by norm_num)) hC.le
        _ ≤ _ := by
          rwa [← Real.rpow_mul hn₀.le, show (-1 / 10 : ℝ) * (1 / 4) = -1 / 40 by norm_num]
  refine ⟨w, lam, H, i, hder, hw, hH, hdata, ?_⟩
  filter_upwards [hpin, hdata, hlogbig] with n ⟨hn, hpin⟩ hdata hlog
  obtain ⟨Ei, hEi, hi⟩ := hpin (i n)
  obtain ⟨E0, hE0, hz⟩ := hpin 0
  have hlam₀ : 0 ≤ lam n := Real.rpow_nonneg (zero_lt_one.trans_le hlog).le _
  have hgap' : |(0 : ℝ)| + |lam n| ≤ μ.val (pt2 0 1) - κ := by
    rw [abs_zero, zero_add, abs_of_nonneg hlam₀]
    linarith only [hκ, hgap, hdata.2.2.2.2.2.1.trans hetaκ]
  obtain ⟨hint, hfin⟩ :=
    pow_obstruct_pin_integrable_and_finite F hexp (zero_atom_lt_bondCriticalProb_of_minWeight
      hatom) P hP μ hμ hκ hn hgap' (t := 0)
  rw [hder]
  apply pow_obstruct_mass_of_exception P ((hint (i n) 0).sub (hint 0 0)).aemeasurable
    (B := Ei ∪ E0)
  · refine (measure_union_le _ _).trans ((add_le_add hEi hE0).trans_eq ?_)
    calc
      _ = ENNReal.ofReal (1 / 8 : ℝ) + ENNReal.ofReal (1 / 8 : ℝ) := by
        norm_num [ENNReal.ofReal_div_of_pos]
      _ = 1 / 4 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
        [ENNReal.ofReal_div_of_pos]
  · filter_upwards [hfin] with ω hω hmem
    obtain ⟨z₁, hz₁⟩ := hω (i n) 0
    obtain ⟨z₀, hz₀⟩ := hω 0 0
    have hi' := hi hlam₀ ω (fun h => hmem (Or.inl h)) z₁ hz₁
    have hz' := hz hlam₀ ω (fun h => hmem (Or.inr h)) z₀ hz₀
    rw [Int.cast_zero, abs_zero, mul_zero, add_zero] at hz'
    rw [Pi.sub_apply, hz₁, hz₀, EReal.toReal_coe, EReal.toReal_coe]
    have hr := mul_le_mul_of_nonneg_left hdata.2.1 hlam₀
    have hnon := mul_nonneg hlam₀ hdata.2.2.2.1
    dsimp only [H]
    linarith only [abs_sub z₁ z₀, hi', hz', hr, hnon]

end FPPLattice
