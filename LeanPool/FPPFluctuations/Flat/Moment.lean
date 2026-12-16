/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Flat.Endpoints
import LeanPool.FPPFluctuations.Flat.Upper
import LeanPool.FPPFluctuations.Cells.DevApi
import LeanPool.FPPFluctuations.Shift.Basic
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.Tube.Tails
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Responses.GaussianSum
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Os.Moments

/-! # Fourth moment of the free-terminal strip cost -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Set Metric
open FPPFluctuations.Strip FPPFluctuations.Shift FPPFluctuations.Record
open FPPFluctuations.Cells FPPFluctuations.Exp FPPFluctuations.Tube
open scoped ENNReal

namespace FPPFluctuations.Flat

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem flat_gaussian_sum {c : ℝ} (hc : 0 < c) :
    (∑' j : ℤ, ENNReal.ofReal (Real.exp (-c * (j : ℝ) ^ 2))) ≤
      ENNReal.ofReal (2 / (1 - Real.exp (-c))) := by
  let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  have he (j : ℤ) : e j 0 = j := rfl
  have hs := e.tsum_eq (fun z => ENNReal.ofReal (Real.exp (-c * ∑ i, ((z i : ℝ)) ^ 2)))
  simp only [Fin.sum_univ_one, he] at hs
  rw [hs]
  simpa only [pow_one, Fin.sum_univ_one] using Paper.Proofs.Responses.tsum_exp_neg_sq_le hc 1

private theorem flat_exists_low_cost_terminal (X : Setting.{u} 1) {m M n : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hn : 1 ≤ n) (ω : X.Ω) (a : ℝ) :
    ∃ y : Pt 1, Pt.lon y = n ∧ dist (pt 0 a) y ≤ ((M + 1) / m) * n ∧
      X.passTime ω (pt 0 a) y ≤ flatRV X M n a ω + 1 := by
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  let : Nonempty (terminal n) := ⟨⟨pt n a, rfl⟩⟩
  obtain ⟨y, hy⟩ : ∃ y : terminal n,
      stripDist M (X.ρ ω) n (pt 0 a) y < flatRV X M n a ω + 1 := by
    apply exists_lt_of_ciInf_lt
    change flatRV X M n a ω < flatRV X M n a ω + 1
    linarith
  have hyS : (y : Pt 1) ∈ strip n := ⟨by rw [y.property]; exact hn₀.le, y.property.le⟩
  have hstart := pt_zero_mem_strip hn₀.le a
  have hd := mul_dist_le_stripDist (flat_densityBounds X hm hX ω) hstart hyS
  have hflat := (flat_rv_bounds X hm hX hn₀.le a ω).2
  refine ⟨y, y.property, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm (dist _ _) m]
    linarith only [hd, hy, hflat, hn, add_mul M 1 n, one_mul n]
  · rw [strip_eq_set] at hstart hyS
    exact (flat_free_le_slabTime X (fun ω x => (hX ω x).2) (e1Slab 0 n) hn₀ ω hstart hyS).trans
      hy.le

/-- The negative part of the flat fluctuation has a uniform exponential moment. -/
theorem flat_lintegral_exp_lower (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) :
    ∃ U n₀ : ℝ, 0 < U ∧ ∀ n : ℝ, n₀ ≤ n → 1 ≤ n → ∀ a : ℝ,
      (∫⁻ ω, ENNReal.ofReal (Real.exp (max (n - flatRV X M n a ω) 0 / envelope X n)) ∂X.P) ≤
        ENNReal.ofReal U := by
  let D := 1 + (M + 1) / m
  have hM : 0 ≤ M := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure X.P
    exact (flat_densityBounds X hm hX ω).upper_pos.le
  have hD₁ : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hD : 0 < D := zero_lt_one.trans_le hD₁
  let b := 1 + 1 / (8 * D)
  let c := 1 / (4 * D)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨C, L, hcell⟩ := flat_terminal_cell_exp m M X hnorm hm hX (B := D + 1) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (flat_eventually_envelope_le X hnorm hm hX one_pos)
  let U := 1 + (max C 1 * Real.exp b) * (2 / (1 - Real.exp (-c)))
  have hden : 0 < 1 - Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have hU : 0 < U := by dsimp [U]; positivity
  refine ⟨U, max L N, hU, fun n hn hn₁ a => ?_⟩
  let Q := envelope X n
  let W := wScale X n
  have hQ₁ : 1 ≤ Q := flat_envelope_one_le X hn₁
  have hQ : 0 < Q := zero_lt_one.trans_le hQ₁
  have hn₀ : 0 < n := zero_lt_one.trans_le hn₁
  have hW : 0 < W := flat_width_pos X hn₁
  have hWn : W ≤ n := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨hn₀.le, ?_⟩
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hN n ((le_max_right _ _).trans
      hn)) hn₀.le
  let dev (j : ℤ) := cellDev X (vseg 0 a W) (vseg n (a + (j : ℝ) * W) W)
  let good (j : ℤ) := |(j : ℝ) * W| ≤ (D + 1) * n
  classical
  let f (j : ℤ) (ω : X.Ω) := if good j then
    ENNReal.ofReal (Real.exp (b - c * (j : ℝ) ^ 2)) * ENNReal.ofReal (Real.exp (dev j ω / Q)) else 0
  have hdev (j : ℤ) (ω : X.Ω) (y : Pt 1) (hy : y ∈ vseg n (a + (j : ℝ) * W) W) :
      |X.passTime ω (pt 0 a) y - dist (pt 0 a) y| ≤ dev j ω := by
    refine tube_abs_passTime_sub_dist_le_cellDev X hM (fun ω x => (hX ω x).2) ω
      (D := n + |(j : ℝ) * W| + W) ?_ ⟨rfl, by rw [tube_trv_pt, sub_self, abs_zero]; positivity⟩ hy
    intro x hx z hz
    obtain ⟨_, _, hd⟩ := tube_dist_bounds x z
    rw [hx.1, hz.1, zero_sub, abs_neg, abs_of_pos hn₀] at hd
    refine hd.trans ?_
    have he := abs_sub (trv x - a) (trv z - (a + (j : ℝ) * W))
    rw [show trv x - a - (trv z - (a + (j : ℝ) * W)) =
      trv x - a + ((a + (j : ℝ) * W) - trv z) by ring] at he
    have he' := abs_sub (trv x - a + ((a + (j : ℝ) * W) - trv z)) ((j : ℝ) * W)
    rw [show trv x - a + (a + (j : ℝ) * W - trv z) - (j : ℝ) * W = trv x - trv z by ring] at he'
    linarith only [hx.2, hz.2, he, he']
  have hpoint (ω : X.Ω) : ENNReal.ofReal (Real.exp (max (n - flatRV X M n a ω) 0 / Q)) ≤
      1 + ∑' j : ℤ, f j ω := by
    by_cases hflat : n ≤ flatRV X M n a ω
    · rw [max_eq_right (sub_nonpos.mpr hflat), zero_div, Real.exp_zero, ENNReal.ofReal_one]
      exact le_self_add
    obtain ⟨y, hy, hdy, hpass⟩ := flat_exists_low_cost_terminal X hm hX hn₁ ω a
    obtain ⟨j, hj⟩ := flat_exists_terminal_cell (a := a) hW hy
    have hdist : dist (pt 0 a) y ≤ D * n := by
      refine hdy.trans (mul_le_mul_of_nonneg_right ?_ hn₀.le)
      dsimp [D]
      linarith
    have hgt : good j := by
      have hh := abs_sub (trv y - a) (trv y - (a + (j : ℝ) * W))
      rw [show trv y - a - (trv y - (a + (j : ℝ) * W)) = (j : ℝ) * W by ring] at hh
      have hy' := (tube_dist_bounds y (pt 0 a)).2.1
      rw [tube_trv_pt, dist_comm] at hy'
      change |(j : ℝ) * W| ≤ (D + 1) * n
      rw [add_mul, one_mul]
      linarith only [hh, hy', hdist, hj.2, hWn, hW]
    have hcurv := flat_terminal_curvature X hn₁ hD hj hdist
    have hlow : n - flatRV X M n a ω ≤ (b - c * (j : ℝ) ^ 2) * Q + dev j ω := by
      have hab := (abs_le.mp (hdev j ω y hj)).1
      have he : ((j : ℝ) ^ 2 / 2 - 1 / 4) / (2 * D) = c * (j : ℝ) ^ 2 - (b - 1) := by
        dsimp [b, c]
        field_simp; ring
      rw [he] at hcurv
      change n + (c * (j : ℝ) ^ 2 - (b - 1)) * Q ≤ _ at hcurv
      linarith only [hab, hpass, hcurv, hQ₁,
        show (c * (j : ℝ) ^ 2 - (b - 1)) * Q + (b - c * (j : ℝ) ^ 2) * Q = Q by ring]
    rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hflat))]
    refine le_trans (b := f j ω) ?_ ?_
    swap
    · exact (le_tsum (f := fun i => f i ω) j).trans (le_add_self (b := 1))
    dsimp [f]
    rw [ite_eq_left hgt, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    apply (div_le_iff₀ hQ).mpr
    convert hlow using 1
    rw [add_mul, div_mul_cancel₀ _ hQ.ne']
  have hmeas (j : ℤ) : AEMeasurable (f j) X.P := by
    by_cases hj : good j
    · simpa only [f, dev, ite_eq_left hj] using
        (((aemeasurable_cellDev X hm hX _ _).div_const Q).exp.ennreal_ofReal.const_mul
          (ENNReal.ofReal (Real.exp (b - c * (j : ℝ) ^ 2))))
    · simp [f, hj]
  have hcoeff (j : ℤ) : (∫⁻ ω, f j ω ∂X.P) ≤
      ENNReal.ofReal (max C 1 * Real.exp b) * ENNReal.ofReal (Real.exp (-c * (j : ℝ) ^ 2)) := by
    by_cases hj : good j
    · simp only [f, ite_eq_left hj]
      rw [lintegral_const_mul'' _ (((aemeasurable_cellDev X hm hX _ _).div_const
        Q).exp.ennreal_ofReal)]
      refine (mul_le_mul_right ((hcell n ((le_max_left _ _).trans hn) hn₁ a j hj).trans
        (ENNReal.ofReal_le_ofReal (le_max_left C 1))) _).trans_eq ?_
      rw [sub_eq_add_neg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _),
        ENNReal.ofReal_mul (by positivity : 0 ≤ max C 1)]
      rw [neg_mul]
      ac_rfl
    · simp [f, hj]
  have hsum : (∫⁻ ω, ∑' j : ℤ, f j ω ∂X.P) ≤ ENNReal.ofReal (U - 1) := by
    rw [lintegral_tsum hmeas]
    refine (tsum_le_tsum hcoeff).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right (flat_gaussian_sum hc) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [U]
    ring
  calc
    _ ≤ ∫⁻ ω, 1 + ∑' j : ℤ, f j ω ∂X.P := lintegral_mono hpoint
    _ ≤ ENNReal.ofReal U := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      refine (add_le_add_right hsum 1).trans_eq ?_
      have hU : 0 ≤ U - 1 := by
        dsimp [U]
        exact sub_nonneg.mpr (le_add_of_nonneg_right (by positivity))
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hU]
      congr 1
      ring

private theorem flat_pow_four_le_exp {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) :
    x ^ 4 ≤ (24 * q ^ 4) * Real.exp (x / q) := by
  have h := Real.pow_div_factorial_le_exp (x / q) (div_nonneg hx hq.le) 4
  rw [div_pow] at h
  norm_num at h
  have h' := (div_le_iff₀ (by positivity : 0 < q ^ 4)).mp
    ((div_le_iff₀ (by norm_num : (0 : ℝ) < 24)).mp h)
  convert h' using 1
  ring

/-- **Lemma `flat`, fourth moment** (l.425): along diverging records `‖F(0) − n‖_{L⁴} ≤ C R(n)`. -/
theorem integral_flatRV_sub_pow_four_le (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) :
    ∃ C n₀ : ℝ, ∀ n : ℝ, n₀ ≤ n → IsRecord X n →
      ∫ ω, (flatRV X M n 0 ω - n) ^ 4 ∂X.P ≤ (C * envelope X n) ^ 4 := by
  obtain ⟨K, hK, hupper⟩ := flat_isOs_strip_competitor M X hnorm (fun ω x => (hX ω x).2)
  obtain ⟨U, L, hU, hlower⟩ := flat_lintegral_exp_lower m M X hnorm hm hX
  let C := 1 + 50 * K ^ 4 + 24 * U
  refine ⟨C, max 3 L, fun n hn hrec => ?_⟩
  let Q := envelope X n
  have hQ : 0 < Q := zero_lt_one.trans_le (flat_envelope_one_le X hrec.1)
  have hn₀ : 0 < n := zero_lt_one.trans_le hrec.1
  have hzero : pt 0 0 = (0 : Pt 1) := by simp [pt, Pt.mk]
  let Y (ω : X.Ω) := flatRV X M n 0 ω - n
  have hY : AEMeasurable Y X.P := (measurable_flatRV X hm hX n 0 hrec.1).sub_const n
  have hup : Cited.IsOs X.P 1 (K * Q) Y :=
    (hupper n ((le_max_left _ _).trans hn) hrec).mono zero_le_one (mul_pos hK hQ) hY
      (ae_of_all _ fun ω => sub_le_sub_right (by
        have h := flat_le_stripDist X hm hX hn₀.le 0 ω (n • e₁) (by simp)
        rwa [hzero] at h) n)
  have hp := hup.integral_pos_rpow_le (p := 4) one_pos (mul_pos hK hQ) (by norm_num)
  norm_num [Nat.factorial] at hp
  have hi := hup.integrable_pos_rpow (p := 4) one_pos (mul_pos hK hQ) (by norm_num)
  simp only [Real.rpow_ofNat] at hi
  let Z (ω : X.Ω) := max (n - flatRV X M n 0 ω) 0
  have hz : AEMeasurable Z X.P := (aemeasurable_const.sub (measurable_flatRV X hm hX n 0
    hrec.1)).max aemeasurable_const
  have hlin : (∫⁻ ω, ENNReal.ofReal (Z ω ^ 4) ∂X.P) ≤ ENNReal.ofReal (24 * Q ^ 4 * U) := by
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (24 * Q ^ 4) * ENNReal.ofReal (Real.exp (Z ω / Q)) ∂X.P := by
        apply lintegral_mono
        intro ω
        dsimp only
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (flat_pow_four_le_exp (le_max_right _ _) hQ)
      _ ≤ _ := by
        rw [lintegral_const_mul'' _ (hz.div_const Q).exp.ennreal_ofReal,
          ENNReal.ofReal_mul (p := 24 * Q ^ 4) (q := U) (by positivity)]
        exact mul_le_mul_right (hlower n ((le_max_right _ _).trans hn) hrec.1 0) _
  have hzi : Integrable (fun ω => Z ω ^ 4) X.P :=
    ⟨(hz.pow_const 4).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun ω => pow_nonneg (le_max_right _ _) _)).mpr (hlin.trans_lt
        ENNReal.ofReal_lt_top)⟩
  have hzbound : (∫ ω, Z ω ^ 4 ∂X.P) ≤ 24 * Q ^ 4 * U := by
    rw [← ofReal_integral_eq_lintegral_ofReal hzi (ae_of_all _ fun ω => pow_nonneg (le_max_right _
      _) _)] at hlin
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlin
  have heq (ω : X.Ω) : Y ω ^ 4 = max (Y ω) 0 ^ 4 + Z ω ^ 4 := by
    have he : Z ω = max (-Y ω) 0 := by dsimp [Z, Y]; rw [neg_sub]
    rw [he]
    rcases le_total 0 (Y ω) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
  change (∫ ω, Y ω ^ 4 ∂X.P) ≤ (C * Q) ^ 4
  simp_rw [heq]
  rw [integral_add hi hzi]
  apply (add_le_add hp hzbound).trans
  have hC : 1 ≤ C := by dsimp [C]; linarith only [show 0 ≤ 50 * K ^ 4 by positivity, hU]
  rw [mul_pow C Q]
  calc
    _ = (50 * K ^ 4 + 24 * U) * Q ^ 4 := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hc : 50 * K ^ 4 + 24 * U ≤ C := by dsimp [C]; linarith
      exact hc.trans (le_self_pow₀ hC (by norm_num))

end FPPFluctuations.Flat
