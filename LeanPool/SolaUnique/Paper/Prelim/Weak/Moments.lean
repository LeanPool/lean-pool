/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Weak.Distribution
public import Mathlib.MeasureTheory.Integral.Average
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Tactic.FieldSimp

/-! # Weak: Moments -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PLaplace.Paper

/-- Integrate the trivial distribution bound below the cutoff and the power bound above it. -/
private theorem lintegral_rpow_le_of_tail {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : AEMeasurable f μ) (hf₀ : ∀ x, 0 ≤ f x)
    {s r a A c : ℝ} (hs : 0 < s) (hsr : s < r) (ha : 0 < a) (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hμ : μ univ ≠ ∞)
    (htail : ∀ t : ℝ, 0 < t → μ {x | t < f x} ≤ ENNReal.ofReal (c * A * t ^ (-r))) :
    (∫⁻ x, ENNReal.ofReal (f x ^ s) ∂μ) ≤
      ENNReal.ofReal (μ.real univ * a ^ s + (c * s / (r - s)) * A * a ^ (s - r)) := by
  let F : ℝ → ℝ≥0∞ := fun t => μ {x | t < f x} * ENNReal.ofReal (t ^ (s - 1))
  have hsmall : (∫⁻ t in Ioc 0 a, F t) ≤ ENNReal.ofReal (μ.real univ * (a ^ s / s)) := by
    have hi : IntervalIntegrable (fun t : ℝ => t ^ (s - 1)) volume 0 a :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hi' : IntegrableOn (fun t : ℝ => t ^ (s - 1)) (Ioc 0 a) :=
      (uIoc_of_le ha.le) ▸ hi.1
    have hm : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (s - 1))) :=
      (measurable_id.pow_const _).ennreal_ofReal
    have hnn : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 a), 0 ≤ t ^ (s - 1) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
      exact Real.rpow_nonneg ht.1.le _
    have hint : (∫ t in Ioc 0 a, t ^ (s - 1)) = a ^ s / s := by
      rw [← intervalIntegral.integral_of_le ha.le, integral_rpow (Or.inl (by linarith))]
      simp [Real.zero_rpow hs.ne']
    calc
      _ ≤ ∫⁻ t in Ioc 0 a, μ univ * ENNReal.ofReal (t ^ (s - 1)) :=
        lintegral_mono fun t => mul_le_mul_of_nonneg_right (measure_mono (subset_univ _)) zero_le
      _ = _ := by
        rw [lintegral_const_mul _ hm, ← ofReal_integral_eq_lintegral_ofReal hi' hnn, hint,
            measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hμ]
  have hlarge : (∫⁻ t in Ioi a, F t) ≤ ENNReal.ofReal (c * A * (a ^ (s - r) / (r - s))) := by
    have hexp : s - 1 - r < -1 := by linarith
    have hm : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (s - 1 - r))) :=
      (measurable_id.pow_const _).ennreal_ofReal
    have hnn : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi a), 0 ≤ t ^ (s - 1 - r) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg (ha.trans ht).le _
    have hint : (∫ t in Ioi a, t ^ (s - 1 - r)) = a ^ (s - r) / (r - s) := by
      rw [integral_Ioi_rpow_of_lt hexp ha, show s - 1 - r + 1 = s - r by ring,
        show r - s = -(s - r) by ring, div_neg, neg_div]
    calc
      _ ≤ ∫⁻ t in Ioi a, ENNReal.ofReal (c * A) * ENNReal.ofReal (t ^ (s - 1 - r)) := by
        apply lintegral_mono_ae
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
        have ht₀ := ha.trans ht
        calc
          F t ≤ ENNReal.ofReal (c * A * t ^ (-r)) * ENNReal.ofReal (t ^ (s - 1)) :=
            mul_le_mul_of_nonneg_right (htail t ht₀) zero_le
          _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg hc hA)]
            congr 1
            rw [mul_assoc, ← Real.rpow_add ht₀]
            congr 2
            ring
      _ = _ := by
        rw [lintegral_const_mul _ hm,
          ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hexp ha) hnn,
          hint, ← ENNReal.ofReal_mul (mul_nonneg hc hA)]
  have hcut : (∫⁻ t in Ioi 0, F t) =
      (∫⁻ t in Ioc 0 a, F t) + ∫⁻ t in Ioi a, F t := by
    rw [← Ioc_union_Ioi_eq_Ioi ha.le, lintegral_union measurableSet_Ioi]
    exact Set.disjoint_left.2 fun _ hx hy => (not_lt_of_ge hx.2) hy
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (Filter.Eventually.of_forall hf₀) hf hs]
  change ENNReal.ofReal s * (∫⁻ t in Ioi 0, F t) ≤ _
  rw [hcut]
  refine (mul_le_mul_of_nonneg_left (add_le_add hsmall hlarge) zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hs.le]
  congr 1
  rw [mul_add, show s * (μ.real univ * (a ^ s / s)) = μ.real univ * a ^ s by field_simp]
  ring

private theorem average_rpow_le_of_tail {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : AEMeasurable f μ) (hf₀ : ∀ x, 0 ≤ f x)
    {s r A c : ℝ} (hs : 0 < s) (hsr : s < r) (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hμ : μ univ ≠ ∞)
    (htail : ∀ t : ℝ, 0 < t → μ {x | t < f x} ≤ ENNReal.ofReal (c * A * t ^ (-r))) :
    Integrable (fun x => f x ^ s) μ ∧
      ((μ.real univ)⁻¹ * ∫ x, f x ^ s ∂μ) ^ s⁻¹ ≤
        (1 + c * s / (r - s)) ^ s⁻¹ * (μ.real univ) ^ (-r⁻¹) * A ^ r⁻¹ := by
  have hr := hs.trans hsr
  by_cases hμ₀ : μ univ = 0
  · have hm := Measure.measure_univ_eq_zero.mp hμ₀
    subst μ
    simp [Real.zero_rpow (inv_ne_zero hs.ne'), Real.zero_rpow (neg_ne_zero.2 (inv_ne_zero hr.ne'))]
  have hf₀' : 0 ≤ᵐ[μ] (fun x => f x ^ s) :=
    Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hf₀ x) _
  have hconv := lintegral_ofReal_ne_top_iff_integrable (hf.pow_const s).aestronglyMeasurable hf₀'
  rcases eq_or_lt_of_le hA with rfl | hA'
  · have hzero : (∫⁻ x, ENNReal.ofReal (f x ^ s) ∂μ) = 0 := by
      rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (Filter.Eventually.of_forall hf₀) hf hs]
      have htail₀ : ∀ t : ℝ, 0 < t → μ {x | t < f x} = 0 := by
        intro t ht
        simpa using htail t ht
      have heq : (∫⁻ t in Ioi 0, μ {x | t < f x} * ENNReal.ofReal (t ^ (s - 1))) = 0 := by
        rw [← lintegral_zero]
        apply lintegral_congr_ae
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
        rw [htail₀ t ht, zero_mul]
      rw [heq, mul_zero]
    have hi := hconv.mp (by rw [hzero]; exact ENNReal.zero_ne_top)
    refine ⟨hi, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hi hf₀'] at hzero
    have hI : (∫ x, f x ^ s ∂μ) = 0 :=
      le_antisymm (ENNReal.ofReal_eq_zero.mp hzero)
        (integral_nonneg fun x => Real.rpow_nonneg (hf₀ x) _)
    rw [hI, mul_zero, Real.zero_rpow (inv_ne_zero hs.ne'),
      Real.zero_rpow (inv_ne_zero hr.ne'), mul_zero]
  · let V := μ.real univ
    have hV : 0 < V := ENNReal.toReal_pos hμ₀ hμ
    let a := (A / V) ^ r⁻¹
    have ha : 0 < a := Real.rpow_pos_of_pos (div_pos hA' hV) _
    have habalance : a ^ r = A / V :=
      Real.rpow_inv_rpow (div_nonneg hA hV.le) hr.ne'
    have hAeq : A = V * a ^ r := by
      rw [habalance]
      field_simp
    let K := 1 + c * s / (r - s)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hbound := lintegral_rpow_le_of_tail hf hf₀ hs hsr ha hA hc hμ htail
    have hbalance : V * a ^ s + (c * s / (r - s)) * A * a ^ (s - r) = V * (K * a ^ s) := by
      rw [hAeq]
      have hpowers : a ^ r * a ^ (s - r) = a ^ s := by
        rw [← Real.rpow_add ha, show r + (s - r) = s by ring]
      dsimp [K]
      rw [show (c * s / (r - s)) * (V * a ^ r) * a ^ (s - r) =
          (c * s / (r - s)) * V * (a ^ r * a ^ (s - r)) by ring, hpowers]
      ring
    change (∫⁻ x, ENNReal.ofReal (f x ^ s) ∂μ) ≤
      ENNReal.ofReal (V * a ^ s + (c * s / (r - s)) * A * a ^ (s - r)) at hbound
    rw [hbalance] at hbound
    have hi := hconv.mp (hbound.trans_lt ENNReal.ofReal_lt_top).ne
    refine ⟨hi, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hi hf₀',
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hbound
    have hnorm : V⁻¹ * (∫ x, f x ^ s ∂μ) ≤ K * a ^ s := by
      calc
        _ ≤ V⁻¹ * (V * (K * a ^ s)) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.2 hV.le)
        _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hV.ne', one_mul]
    calc
      _ ≤ (K * a ^ s) ^ s⁻¹ :=
        Real.rpow_le_rpow
          (mul_nonneg (inv_nonneg.2 hV.le) (integral_nonneg fun x => Real.rpow_nonneg (hf₀ x) _))
          hnorm (inv_nonneg.2 hs.le)
      _ = K ^ s⁻¹ * a := by
        rw [Real.mul_rpow hK (Real.rpow_nonneg ha.le _), Real.rpow_rpow_inv ha.le hs.ne']
      _ = _ := by
        rw [show a = V ^ (-r⁻¹) * A ^ r⁻¹ by
          dsimp [a]
          rw [Real.div_rpow hA hV.le, div_eq_inv_mul, ← Real.rpow_neg hV.le], mul_assoc]

/-- `lem:weak#moments`.
The weak gradient estimate gives a bound for every subcritical averaged moment. -/
theorem lem_weak.moments (n : ℕ) (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (C_S : ℝ) (hC_S : 1 ≤ C_S) (s : ℝ) (hs : 1 ≤ s) (hsr : s < sStar n p hp hpn) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (D : TopologicalSpace.Opens (Fin n → ℝ)), Bornology.IsBounded (D : Set (Fin n → ℝ)) →
      ∀ (w : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
        MemSobolev D 1 le_rfl w G →
      ∀ (c_w e : ℝ), 0 ≤ e →
        (∀ (t : ℝ) (ht : 0 < t), ∃ H : (Fin n → ℝ) → (Fin n → ℝ),
          MemSobolev D p (by linarith) (fun x => trunc t ht (w x - c_w)) H ∧
          (∫ x in (D : Set (Fin n → ℝ)), len (H x) ^ p) ≤ t * e ∧
          eLpNorm (fun x => trunc t ht (w x - c_w))
              (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) (volume.restrict (D : Set _)) ≤
            ENNReal.ofReal C_S *
              eLpNorm (fun x => len (H x)) (ENNReal.ofReal p) (volume.restrict (D : Set _))) →
        IntegrableOn (fun x => len (G x) ^ s) (D : Set (Fin n → ℝ)) ∧
          (⨍ x in (D : Set (Fin n → ℝ)), len (G x) ^ s) ^ (1 / s) ≤
            c * (volume.real (D : Set (Fin n → ℝ))) ^ (-1 / sStar n p hp hpn) *
              e ^ (1 / (p - 1)) := by
  obtain ⟨c₀, hc₀, hdistribution⟩ := lem_weak.distribution n p hp hpn C_S hC_S
  let r := sStar n p hp hpn
  let q := (n : ℝ) / ((n : ℝ) - 1)
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hn : 1 < (n : ℝ) := by linarith
  have hq : 0 < q := div_pos (by linarith) (sub_pos.2 hn)
  have hqr : q * r⁻¹ = 1 / (p - 1) := by
    dsimp [q, r, sStar]
    field_simp [show (n : ℝ) ≠ 0 by linarith, show p - 1 ≠ 0 by linarith,
      show (n : ℝ) - 1 ≠ 0 by linarith]
  refine ⟨(1 + c₀ * s / (r - s)) ^ s⁻¹, by positivity, ?_⟩
  intro D hD w G hw c_w e he htrunc
  let μ := volume.restrict (D : Set (Fin n → ℝ))
  have hμ : μ univ = volume (D : Set (Fin n → ℝ)) := Measure.restrict_apply_univ _
  have hf : AEMeasurable (fun x => len (G x)) μ := (memLp_len
      hw.2.1).aestronglyMeasurable.aemeasurable
  obtain ⟨hi, hb⟩ := average_rpow_le_of_tail hf (fun x => len_nonneg (G x)) hs₀ hsr
    (Real.rpow_nonneg he q) hc₀.le (hμ.trans_ne hD.measure_lt_top.ne)
    (hdistribution D hD w G hw c_w e he htrunc)
  refine ⟨hi, ?_⟩
  rw [← Real.rpow_mul he, hqr, measureReal_def, hμ, ← measureReal_def] at hb
  rw [setAverage_eq, smul_eq_mul, one_div, neg_div, one_div]
  exact hb

end PLaplace.Paper

end
