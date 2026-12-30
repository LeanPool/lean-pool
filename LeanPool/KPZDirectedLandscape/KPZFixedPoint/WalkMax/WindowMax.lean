/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.WalkMax.FirstCrossing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.WalkMax.Chernoff
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.WalkMax.FourthMoment
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The finite (L^4) maximal estimate and its transport to windows of independent steps. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem walkMaximum_memLp_four (n : ℕ) :
    MemLp (geometricWalkMaximum (n := n)) 4 (geometricSteps n) := by
  let f (k : Fin (n + 1)) (w : Fin n → ℕ) := ‖geometricWalk w k.val‖
  have hf : MemLp (fun w => ∑ k, f k w) 4 (geometricSteps n) :=
    memLp_finsetSum _ fun k _ => (geometricWalk_memLp_four n k.val).norm
  refine hf.mono (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (geometricWalkMaximum_nonneg w),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _), geometricWalkMaximum,
    Finset.sup'_le_iff]
  exact fun k hk => (Real.norm_eq_abs _).ge.trans
    (Finset.single_le_sum (fun j _ => norm_nonneg (geometricWalk w j.val)) hk)

private theorem fourth_from_crossing {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {M Z : Ω → ℝ}
    (hM : Measurable M) (hMn : ∀ w, 0 ≤ M w)
    (hZ : Measurable Z) (hZn : ∀ w, 0 ≤ Z w)
    (hZint : Integrable Z μ)
    (hcross : ∀ t : ℝ, 0 ≤ t →
      ENNReal.ofReal t * μ {w | t ≤ M w} ≤ ENNReal.ofReal (∫ w in {w | t ≤ M w}, Z w ∂μ)) :
    (∫⁻ w, ENNReal.ofReal (M w ^ 4) ∂μ) ≤
      ∫⁻ w, ENNReal.ofReal ((4 / 3 : ℝ) * (Z w * M w ^ 3)) ∂μ := by
  let ν := μ.withDensity (fun w => ENNReal.ofReal (Z w))
  have : IsFiniteMeasure ν :=
    isFiniteMeasure_withDensity (by
      rw [← ofReal_integral_eq_lintegral_ofReal hZint (Eventually.of_forall hZn)]
      exact ENNReal.ofReal_ne_top)
  have hc : Continuous (fun t : ℝ => 4 * t ^ 2) := by fun_prop
  have hc' : Continuous (fun t : ℝ => 4 * t ^ 3) := by fun_prop
  have hp (x : ℝ) : (∫ t in 0..x, (4 : ℝ) * t ^ 3) = x ^ 4 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  have hq (x : ℝ) : (∫ t in 0..x, (4 : ℝ) * t ^ 2) = 4 / 3 * x ^ 3 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  have e₁ := lintegral_comp_eq_lintegral_meas_le_mul_of_measurable_of_sigmaFinite μ hMn hM
    (g := fun t => 4 * t ^ 3) (fun t _ => hc'.intervalIntegrable 0 t) hc'.measurable
    (fun t ht => by positivity)
  have e₂ := lintegral_comp_eq_lintegral_meas_le_mul_of_measurable_of_sigmaFinite ν hMn hM
    (g := fun t => 4 * t ^ 2) (fun t _ => hc.intervalIntegrable 0 t) hc.measurable
    (fun _ _ => by positivity)
  simp_rw [hp] at e₁
  simp_rw [hq] at e₂
  rw [← show (∫⁻ w, ENNReal.ofReal ((4 / 3 : ℝ) * M w ^ 3) ∂ν) =
      (∫⁻ w, ENNReal.ofReal ((4 / 3 : ℝ) * (Z w * M w ^ 3)) ∂μ) by
    rw [lintegral_withDensity_eq_lintegral_mul μ hZ.ennreal_ofReal (by fun_prop)]
    apply lintegral_congr
    intro w
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hZn w)]
    congr 1
    ring, e₁, e₂]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have hE : MeasurableSet {w | t ≤ M w} := measurableSet_le measurable_const hM
  have hT := hcross t ht'.le
  rw [ofReal_integral_eq_lintegral_ofReal hZint.integrableOn (Eventually.of_forall hZn),
    ← withDensity_apply _ hE] at hT
  rw [show (4 : ℝ) * t ^ 3 = t * (4 * t ^ 2) by ring, ENNReal.ofReal_mul ht'.le]
  calc
    _ = (ENNReal.ofReal t * μ {w | t ≤ M w}) * ENNReal.ofReal (4 * t ^ 2) := by ac_rfl
    _ ≤ _ := mul_le_mul' hT le_rfl

private theorem walk_max_fourth_doob (n : ℕ) :
    Integrable (fun w => geometricWalkMaximum w ^ 4) (geometricSteps n) ∧
      (∫ w, geometricWalkMaximum w ^ 4 ∂geometricSteps n) ≤
        (4 / 3 : ℝ) ^ 4 * (∫ w, geometricWalk w n ^ 4 ∂geometricSteps n) := by
  let μ := geometricSteps n
  let M := geometricWalkMaximum (n := n)
  let Z (w : Fin n → ℕ) := |geometricWalk w n|
  have hM : Measurable M := measurable_of_countable _
  have hZ : Measurable Z := measurable_of_countable _
  have hMn (w : Fin n → ℕ) : 0 ≤ M w := geometricWalkMaximum_nonneg w
  have hZn (w : Fin n → ℕ) : 0 ≤ Z w := abs_nonneg _
  have h4M : MemLp M 4 μ := walkMaximum_memLp_four n
  have h4Z : MemLp Z 4 μ := by
    simpa only [Z, Real.norm_eq_abs] using (geometricWalk_memLp_four n n).norm
  have h3M : MemLp (fun w => M w ^ 3) (ENNReal.ofReal (4 / 3 : ℝ)) μ := by
    have h := h4M.norm_rpow_div (q := 3) (Or.inl (by norm_num)) (by norm_num)
    have he : (4 : ℝ≥0∞) / 3 = ENNReal.ofReal (4 / 3 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    have hpow (w : Fin n → ℕ) : ‖M w‖ ^ (3 : ℝ≥0∞).toReal = M w ^ (3 : ℕ) := by
      rw [Real.norm_of_nonneg (hMn w)]
      norm_num [Real.rpow_natCast]
    simpa only [he, hpow] using h
  have hZ1 (k : ℕ) : Integrable (fun w : Fin n → ℕ => |geometricWalk w k|) μ :=
    (geometricWalk_pow_integrable n k (by decide : 1 ≤ 4)).abs.congr
      (Eventually.of_forall fun w => congrArg abs (pow_one (geometricWalk w k)))
  have hcross (t : ℝ) (ht : 0 ≤ t) :
      ENNReal.ofReal t * μ {w | t ≤ M w} ≤ ENNReal.ofReal (∫ w in {w | t ≤ M w}, Z w ∂μ) := by
    let u : ℝ≥0 := ⟨t, ht⟩
    have hc : ConvexOn ℝ univ (abs : ℝ → ℝ) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
      change |a * x + b * y| ≤ a * |x| + b * |y|
      simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x) (b * y)
    have hh := geometricWalk_first_crossing hc continuous_abs hZ1 u
    rw [show (u : ℝ≥0∞) = ENNReal.ofReal t by exact (ENNReal.ofReal_coe_nnreal (p := u)).symm] at hh
    change ENNReal.ofReal t * geometricSteps n {w | ∃ k : Fin (n + 1), t ≤ |geometricWalk w k.val|}
      ≤
      ENNReal.ofReal (∫ w in {w | ∃ k : Fin (n + 1), t ≤ |geometricWalk w k.val|},
        |geometricWalk w n| ∂geometricSteps n) at hh
    simpa only [M, Z, le_geometricWalkMaximum_iff] using hh
  have hMi : Integrable (fun w => M w ^ 4) μ := by
    simpa only [Real.norm_of_nonneg (hMn _)] using h4M.integrable_norm_pow' (p := 4)
  have hconj : (4 : ℝ).HolderConjugate (4 / 3) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have : ENNReal.HolderConjugate 4 (ENNReal.ofReal (4 / 3)) := by
    simpa only [ENNReal.ofReal_ofNat] using hconj.ennrealOfReal
  have hPi : Integrable (fun w => Z w * M w ^ 3) μ := by
    exact h4Z.integrable_mul h3M
  have hL := fourth_from_crossing hM hMn hZ hZn (hZ1 n) hcross
  have hR : (∫ w, M w ^ 4 ∂μ) ≤ (4 / 3 : ℝ) * ∫ w, Z w * M w ^ 3 ∂μ := by
    have hprod (w : Fin n → ℕ) : 0 ≤ Z w * M w ^ 3 :=
      mul_nonneg (hZn w) (pow_nonneg (hMn w) _)
    rw [← ofReal_integral_eq_lintegral_ofReal hMi
      (Eventually.of_forall fun w => pow_nonneg (hMn w) _),
      ← ofReal_integral_eq_lintegral_ofReal (hPi.const_mul (4 / 3 : ℝ))
        (Eventually.of_forall fun w => mul_nonneg (by norm_num) (hprod w)),
      integral_const_mul] at hL
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by norm_num) (integral_nonneg hprod))).mp hL
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hconj (Eventually.of_forall hZn)
    (Eventually.of_forall fun w => pow_nonneg (hMn w) 3)
    (show MemLp Z (ENNReal.ofReal 4) μ by simpa using h4Z) h3M
  let X := ∫ w, M w ^ 4 ∂μ
  let Y := ∫ w, Z w ^ 4 ∂μ
  have hX : 0 ≤ X := integral_nonneg fun w => pow_nonneg (hMn w) _
  have hY : 0 ≤ Y := integral_nonneg fun w => pow_nonneg (hZn w) _
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x ^ (3 : ℕ)) ^ (4 / 3 : ℝ) = x ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast_mul hx, show ((3 : ℕ) : ℝ) * (4 / 3) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hbound : X ≤ (4 / 3 : ℝ) * (Y ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ)) := by
    calc
      X ≤ _ := hR
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        simp_rw [hpow _ (hMn _), show (4 : ℝ) = ((4 : ℕ) : ℝ) by rfl, Real.rpow_natCast] at hH
        convert hH using 1
        norm_num [X, Y]) (by norm_num)
  have hXY : X ≤ (4 / 3 : ℝ) ^ 4 * Y := by
    rcases hX.eq_or_lt with hzero | hx
    · rw [← hzero]
      positivity
    have hRpow (z p : ℝ) (hz : 0 ≤ z) :
        (z ^ p) ^ (4 : ℕ) = z ^ (p * 4) := by
      rw [← Real.rpow_mul_natCast hz]
      rfl
    have hh := pow_le_pow_left₀ hX hbound 4
    rw [mul_pow, mul_pow, hRpow _ _ hY, hRpow _ _ hX,
      show (1 / 4 : ℝ) * 4 = 1 by norm_num, show (3 / 4 : ℝ) * 4 = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_one, Real.rpow_natCast, ← mul_assoc, pow_succ] at hh
    exact (mul_le_mul_iff_left₀ (pow_pos hx 3)).mp (by simpa only [mul_comm] using hh)
  have hY' : Y = ∫ w, geometricWalk w n ^ 4 ∂geometricSteps n := by
    apply integral_congr_ae
    filter_upwards with w
    simp only [Z, show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs]
  exact ⟨hMi, hXY.trans_eq (congrArg _ hY')⟩

theorem geometricWalk_max_fourth :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      Integrable (fun w => geometricWalkMaximum w ^ 4) (geometricSteps n) ∧
      (∫ w, geometricWalkMaximum w ^ 4 ∂geometricSteps n) ≤ C * (n : ℝ) ^ 2 := by
  let K := ∫ j, centeredStep j ^ 4 ∂geometricStep
  have hK : 0 ≤ K := integral_nonneg fun _ => by positivity
  refine ⟨(4 / 3 : ℝ) ^ 4 * (K + 12), by positivity, fun n => ?_⟩
  obtain ⟨hi, h⟩ := walk_max_fourth_doob n
  refine ⟨hi, h.trans ?_⟩
  rw [geometricWalk_fourth_moment]
  change (4 / 3 : ℝ) ^ 4 * ((n : ℝ) * K + 12 * n * ((n : ℝ) - 1)) ≤ _
  rw [mul_assoc, mul_assoc ((4 / 3 : ℝ) ^ 4)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast (show n ≤ n ^ 2 by cases n <;> simp [pow_two])
  nlinarith [mul_le_mul_of_nonneg_left hn hK]

/-- Restricting to any injective choice of coordinates gives the corresponding product law.
An order-preserving embedding of a consecutive block therefore transports the maximum estimates. -/
theorem measurePreserving_geometric_window {n m : ℕ} (e : Fin m ↪ Fin n) :
    MeasurePreserving (fun w : Fin n → ℕ => fun k => w (e k)) (geometricSteps n)
      (geometricSteps m) := by
  refine ⟨measurable_of_countable _, ?_⟩
  let hp := measurePreserving_geometric_prefix n
  rw [← hp.map_eq, Measure.map_map (measurable_of_countable _) hp.measurable]
  change geometricSequence.map (fun w : ℕ → ℕ => fun k : Fin m => w (e k).val) = geometricSteps m
  rw [geometricSequence, geometricSteps, ← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => geometricStep)
    (Fin.val_injective.comp e.injective)

/-- The maximal tail bound on a block uses its length (m). -/
theorem geometricWindow_max_tail :
    ∃ c : ℝ, 0 < c ∧ ∀ {n m : ℕ} (e : Fin m ↪ Fin n) (u : ℝ), 0 ≤ u →
      geometricSteps n {w | u ≤ geometricWalkMaximum (fun k => w (e k))} ≤
        ENNReal.ofReal (2 * Real.exp (-c * min (u ^ 2 / (m + 1 : ℝ)) u)) := by
  obtain ⟨c, hc, h⟩ := geometricWalk_max_tail
  refine ⟨c, hc, ?_⟩
  intro n m e u hu
  have he := measurePreserving_geometric_window e
  have hm : MeasurableSet {w : Fin m → ℕ | u ≤ geometricWalkMaximum w} :=
    measurableSet_le measurable_const (measurable_of_countable _)
  change geometricSteps n ((fun w k => w (e k)) ⁻¹'
    {w | u ≤ geometricWalkMaximum w}) ≤ _
  rw [he.measure_preimage hm.nullMeasurableSet]
  exact h m u hu

/-- The fourth moment on a block is bounded by the square of its length. -/
theorem geometricWindow_max_fourth :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n m : ℕ} (e : Fin m ↪ Fin n),
      Integrable (fun w => geometricWalkMaximum (fun k => w (e k)) ^ 4) (geometricSteps n) ∧
      (∫ w, geometricWalkMaximum (fun k => w (e k)) ^ 4 ∂geometricSteps n) ≤ C * (m : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := geometricWalk_max_fourth
  refine ⟨C, hC, ?_⟩
  intro n m e
  obtain ⟨hi, hbound⟩ := h m
  have he := measurePreserving_geometric_window e
  refine ⟨he.integrable_comp_of_integrable hi, ?_⟩
  have hiMap := he.map_eq.symm ▸ hi
  rw [← integral_map he.measurable.aemeasurable hiMap.aestronglyMeasurable, he.map_eq]
  exact hbound

end KPZDirectedLandscape.KPZFixedPoint
