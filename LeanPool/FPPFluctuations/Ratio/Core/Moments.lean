/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Ratio.List
public import Mathlib.MeasureTheory.Constructions.Pi
import LeanPool.FPPFluctuations.Cells.Amp.Moment
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.Integration

/-! Exponential sums for the jump-square penalty and the simultaneous cell-error bound. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory FPPFluctuations.Arr
open scoped ENNReal

namespace FPPFluctuations.Ratio

/-- Labels recovered from successive integer jumps, starting at zero. -/
def ratioJumpLabels {n : ℕ} (d : Fin n → ℤ) (a : Fin (n + 1)) : ℤ :=
  ∑ i : Fin n, if i.val < a.val then d i else 0

private theorem ratioJumpLabels_sub {n : ℕ} (d : Fin n → ℤ) (i : Fin n) :
    ratioJumpLabels d i.succ - ratioJumpLabels d i.castSucc = d i := by
  classical
  rw [ratioJumpLabels, ratioJumpLabels, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ j : Fin n, if j = i then d j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [Fin.val_succ, Fin.val_castSucc]
      rcases lt_trichotomy j i with hj | rfl | hj
      · have hji : (j : ℕ) < (i : ℕ) := hj
        simp [hji, Nat.lt_succ_of_lt hji, ne_of_lt hj]
      · simp
      · have hji : (i : ℕ) < (j : ℕ) := hj
        simp [show ¬ (j : ℕ) < (i : ℕ) + 1 by omega, show ¬ (j : ℕ) < (i : ℕ) by omega,
          ne_of_gt hj]
    _ = _ := by simp

private theorem ratioJumpLabels_recovers {n : ℕ} (j : Fin (n + 1) → ℤ) (hj : j 0 = 0) :
    ratioJumpLabels (fun i => j i.succ - j i.castSucc) = j := by
  funext a
  induction a using Fin.induction with
  | zero => simp [ratioJumpLabels, hj]
  | succ i ih =>
    have h := ratioJumpLabels_sub (fun i => j i.succ - j i.castSucc) i
    rw [ih] at h
    exact sub_left_inj.mp h

/-- The exponentially weighted sum over all label lists that start at zero. -/
def ratioChainSum {n : ℕ} (θ B : ℝ) (f : RatioSteps n) : ℝ≥0∞ :=
  ∑' d : Fin n → ℤ, ∏ i : Fin n, ENNReal.ofReal (Real.exp
    (θ * (ratioError B f i (ratioJumpLabels d i.castSucc) (ratioJumpLabels d i.succ) -
      (d i : ℝ) ^ 2 / 8)))

private theorem measurable_ratioChainSum {n : ℕ} (θ B : ℝ) :
    Measurable (ratioChainSum (n := n) θ B) :=
  Measurable.tsum fun _ => Finset.measurable_fun_prod _ fun _ _ =>
    (((measurable_ratioError _ _ _ _).sub_const _).const_mul _).exp.ennreal_ofReal

private theorem exp_chain_le_ratioChainSum {n : ℕ} (θ B : ℝ) (f : RatioSteps n)
    (j : Fin (n + 1) → ℤ) (hj : j 0 = 0) :
    ENNReal.ofReal (Real.exp (θ * ((∑ i, ratioError B f i (j i.castSucc) (j i.succ)) -
      ratioEnergy j / 8))) ≤ ratioChainSum θ B f := by
  let d : Fin n → ℤ := fun i => j i.succ - j i.castSucc
  unfold ratioChainSum
  refine le_trans ?_ (le_tsum _ d)
  dsimp only [d]
  rw [ratioJumpLabels_recovers j hj, ← ENNReal.ofReal_prod_of_nonneg
    (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
  apply le_of_eq
  congr 2
  simp only [ratioEnergy, Int.cast_sub, Finset.sum_div]
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]

private theorem ratio_abs_int_le_sq (d : ℤ) : |(d : ℝ)| ≤ (d : ℝ) ^ 2 := by
  have hh : |d| ≤ d ^ 2 := by
    by_cases hd : d = 0
    · simp [hd]
    have hp : 0 < |d| := abs_pos.mpr hd
    have hnat : 0 ≤ |d| - 1 := by omega
    have hh := mul_nonneg (abs_nonneg d) hnat
    rw [← sq_abs d]
    nlinarith only [hh]
  exact_mod_cast hh

/-- The expected partition sum is at most an exponential in the number of steps. -/
theorem exists_ratioChainSum_bound (θ C₀ : ℝ) (hθ : 0 < θ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {n : ℕ} (B : ℝ) (μ : Fin n → Measure FieldMap)
      [∀ i, IsProbabilityMeasure (μ i)],
      (∀ i j k, ∫⁻ a, ENNReal.ofReal (Real.exp
        (θ * (ratioCellSup a (1 / (n : ℝ)) (Real.sqrt (B / n)) j k / B))) ∂μ i ≤
          ENNReal.ofReal C₀) →
      ∫⁻ f, ratioChainSum θ B f ∂Measure.pi μ ≤ ENNReal.ofReal (D ^ n) := by
  let G := fun d : ℤ => Real.exp (-(θ / 8) * |(d : ℝ)|)
  have hg : Summable G := Cells.amp_summable_jump_weight (by positivity)
  have hg₁ : 1 ≤ ∑' d, G d := by
    simpa [G] using hg.le_tsum (0 : ℤ) (fun d _ => (Real.exp_pos (-(θ / 8) * |(d : ℝ)|)).le)
  refine ⟨max 1 C₀ * (∑' d, G d), ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (le_max_left ..) hg₁
  intro n B μ _ hm
  let W := fun d : ℤ => ENNReal.ofReal (max 1 C₀ * G d)
  let A (d : Fin n → ℤ) (i : Fin n) (a : FieldMap) :=
    ENNReal.ofReal (Real.exp (θ *
      (ratioCellSup a (1 / (n : ℝ)) (Real.sqrt (B / n))
        (ratioJumpLabels d i.castSucc) (ratioJumpLabels d i.succ) / B - (d i : ℝ) ^ 2 / 8)))
  have hA (d) (i) : Measurable (A d i) :=
    ((((continuous_ratioCellSup _ _ _ _).div_const _).sub continuous_const).const_mul
      _).measurable.exp.ennreal_ofReal
  have hAi (d) (i) : ∫⁻ a, A d i a ∂μ i ≤ W (d i) := by
    have hp : ∀ a : FieldMap, A d i a ≤ ENNReal.ofReal (G (d i)) *
        ENNReal.ofReal (Real.exp (θ * (ratioCellSup a (1 / (n : ℝ)) (Real.sqrt (B / n))
          (ratioJumpLabels d i.castSucc) (ratioJumpLabels d i.succ) / B))) := by
      intro a
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have h := mul_le_mul_of_nonneg_left (ratio_abs_int_le_sq (d i)) hθ.le
      linarith only [h]
    refine (lintegral_mono hp).trans ?_
    rw [lintegral_const_mul _ (((continuous_ratioCellSup _ _ _ _).div_const _).const_mul
      _).measurable.exp.ennreal_ofReal]
    dsimp only [W]
    rw [mul_comm (max 1 C₀), ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_right ((hm i _ _).trans (ENNReal.ofReal_le_ofReal (le_max_right ..))) _
  change (∫⁻ f, ∑' d : Fin n → ℤ, ∏ i : Fin n, A d i (f i) ∂Measure.pi μ) ≤ _
  have hprod (d : Fin n → ℤ) : Measurable (fun f : RatioSteps n => ∏ i : Fin n, A d i (f i)) :=
    Finset.measurable_fun_prod _ fun i _ => (hA d i).comp (measurable_pi_apply i)
  calc
    _ = ∑' d : Fin n → ℤ, ∫⁻ f, ∏ i : Fin n, A d i (f i) ∂Measure.pi μ :=
      lintegral_tsum fun d => (hprod d).aemeasurable
    _ ≤ ∑' d : Fin n → ℤ, ∏ i, W (d i) := by
      apply tsum_le_tsum
      intro d
      dsimp only
      have hh := iIndepFun_pi (μ := μ) (fun i => (hA d i).aemeasurable)
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hh
        (fun i => (hA d i).comp (measurable_pi_apply i))]
      apply Finset.prod_le_prod
      intro i _
      rw [(measurePreserving_eval μ i).lintegral_comp (hA d i)]
      exact hAi d i
    _ = _ := by
      rw [Cells.amp_tsum_jump_prod, ← ENNReal.ofReal_tsum_of_nonneg
        (fun _ => by positivity) (hg.mul_left (max 1 C₀)), tsum_mul_left,
        ENNReal.ofReal_pow (by positivity)]

private def cellWeight (j : ℤ) : ℝ := ((1 + |(j : ℝ)|) ^ 2)⁻¹

private theorem summable_cellWeight : Summable cellWeight := by
  rw [summable_int_iff_summable_nat_and_neg]
  have h := (Real.summable_one_div_nat_add_rpow (1 : ℝ) (2 : ℝ)).mpr (by norm_num)
  constructor <;> simpa [cellWeight, Real.rpow_two, one_div, add_comm] using h

private def cellSum {n : ℕ} (θ B : ℝ) (f : RatioSteps n) : ℝ≥0∞ :=
  ∑' a : Fin n × ℤ × ℤ,
    ENNReal.ofReal (cellWeight a.2.1 * cellWeight a.2.2 / n) *
      ENNReal.ofReal (Real.exp (θ * ratioError B f a.1 a.2.1 a.2.2))

private theorem measurable_cellSum {n : ℕ} (θ B : ℝ) :
    Measurable (cellSum (n := n) θ B) :=
  Measurable.tsum fun _ => ((measurable_ratioError _ _ _ _).const_mul
    _).exp.ennreal_ofReal.const_mul _

private theorem tsum_cellWeights {n : ℕ} (hn : 0 < n) :
    (∑' a : Fin n × ℤ × ℤ, ENNReal.ofReal (cellWeight a.2.1 * cellWeight a.2.2 / n)) =
      ENNReal.ofReal ((∑' j, cellWeight j) ^ 2) := by
  let W := fun j : ℤ => ENNReal.ofReal (cellWeight j)
  let N := ENNReal.ofReal (1 / (n : ℝ))
  have hW (j : ℤ) : 0 ≤ cellWeight j := by unfold cellWeight; positivity
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have he (j k : ℤ) : ENNReal.ofReal (cellWeight j * cellWeight k / n) = N * (W j * W k) := by
    dsimp only [N, W]
    rw [← ENNReal.ofReal_mul (hW _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  simp only [he]
  rw [tsum_prod']
  change (∑' _ : Fin n, ∑' a : ℤ × ℤ, N * (W a.1 * W a.2)) = _
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.tsum_mul_left, ← mul_assoc]
  have hN : (n : ℝ≥0∞) * N = 1 := by
    dsimp only [N]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn'.le,
      mul_one_div_cancel hn'.ne', ENNReal.ofReal_one]
  rw [hN, one_mul, tsum_prod']
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right, ← pow_two, ← ENNReal.ofReal_tsum_of_nonneg hW summable_cellWeight,
    ← ENNReal.ofReal_pow (tsum_nonneg hW)]

private theorem lintegral_cellSum_le {n : ℕ} (hn : 0 < n) (θ C₀ B : ℝ)
    (μ : Fin n → Measure FieldMap) [∀ i, IsProbabilityMeasure (μ i)]
    (hm : ∀ i j k, ∫⁻ a, ENNReal.ofReal (Real.exp
      (θ * (ratioCellSup a (1 / (n : ℝ)) (Real.sqrt (B / n)) j k / B))) ∂μ i ≤
        ENNReal.ofReal C₀) :
    ∫⁻ f, cellSum θ B f ∂Measure.pi μ ≤
      ENNReal.ofReal (max 1 C₀ * (∑' j, cellWeight j) ^ 2) := by
  let W (a : Fin n × ℤ × ℤ) := ENNReal.ofReal (cellWeight a.2.1 * cellWeight a.2.2 / n)
  let E (j k : ℤ) (a : FieldMap) := ENNReal.ofReal (Real.exp
    (θ * (ratioCellSup a (1 / (n : ℝ)) (Real.sqrt (B / n)) j k / B)))
  have hE (j k) : Measurable (E j k) :=
    (((continuous_ratioCellSup _ _ _ _).div_const _).const_mul _).measurable.exp.ennreal_ofReal
  change (∫⁻ f, ∑' a : Fin n × ℤ × ℤ, W a * E a.2.1 a.2.2 (f a.1) ∂Measure.pi μ) ≤ _
  have hTerm (a : Fin n × ℤ × ℤ) : Measurable (fun f : RatioSteps n => E a.2.1 a.2.2 (f a.1)) :=
    (hE a.2.1 a.2.2).comp (measurable_pi_apply a.1)
  calc
    _ = ∑' a : Fin n × ℤ × ℤ, ∫⁻ f, W a * E a.2.1 a.2.2 (f a.1) ∂Measure.pi μ :=
      lintegral_tsum fun a => ((hTerm a).const_mul (W a)).aemeasurable
    _ ≤ ∑' a, W a * ENNReal.ofReal (max 1 C₀) := by
      apply tsum_le_tsum
      intro a
      dsimp only
      rw [lintegral_const_mul _ (hTerm a),
        (measurePreserving_eval μ a.1).lintegral_comp (hE a.2.1 a.2.2)]
      exact mul_le_mul_right ((hm a.1 _ _).trans (ENNReal.ofReal_le_ofReal (le_max_right ..))) _
    _ = _ := by
      rw [ENNReal.tsum_mul_right]
      change (∑' a : Fin n × ℤ × ℤ, ENNReal.ofReal (cellWeight a.2.1 * cellWeight a.2.2 / n)) *
        ENNReal.ofReal (max 1 C₀) = _
      rw [tsum_cellWeights hn, mul_comm, ← ENNReal.ofReal_mul (by positivity)]

/-- A common integrable control for the jump sum and the cellwise exponential envelope. -/
theorem exists_ratioControls (θ C₀ : ℝ) (hθ : 0 < θ) :
    ∃ D H : ℝ, 1 ≤ D ∧ 0 < H ∧ ∀ {n : ℕ}, 0 < n → ∀ (B : ℝ)
      (μ : Fin n → Measure FieldMap) [∀ i, IsProbabilityMeasure (μ i)],
      (∀ i j k, ∫⁻ a, ENNReal.ofReal (Real.exp
        (θ * (ratioCellSup a (1 / (n : ℝ)) (Real.sqrt (B / n)) j k / B))) ∂μ i ≤
          ENNReal.ofReal C₀) →
      ∃ K : RatioSteps n → ℝ, Integrable K (Measure.pi μ) ∧
        (∫ f, K f ∂Measure.pi μ) ≤ H ∧
        ∀ᵐ f ∂Measure.pi μ, 1 ≤ K f ∧
          (∀ j : Fin (n + 1) → ℤ, j 0 = 0 →
            (∑ i, ratioError B f i (j i.castSucc) (j i.succ)) - ratioEnergy j / 8 ≤
              (n * Real.log D + Real.log (K f)) / θ) ∧
          ∀ i j k, θ * ratioError B f i j k ≤
            Real.log (K f) + Real.log n + 2 * Real.log (1 + |(j : ℝ)|) +
              2 * Real.log (1 + |(k : ℝ)|) := by
  obtain ⟨D, hD, hchain⟩ := exists_ratioChainSum_bound θ C₀ hθ
  let H : ℝ := 2 + max 1 C₀ * (∑' j, cellWeight j) ^ 2
  refine ⟨D, H, hD, by dsimp [H]; positivity, ?_⟩
  intro n hn B μ _ hm
  let P := Measure.pi μ
  let b := ENNReal.ofReal (D ^ n)
  have hb₀ : b ≠ 0 := by
    exact (ENNReal.ofReal_pos.mpr (pow_pos (zero_lt_one.trans_le hD) _)).ne'
  have hbT : b ≠ ∞ := ENNReal.ofReal_ne_top
  let U (f : RatioSteps n) := 1 + b⁻¹ * ratioChainSum θ B f + cellSum θ B f
  have hU : Measurable U := (((measurable_ratioChainSum θ B).const_mul _).const_add _).add
    (measurable_cellSum θ B)
  have hUi : ∫⁻ f, U f ∂P ≤ ENNReal.ofReal H := by
    unfold U
    rw [lintegral_add_right _ (measurable_cellSum θ B),
      lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ (measurable_ratioChainSum θ B)]
    have hbnd := mul_le_mul_right (hchain B μ hm) b⁻¹
    change b⁻¹ * (∫⁻ f, ratioChainSum θ B f ∂P) ≤ b⁻¹ * b at hbnd
    rw [ENNReal.inv_mul_cancel hb₀ hbT] at hbnd
    have hc := lintegral_cellSum_le hn θ C₀ B μ hm
    refine (add_le_add (add_le_add_right hbnd 1) hc).trans_eq ?_
    dsimp [H]
    rw [ENNReal.ofReal_add (by norm_num) (by positivity)]
    norm_num
  have hUt := ae_lt_top hU (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hUi)
  let K (f : RatioSteps n) := (U f).toReal
  have hK₀ (f) : 0 ≤ K f := ENNReal.toReal_nonneg
  have hKrep : ∀ᵐ f ∂P, ENNReal.ofReal (K f) = U f :=
    hUt.mono fun _ hf => ENNReal.ofReal_toReal hf.ne
  have hKim : Integrable K P := by
    refine ⟨hU.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hK₀),
      lintegral_congr_ae hKrep]
    exact lt_of_le_of_lt hUi ENNReal.ofReal_lt_top
  refine ⟨K, hKim, ?_, ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hK₀) hKim.1,
      lintegral_congr_ae hKrep]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hUi).trans_eq
      (ENNReal.toReal_ofReal (by dsimp [H]; positivity))
  filter_upwards [hKrep] with f hf
  have hK₁ : 1 ≤ K f := by
    apply (ENNReal.ofReal_le_ofReal_iff (hK₀ f)).mp
    rw [ENNReal.ofReal_one, hf]
    exact le_self_add.trans le_self_add
  have hKp : 0 < K f := zero_lt_one.trans_le hK₁
  refine ⟨hK₁, ?_, ?_⟩
  · intro j hj
    have hc : ratioChainSum θ B f ≤ b * U f := by
      have hh := mul_le_mul_right (show b⁻¹ * ratioChainSum θ B f ≤ U f from
        le_add_right (le_add_left le_rfl)) b
      rwa [← mul_assoc, ENNReal.mul_inv_cancel hb₀ hbT, one_mul] at hh
    have hh := (exp_chain_le_ratioChainSum θ B f j hj).trans hc
    rw [← hf, ← ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hD) _)] at hh
    have he := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (hK₀ f))).mp hh
    apply (le_div_iff₀ hθ).mpr
    have he' := (Real.le_log_iff_exp_le (mul_pos (by positivity) hKp)).mpr he
    rw [Real.log_mul (by positivity) hKp.ne', Real.log_pow] at he'
    simpa only [mul_comm θ] using he'
  · intro i j k
    let a : Fin n × ℤ × ℤ := (i, j, k)
    have hterm : ENNReal.ofReal (cellWeight j * cellWeight k / n) *
        ENNReal.ofReal (Real.exp (θ * ratioError B f i j k)) ≤ U f :=
      (show _ ≤ cellSum θ B f from le_tsum (f := fun a : Fin n × ℤ × ℤ =>
        ENNReal.ofReal (cellWeight a.2.1 * cellWeight a.2.2 / n) *
          ENNReal.ofReal (Real.exp (θ * ratioError B f a.1 a.2.1 a.2.2))) a).trans
        (le_add_left le_rfl)
    rw [← hf, ← ENNReal.ofReal_mul (by unfold cellWeight; positivity)] at hterm
    have hl := (ENNReal.ofReal_le_ofReal_iff (hK₀ f)).mp hterm
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hw (j : ℤ) : 0 < cellWeight j := by unfold cellWeight; positivity
    have hp : 0 < cellWeight j * cellWeight k / (n : ℝ) := div_pos (mul_pos (hw j) (hw k)) hn'
    have hh := Real.log_le_log (mul_pos hp (Real.exp_pos _)) hl
    rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div (mul_pos (hw j) (hw k)).ne' hn'.ne',
      Real.log_mul (hw j).ne' (hw k).ne'] at hh
    simp only [cellWeight, Real.log_inv, Real.log_pow, Nat.cast_ofNat] at hh
    linarith only [hh]

end FPPFluctuations.Ratio
