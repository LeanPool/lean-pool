/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Exp.Defs
public import LeanPool.FPPFluctuations.Ratio.Core.Cells
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Arr.Abstract.Integral
import LeanPool.FPPFluctuations.Arr.Composable
import LeanPool.FPPFluctuations.Ratio.Core
import LeanPool.FPPFluctuations.Ratio.Iterate
import LeanPool.FPPFluctuations.Record.Basic
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Induction.Tools

/-!
# The fixed-ratio bound and envelope growth

We assemble the limit-field proof of Proposition `ratio` in `paper/growth.tex`,
lines 324–353. When the ratio of envelopes tends to zero, the axial
corrections vanish in the limit. The marginal law and composition then give
zero variance for the unit field at the origin.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter ProbabilityTheory
open FPPFluctuations.Arr FPPFluctuations.Exp FPPFluctuations.Record FPPFluctuations.Strip
open scoped ENNReal Topology

namespace FPPFluctuations.Ratio

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem fixed_envelope_pos (X : Setting.{u} 1) {s : ℝ} (hs : 1 ≤ s) :
    0 < envelope X s :=
  (Real.rpow_pos_of_pos (zero_lt_one.trans_le hs) _).trans_le (trialScale_envelope X hs).2.1

private theorem fixed_envelope_mono (X : Setting.{u} 1) {s t : ℝ}
    (hs : 1 ≤ s) (hst : s ≤ t) : envelope X s ≤ envelope X t :=
  (le_mul_of_one_le_left (fixed_envelope_pos X hs).le
    (Real.one_le_rpow ((one_le_div (zero_lt_one.trans_le hs)).mpr hst)
      (by norm_num [rhoExp]))).trans (rpow_mul_envelope_le X hs hst)

private def fixedPartition (n : ℕ) (i : Fin (n + 1)) : ℚ := (i.val : ℚ) / n

private theorem fixedPartition_strictMono {n : ℕ} (hn : 0 < n) :
    StrictMono (fixedPartition n) := fun i j hij =>
  div_lt_div_of_pos_right (by exact_mod_cast hij) (by exact_mod_cast hn)

private theorem fixedPartition_step {n : ℕ} (hn : 0 < n) (i : Fin n) :
    pair (fixedPartition n i.castSucc) (fixedPartition n i.succ)
      (fixedPartition_strictMono hn i.castSucc_lt_succ) = stepPair n hn i := by
  apply Subtype.ext
  simp only [pair, stepPair, fixedPartition, Fin.val_castSucc, Fin.val_succ,
    Nat.cast_add, Nat.cast_one]

private theorem fixed_stepPair_dur {n : ℕ} (_hn : 0 < n) (i : Fin n) :
    (stepPair n _hn i).dur = 1 / (n : ℚ) := by
  change ((i : ℚ) + 1) / n - (i : ℚ) / n = _
  rw [← sub_div, add_sub_cancel_left]

private theorem fixed_continuous_eval (p : TimePair) (z : ℝ × ℝ) :
    Continuous (fun ζ : FieldArray => ζ p z) :=
  (continuous_eval_const z).comp (continuous_apply p)

private theorem fixed_prelim_axial (X : Setting.{u} 1) (L A : ℝ) (r : ℚ) (hr : 0 < r)
    (ω : X.Ω) :
    prelimField X L A ω (pair 0 r hr) (0, 0) =
      (X.TRV ((r : ℝ) * L) ω - (r : ℝ) * L) / A := by
  have haxis (t : ℝ) : pt t 0 = t • (e₁ : Pt 1) := by
    simp [pt, Pt.mk, e₁, ← WithLp.toLp_smul]
  have hzero : pt 0 0 = 0 := (haxis 0).trans (zero_smul _ _)
  change prelimReal X L A ω (↑(0 : ℚ)) (↑r) (0, 0) = _
  simp only [prelimReal, Rat.cast_zero, zero_mul, sub_zero, hzero, haxis, Setting.TRV]

private theorem fixed_lintegral_abs_TRV_le (X : Setting.{u} 1) {d s A : ℝ}
    (hd : 1 ≤ d) (hds : d ≤ s) (hA : 0 < A) :
    ∫⁻ ω, ENNReal.ofReal (|X.TRV d ω - d| / A) ∂X.P ≤
      ENNReal.ofReal (4 * (envelope X s / A)) := by
  let S : Set ℝ := {b | 0 < b ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp (|X.TRV d ω - d| / b)) ∂X.P ≤ 2}
  have hS : S.Nonempty := by
    obtain ⟨D, hD, hbound⟩ := Proofs.Induction.abs_TRV_sub_le X
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hDd : 0 < D * d := mul_pos hD (zero_lt_one.trans_le hd)
    have hb : 0 < D * d / Real.log 2 := div_pos hDd hlog
    have hm := Proofs.Induction.isOs_one_of_le
      (Proofs.Induction.aemeasurable_abs_TRV_sub X d) hb (ae_of_all _ fun ω => by
        rw [div_mul_cancel₀ _ hlog.ne']
        exact hbound d (zero_le_one.trans hd) ω)
    exact ⟨_, hb, by simpa only [Real.rpow_one, max_eq_left (abs_nonneg (_ : ℝ))] using hm.2⟩
  have hs := fixed_envelope_pos X (hd.trans hds)
  have hq : sInf S < 2 * envelope X s :=
    ((qScale_le_envelope X hd).trans (fixed_envelope_mono X hd hds)).trans_lt (by linarith)
  obtain ⟨b, hb, hbs⟩ := exists_lt_of_csInf_lt hS hq
  have hb₀ : 0 < b := hb.1
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (b / A) *
        ENNReal.ofReal (Real.exp (|X.TRV d ω - d| / b)) ∂X.P := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [← ENNReal.ofReal_mul (div_nonneg hb₀.le hA.le)]
      apply ENNReal.ofReal_le_ofReal
      have hexp (t : ℝ) : t ≤ Real.exp t :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp t)
      calc
        _ = (b / A) * (|X.TRV d ω - d| / b) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hexp _) (div_nonneg hb₀.le hA.le)
    _ ≤ ENNReal.ofReal (b / A) * 2 := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right hb.2 _
    _ ≤ _ := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (div_nonneg hb₀.le hA.le)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (2 * envelope X s / A) * 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hbs.le hA.le) (by norm_num)
        _ = _ := by ring

private theorem fixed_ae_axial_eq_zero (X : Setting.{u} 1) {L s : ℕ → ℝ} {a : ℝ}
    {μ : ProbabilityMeasure FieldArray} (hL : IsRecordSeq X L)
    (ha : Tendsto (fun k => s k / L k) atTop (𝓝 a))
    (hB : Tendsto (fun k => envelope X (s k) / envelope X (L k)) atTop (𝓝 0))
    (hμ : IsArrLimit X L μ) (r : ℚ) (hr : 0 < r) (hra : (r : ℝ) < a) :
    ∀ᵐ ζ ∂(μ : Measure FieldArray), ζ (pair 0 r hr) (0, 0) = 0 := by
  let f (ζ : FieldArray) := |ζ (pair 0 r hr) (0, 0)|
  have hf : Continuous f := (fixed_continuous_eval _ _).abs
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
  have hlarge : ∀ᶠ k in atTop, 1 ≤ (r : ℝ) * L k :=
    (hL.2.const_mul_atTop hr₀).eventually_ge_atTop 1
  have hshort : ∀ᶠ k in atTop, (r : ℝ) * L k ≤ s k :=
    (ha.eventually_const_lt hra).mono fun k hk =>
      ((lt_div_iff₀ (zero_lt_one.trans_le (hL.1 k).1)).mp hk).le
  have hbound : ∀ᶠ k in atTop,
      ∫⁻ ζ, ENNReal.ofReal (f ζ) ∂(prelimLaw X (L k) (envelope X (L k)) : Measure FieldArray) ≤
        ENNReal.ofReal (4 * (envelope X (s k) / envelope X (L k))) := by
    filter_upwards [hlarge, hshort] with k hd hds
    change ∫⁻ ζ, ENNReal.ofReal (f ζ) ∂X.P.map (prelimField X (L k) (envelope X (L k))) ≤ _
    rw [lintegral_map' hf.measurable.ennreal_ofReal.aemeasurable (aemeasurable_prelimField X _ _)]
    simpa only [f, fixed_prelim_axial, abs_div,
      abs_of_pos (fixed_envelope_pos X (hL.1 k).1)] using
      fixed_lintegral_abs_TRV_le X hd hds (fixed_envelope_pos X (hL.1 k).1)
  have hzero : ∫⁻ ζ, ENNReal.ofReal (f ζ) ∂(μ : Measure FieldArray) = 0 := by
    apply nonpos_iff_eq_zero.mp
    have ht : Tendsto (fun k => 4 * (envelope X (s k) / envelope X (L k))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hB.const_mul 4
    refine ENNReal.le_of_forall_pos_le_add ?_
    intro ε hε _
    rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
    exact lintegral_le_of_tendsto hμ hf (fun _ => abs_nonneg _) <|
      hbound.mp ((ht.eventually_lt_const (show (0 : ℝ) < ε from hε)).mono fun k hk h =>
        h.trans (ENNReal.ofReal_le_ofReal hk.le))
  filter_upwards [(lintegral_eq_zero_iff hf.measurable.ennreal_ofReal).mp hzero] with ζ hz
  exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hz) (abs_nonneg _))

private theorem fixed_variance_zero_of_kin {μ : Measure FieldArray} {n : ℕ} (hn : 0 < n)
    (hcomp : ∀ᵐ ζ ∂μ, IsComposable ζ)
    (hkin : ∀ᵐ ζ ∂μ, ∀ i : Fin n, ∀ x y : ℝ,
      ζ (stepPair n hn i) (x, y) = kin (stepPair n hn i).dur x y) :
    variance (fun ζ : FieldArray => ζ unitPair (0, 0)) μ = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    have hlast : pair (fixedPartition (n + 1) 0) (fixedPartition (n + 1) (Fin.last (n + 1)))
        (fixedPartition_strictMono hn Fin.last_pos) = unitPair := by
      apply Subtype.ext
      have hnq : ((n + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
      simp only [pair, unitPair, fixedPartition, Fin.val_zero, Nat.cast_zero, zero_div,
        Fin.val_last, div_self hnq]
    have hunit : (fun ζ : FieldArray => ζ unitPair (0, 0)) =ᵐ[μ] 0 := by
      filter_upwards [hcomp, hkin] with ζ hc hk
      obtain ⟨hle, z, _, _, heq⟩ :=
        hc.iter n (fixedPartition (n + 1)) (fixedPartition_strictMono hn) 0 0
      simp only [hlast, fixedPartition_step hn, hk] at hle heq
      change ζ unitPair (0, 0) = 0
      apply le_antisymm
      · simpa only [kin, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div,
          Finset.sum_const_zero] using hle (fun _ => 0) rfl rfl
      · rw [heq]
        exact Finset.sum_nonneg fun i _ =>
          div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
            (by exact_mod_cast (stepPair _ hn i).dur_pos.le))
    rw [variance_congr hunit, variance_zero]

private theorem fixed_scale_sq_bound {a B : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    (⌈4 / a⌉₊ : ℝ) * Real.log (2 + ⌈4 / a⌉₊) ^ 2 * B ^ 2 ≤
      45 * (B * a ^ (-(1 / 2 : ℝ)) * Real.log (2 / a)) ^ 2 := by
  have hinv : 1 ≤ 1 / a := (le_div_iff₀ ha).mpr (by simpa only [one_mul] using ha₁)
  have hn : (⌈4 / a⌉₊ : ℝ) ≤ 5 / a := by
    have hc := (Nat.ceil_lt_add_one (div_nonneg four_pos.le ha.le)).le
    linarith only [hc, hinv, show (4 : ℝ) / a + 1 / a = 5 / a by ring]
  have ht : 2 + (⌈4 / a⌉₊ : ℝ) ≤ (2 / a) ^ 3 := by
    calc
      _ ≤ 8 / a := by
        linarith only [hn, hinv, show (5 : ℝ) / a + 3 * (1 / a) = 8 / a by ring]
      _ = 8 * (1 / a) := by ring
      _ ≤ 8 * (1 / a) ^ 3 :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ hinv (by decide : (3 : ℕ) ≠ 0)) (by norm_num)
      _ = _ := by ring
  have hlog : Real.log (2 + (⌈4 / a⌉₊ : ℝ)) ≤ 3 * Real.log (2 / a) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) ht
  have hlog₀ : 0 ≤ Real.log (2 + (⌈4 / a⌉₊ : ℝ)) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) ⌈4 / a⌉₊])
  have hpow : (a ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / a := by
    rw [pow_two, ← Real.rpow_add ha, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, one_div]
  calc
    _ ≤ (5 / a) * (3 * Real.log (2 / a)) ^ 2 * B ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hn (pow_le_pow_left₀ hlog₀ hlog _) (sq_nonneg _) (by positivity))
        (sq_nonneg _)
    _ = _ := by simp only [mul_pow, hpow]; ring

variable (m M : ℝ)

variable (hcell : ∃ θ₀ C₀ : ℝ, 0 < θ₀ ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L s : ℕ → ℝ) (a B : ℝ) (ha : 0 < a)
    (μ : ProbabilityMeasure FieldArray), IsRecordSeq X L → (∀ k, 1 ≤ s k ∧ s k ≤ L k) →
      Tendsto (fun k => s k / L k) atTop (𝓝 a) → a ≤ 1 →
      Tendsto (fun k => envelope X (s k) / envelope X (L k)) atTop (𝓝 B) → 0 < B →
      IsArrLimit X L μ →
      ∀ (i : Fin ⌈4 / a⌉₊) (j k : ℤ), ∫⁻ ζ, ENNReal.ofReal (Real.exp (θ₀ *
        cellSup ζ (stepPair ⌈4 / a⌉₊ (Nat.ceil_pos.mpr (div_pos four_pos ha)) i)
          (Real.sqrt (B / ⌈4 / a⌉₊)) j k / B)) ∂(μ : Measure FieldArray) ≤ ENNReal.ofReal C₀)

variable (hind : ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {L : ℕ → ℝ} (_ : IsRecordSeq X L)
    {μ : ProbabilityMeasure FieldArray} (_ : IsArrLimit X L μ) (n : ℕ) (t : Fin (n + 1) → ℚ)
    (ht : StrictMono t),
    iIndepFun (fun (i : Fin n) (ζ : FieldArray) =>
      ζ (pair (t i.castSucc) (t i.succ) (ht i.castSucc_lt_succ))) (μ : Measure FieldArray))

variable (hcomp : ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {L : ℕ → ℝ} (_ : IsRecordSeq X L)
    {μ : ProbabilityMeasure FieldArray} (_ : IsArrLimit X L μ),
    ∀ᵐ ζ ∂(μ : Measure FieldArray), IsComposable ζ)

variable (hmarg : ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {L : ℕ → ℝ} (_ : IsRecordSeq X L)
    {μ : ProbabilityMeasure FieldArray} (_ : IsArrLimit X L μ) (p : TimePair) (x y : ℝ),
    (μ : Measure FieldArray).map (fun ζ => ζ p (x, y) - kin p.dur x y) =
      (μ : Measure FieldArray).map (fun ζ => ζ (pair 0 p.dur p.dur_pos) (0, 0)))

include hcell hind hcomp hmarg

/-- The variance upper bound of l.344, using the limit cell estimate and the limit-array laws. -/
theorem variance_le_of_isArrLimit_ratio_of_cells_and_arrLimit : ∃ C : ℝ, 0 < C ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L s : ℕ → ℝ) (a B : ℝ)
    (μ : ProbabilityMeasure FieldArray), IsRecordSeq X L → (∀ k, 1 ≤ s k ∧ s k ≤ L k) →
      Tendsto (fun k => s k / L k) atTop (𝓝 a) → 0 < a → a ≤ 1 →
      Tendsto (fun k => envelope X (s k) / envelope X (L k)) atTop (𝓝 B) → IsArrLimit X L μ →
        variance (fun ζ : FieldArray => ζ unitPair (0, 0)) (μ : Measure FieldArray) ≤
          C * (⌈4 / a⌉₊ : ℝ) * Real.log (2 + ⌈4 / a⌉₊) ^ 2 * B ^ 2 := by
  obtain ⟨θ₀, C₀, hθ₀, hc⟩ := hcell
  obtain ⟨C, hC, hvar⟩ := variance_le_of_stepProps θ₀ C₀ hθ₀
  refine ⟨C, hC, ?_⟩
  intro X hnorm hm hρ L s a B μ hL hs ha ha₀ ha₁ hB hμ
  let n := ⌈4 / a⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (div_pos four_pos ha₀)
  have hcμ := hcomp X hnorm hm hρ hL hμ
  have hB₀ : 0 ≤ B := ge_of_tendsto' hB fun k =>
    div_nonneg (fixed_envelope_pos X (hs k).1).le (fixed_envelope_pos X (hL.1 k).1).le
  rcases hB₀.eq_or_lt with rfl | hBpos
  · let r : ℚ := 1 / n
    have hr : 0 < r := one_div_pos.mpr (by exact_mod_cast hn)
    have hra : (r : ℝ) < a := by
      have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
      have hceil : 4 / a ≤ (n : ℝ) := Nat.le_ceil _
      have hmul := (div_le_iff₀ ha₀).mp hceil
      have hcast : (r : ℝ) = 1 / (n : ℝ) := by simp [r]
      rw [hcast, div_lt_iff₀ hn₀]
      linarith only [hmul, mul_comm (n : ℝ) a]
    have hax := fixed_ae_axial_eq_zero X hL ha hB hμ r hr hra
    have hpoint (i : Fin n) (x y : ℝ) : ∀ᵐ ζ ∂(μ : Measure FieldArray),
        ζ (stepPair n hn i) (x, y) = kin (stepPair n hn i).dur x y := by
      let p := stepPair n hn i
      have hp : p.dur = r := fixed_stepPair_dur hn i
      have hdiff : Measurable (fun ζ : FieldArray => ζ p (x, y) - kin p.dur x y) :=
        ((fixed_continuous_eval p (x, y)).sub continuous_const).measurable
      have hs₀ : MeasurableSet {z : ℝ | z = 0} := measurableSet_singleton 0
      have haz := (ae_map_iff (fixed_continuous_eval (pair 0 r hr) (0, 0)).measurable.aemeasurable
        hs₀).mpr hax
      have hmap := hmarg X hnorm hm hρ hL hμ p x y
      have hpair : pair 0 p.dur p.dur_pos = pair 0 r hr :=
        Subtype.ext (congrArg (fun v : ℚ => ((0 : ℚ), v)) hp)
      rw [hpair] at hmap
      rw [← hmap] at haz
      exact ((ae_map_iff hdiff.aemeasurable hs₀).mp haz).mono fun ζ hζ => sub_eq_zero.mp hζ
    have hkin : ∀ᵐ ζ ∂(μ : Measure FieldArray), ∀ i : Fin n, ∀ x y : ℝ,
        ζ (stepPair n hn i) (x, y) = kin (stepPair n hn i).dur x y := by
      have hrat : ∀ᵐ ζ ∂(μ : Measure FieldArray), ∀ i : Fin n, ∀ z : ℚ × ℚ,
          ζ (stepPair n hn i) ((z.1 : ℝ), (z.2 : ℝ)) =
            kin (stepPair n hn i).dur z.1 z.2 :=
        ae_all_iff.mpr fun i => ae_all_iff.mpr fun z => hpoint i z.1 z.2
      filter_upwards [hrat] with ζ hz i x y
      have hdense : DenseRange (Prod.map (Rat.cast : ℚ → ℝ) (Rat.cast : ℚ → ℝ)) :=
        Rat.denseRange_cast.prodMap Rat.denseRange_cast
      have hk : Continuous (fun z : ℝ × ℝ => kin (stepPair n hn i).dur z.1 z.2) := by
        unfold kin
        fun_prop
      exact congrFun (hdense.equalizer (ζ (stepPair n hn i)).continuous hk (funext (hz i))) (x, y)
    rw [fixed_variance_zero_of_kin hn hcμ hkin]
    simp
  · have hi := hind X hnorm hm hρ hL hμ n (fixedPartition n) (fixedPartition_strictMono hn)
    simp only [fixedPartition_step hn] at hi
    exact hvar (μ : Measure FieldArray) n hn B hBpos hi hcμ
      (hc X hnorm hm hρ L s a B ha₀ μ hL hs ha ha₁ hB hBpos hμ)

variable (hexists : ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L : ℕ → ℝ) (_hL : IsRecordSeq X L),
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : ProbabilityMeasure FieldArray, IsArrLimit X (L ∘ φ) μ)

variable (hlower : ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M),
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (L : ℕ → ℝ) (μ : ProbabilityMeasure FieldArray), IsRecordSeq X L →
      IsArrLimit X L μ →
        c₁ ≤ variance (fun ζ : FieldArray => ζ unitPair (0, 0)) (μ : Measure FieldArray))

include hexists hlower

/-- The fixed-ratio inequality (l.324–328), using subsequential convergence and the variance
lower bound of Lemma `negative`, together with the inputs to the variance upper bound. -/
theorem fixed_ratio_of_cells_and_arrLimit_and_variance (X : Setting.{u} 1)
    (hnorm : X.IsNormalized) (hm : 0 < m) (hρ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L s : ℕ → ℝ) (a B : ℝ), IsRecordSeq X L → (∀ k, 1 ≤ s k ∧ s k ≤ L k) →
      Tendsto (fun k => s k / L k) atTop (𝓝 a) → 0 < a → a ≤ 1 →
      Tendsto (fun k => envelope X (s k) / envelope X (L k)) atTop (𝓝 B) →
        1 ≤ C * B * a ^ (-(1 / 2 : ℝ)) * Real.log (2 / a) := by
  obtain ⟨C, hC, hupper⟩ :=
    variance_le_of_isArrLimit_ratio_of_cells_and_arrLimit m M hcell hind hcomp hmarg
  obtain ⟨c₁, hc₁, hlow⟩ := hlower X hnorm hm hρ
  let K := Real.sqrt (45 * C / c₁)
  have hK : 0 < K := Real.sqrt_pos_of_pos (by positivity)
  have hKsq : K ^ 2 = 45 * C / c₁ := Real.sq_sqrt (by positivity)
  refine ⟨K, hK, ?_⟩
  intro L s a B hL hs ha ha₀ ha₁ hB
  obtain ⟨φ, hφ, μ, hμ⟩ := hexists X hnorm hm hρ L hL
  have hrec := hL.comp hφ
  have hvar := (hlow (L ∘ φ) μ hrec hμ).trans
    (hupper X hnorm hm hρ (L ∘ φ) (s ∘ φ) a B μ hrec (fun k => hs (φ k))
      (ha.comp hφ.tendsto_atTop) ha₀ ha₁ (hB.comp hφ.tendsto_atTop) hμ)
  have hscaled := hvar.trans (by
    simpa only [← mul_assoc] using
      mul_le_mul_of_nonneg_left (fixed_scale_sq_bound (B := B) ha₀ ha₁) hC.le)
  have hB₀ : 0 ≤ B := ge_of_tendsto' hB fun k =>
    div_nonneg (fixed_envelope_pos X (hs k).1).le (fixed_envelope_pos X (hL.1 k).1).le
  have hlog : 0 ≤ Real.log (2 / a) :=
    Real.log_nonneg ((one_le_div ha₀).mpr (ha₁.trans (by norm_num)))
  have hsquare : 1 ≤ (K * B * a ^ (-(1 / 2 : ℝ)) * Real.log (2 / a)) ^ 2 := by
    rw [show K * B * a ^ (-(1 / 2 : ℝ)) * Real.log (2 / a) =
      K * (B * a ^ (-(1 / 2 : ℝ)) * Real.log (2 / a)) by ring, mul_pow, hKsq, div_mul_eq_mul_div]
    exact (one_le_div hc₁).mpr (by simpa only [mul_comm (45 : ℝ) C] using hscaled)
  simpa only [Real.sqrt_one, Real.sqrt_sq (by positivity : 0 ≤
    K * B * a ^ (-(1 / 2 : ℝ)) * Real.log (2 / a))] using Real.sqrt_le_sqrt hsquare

/-- The upper growth bound of Proposition `ratio` (l.348–353), using the inputs to (fixed). -/
theorem envelope_growth_of_cells_and_arrLimit_and_variance (X : Setting.{u} 1)
    (hnorm : X.IsNormalized) (hm : 0 < m) (hρ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) :
    ∃ C : ℝ, 0 < C ∧ EnvelopeGrowth X C :=
  envelope_growth_of_fixed m M X hnorm hm hρ
    (fixed_ratio_of_cells_and_arrLimit_and_variance m M hcell hind hcomp hmarg hexists hlower X
    hnorm hm hρ)

end FPPFluctuations.Ratio
