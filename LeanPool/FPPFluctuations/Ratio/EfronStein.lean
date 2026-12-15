/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Ratio.List
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Ratio.Core.Minimizer
import LeanPool.FPPFluctuations.Ratio.Core.Moments
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.EfronStein.Finite

/-! Efron–Stein for the crossing minimum on the product law of the step fields. -/

public section

noncomputable section

open MeasureTheory ProbabilityTheory FPPFluctuations.Arr IsotropicVariance.Infra.EfronStein
open scoped ENNReal

namespace FPPFluctuations.Ratio

private theorem abs_ratioValue_le {n : ℕ} (hn : 0 < n) {B A : ℝ} (hB : 0 < B)
    (f : RatioSteps n) (hchain : ∀ j : Fin (n + 1) → ℤ, j 0 = 0 →
      (∑ i, ratioError B f i (j i.castSucc) (j i.succ)) - ratioEnergy j / 8 ≤ A) :
    |ratioValue f| ≤ B * (n / 2 + A) := by
  obtain ⟨hj, ⟨z, hz, he⟩, hmin⟩ := ratioBestList_spec hn hB f hchain
  have hh := ratioCost_lower_of_chain hn hB f _ z (fun a => hz.1 a (Set.mem_univ _))
    (hchain _ hj)
  rw [he] at hh
  have hlo := (le_div_iff₀ hB).mp hh
  have hhi := hmin 0 ⟨rfl, rfl⟩
  have hr := ratioCost_zero_le hB f
  have ha := hchain 0 rfl
  simp only [Pi.zero_apply, ratioEnergy, sub_self, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, zero_div, sub_zero] at ha
  have hh' := (div_le_iff₀ hB).mp (hr.trans ha)
  exact abs_le.mpr ⟨by nlinarith only [hlo, mul_nonneg (ratioEnergy_nonneg
      (ratioBestList (Real.sqrt (B / n)) f)) hB.le],
    by nlinarith only [hhi, hh', mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hB.le]⟩

private theorem log_sq_le_twice {K : ℝ} (hK : 1 ≤ K) : Real.log K ^ 2 ≤ 2 * K := by
  have hh := Real.quadratic_le_exp_of_nonneg (Real.log_nonneg hK)
  rw [Real.exp_log (zero_lt_one.trans_le hK)] at hh
  linarith only [hh, Real.log_nonneg hK]

private theorem ratioValue_increment {n : ℕ} (hn : 0 < n) {B A A' : ℝ} (hB : 0 < B)
    {f g : RatioSteps n} (i : Fin n) (hfg : ∀ k, k ≠ i → g k = f k)
    (hf : ∀ j : Fin (n + 1) → ℤ, j 0 = 0 →
      (∑ k, ratioError B f k (j k.castSucc) (j k.succ)) - ratioEnergy j / 8 ≤ A)
    (hg : ∀ j : Fin (n + 1) → ℤ, j 0 = 0 →
      (∑ k, ratioError B g k (j k.castSucc) (j k.succ)) - ratioEnergy j / 8 ≤ A') :
    let j := ratioBestList (Real.sqrt (B / n)) f
    ratioValue g - ratioValue f ≤ B * (ratioError B f i (j i.castSucc) (j i.succ) +
      ratioError B g i (j i.castSucc) (j i.succ)) ∧ ratioEnergy j ≤ 8 * (n / 2 + 2 * A) := by
  dsimp only
  let j := ratioBestList (Real.sqrt (B / n)) f
  obtain ⟨hj, ⟨z, hz, he⟩, hmin⟩ := ratioBestList_spec hn hB f hf
  obtain ⟨_, _, hmin'⟩ := ratioBestList_spec hn hB g hg
  have hz' (a) : z a ∈ ratioCell (Real.sqrt (B / n)) (j a) := hz.1 a (Set.mem_univ a)
  refine ⟨?_, ratioEnergy_le_of_cost_le_zero hn hB f j z hz'
    (he.trans_le (hmin 0 ⟨rfl, rfl⟩)) hf hj⟩
  refine (sub_le_sub_right (hmin' z hz.2) _).trans ?_
  rw [← he, ratioCost, ratioCost, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i (fun k _ hk => by rw [hfg k hk, sub_self])
      (fun hh => (hh (Finset.mem_univ _)).elim)]
  let x := z i.castSucc
  let y := z i.succ
  let t := kin (1 / (n : ℝ)) x y
  have hf' := abs_sub_kin_le_ratioCellSup (f i) (1 / (n : ℝ)) (hz' i.castSucc) (hz' i.succ)
  have hg' := abs_sub_kin_le_ratioCellSup (g i) (1 / (n : ℝ)) (hz' i.castSucc) (hz' i.succ)
  change |f i (x, y) - t| ≤ _ at hf'
  change |g i (x, y) - t| ≤ _ at hg'
  rw [mul_add]
  simp only [ratioError, mul_div_cancel₀ _ hB.ne']
  change g i (x, y) - f i (x, y) ≤ _
  linarith only [(neg_abs_le (f i (x, y) - t)).trans' (neg_le_neg hf'),
    (le_abs_self (g i (x, y) - t)).trans hg']

private theorem log_label_le {n : ℕ} (hn : 0 < n) {θ D K : ℝ} (hθ : 0 < θ)
    (hD : 1 ≤ D) (hK : 1 ≤ K) (j : Fin (n + 1) → ℤ) (hj : j 0 = 0)
    (hP : ratioEnergy j ≤ 8 * (n / 2 + 2 * ((n * Real.log D + Real.log K) / θ))) (a : Fin (n + 1)) :
    Real.log (1 + |(j a : ℝ)|) ≤
      Real.log (1 + (4 + 16 * (Real.log D + 1) / θ)) +
        2 * Real.log (2 + n) + Real.log K := by
  let M := 4 + 16 * (Real.log D + 1) / θ
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hD' := Real.log_nonneg hD
  have hK' := Real.log_nonneg hK
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hlog := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hK)
  have hbound : ratioEnergy j ≤ M * n * K := by
    refine hP.trans ?_
    apply (le_of_mul_le_mul_right ?_ hθ)
    have h₁ : (n : ℝ) * Real.log D ≤ n * Real.log D * K :=
      le_mul_of_one_le_right (by positivity) hK
    have h₂ : (n : ℝ) ≤ n * K := le_mul_of_one_le_right (by positivity) hK
    have h₃ : K ≤ n * K := le_mul_of_one_le_left (by positivity) hn'
    have h₄ := mul_le_mul_of_nonneg_left h₂ hθ.le
    dsimp [M]
    field_simp
    nlinarith only [h₁, h₃, h₄, hlog]
  have hna : (a.val : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp a.isLt
  have hlabel := (abs_label_le_ratioEnergy j hj a).trans
    ((mul_le_mul_of_nonneg_right hna (ratioEnergy_nonneg j)).trans
      (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg n)))
  have hb : 1 + |(j a : ℝ)| ≤ (1 + M) * (2 + (n : ℝ)) ^ 2 * K := by
    have hN : (n : ℝ) ^ 2 ≤ (2 + n) ^ 2 := by gcongr; linarith
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hM)
      (zero_le_one.trans hK)
    have h₂ : 1 ≤ (2 + (n : ℝ)) ^ 2 * K := by
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (show (1 : ℝ) ≤ 2 + n by linarith)) hK
    nlinarith only [hlabel, h₁, h₂]
  have hh := Real.log_le_log (by positivity) hb
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at hh
  exact hh

private theorem increment_sq_of_controls {n : ℕ} (hn : 0 < n) {θ D B K L : ℝ}
    (hθ : 0 < θ) (hD : 1 ≤ D) (hB : 0 < B) (hK : 1 ≤ K) (hL : 1 ≤ L)
    {f g : RatioSteps n} (i : Fin n) (hfg : ∀ k, k ≠ i → g k = f k)
    (hf : ∀ j : Fin (n + 1) → ℤ, j 0 = 0 →
      (∑ k, ratioError B f k (j k.castSucc) (j k.succ)) - ratioEnergy j / 8 ≤
        (n * Real.log D + Real.log K) / θ)
    (hg : ∀ j : Fin (n + 1) → ℤ, j 0 = 0 →
      (∑ k, ratioError B g k (j k.castSucc) (j k.succ)) - ratioEnergy j / 8 ≤
        (n * Real.log D + Real.log L) / θ)
    (hfc : ∀ j k, θ * ratioError B f i j k ≤ Real.log K + Real.log n +
      2 * Real.log (1 + |(j : ℝ)|) + 2 * Real.log (1 + |(k : ℝ)|))
    (hgc : ∀ j k, θ * ratioError B g i j k ≤ Real.log L + Real.log n +
      2 * Real.log (1 + |(j : ℝ)|) + 2 * Real.log (1 + |(k : ℝ)|)) :
    (ratioValue f - ratioValue g) ^ 2 ≤
      6 * (18 + (8 * Real.log (1 + (4 + 16 * (Real.log D + 1) / θ)) + 9) /
        Real.log 2) ^ 2 / θ ^ 2 * Real.log (2 + n) ^ 2 * B ^ 2 * (1 + K + L) := by
  let M := 4 + 16 * (Real.log D + 1) / θ
  let C := 18 + (8 * Real.log (1 + M) + 9) / Real.log 2
  let N := Real.log (2 + (n : ℝ))
  have hD' := Real.log_nonneg hD
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hM' : 0 ≤ Real.log (1 + M) := Real.log_nonneg (by linarith)
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN : Real.log 2 ≤ N :=
    Real.log_le_log (by norm_num) (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have hN' : 0 < N := hlog₂.trans_le hN
  have hNn : Real.log n ≤ N := Real.log_le_log (by exact_mod_cast hn) (by linarith)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC' : 18 * N + 8 * Real.log (1 + M) + 9 ≤ C * N := by
    have hh := mul_le_mul_of_nonneg_right hN
      (show 0 ≤ (8 * Real.log (1 + M) + 9) / Real.log 2 by positivity)
    dsimp [C]
    have he : Real.log 2 * ((8 * Real.log (1 + M) + 9) / Real.log 2) =
        8 * Real.log (1 + M) + 9 := by field_simp
    nlinarith only [hh, he]
  have hbound {f g : RatioSteps n} {K L : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L)
      (hfg : ∀ k, k ≠ i → g k = f k)
      (hf : ∀ j : Fin (n + 1) → ℤ, j 0 = 0 →
        (∑ k, ratioError B f k (j k.castSucc) (j k.succ)) - ratioEnergy j / 8 ≤
          (n * Real.log D + Real.log K) / θ)
      (hg : ∀ j : Fin (n + 1) → ℤ, j 0 = 0 →
        (∑ k, ratioError B g k (j k.castSucc) (j k.succ)) - ratioEnergy j / 8 ≤
          (n * Real.log D + Real.log L) / θ)
      (hfc : ∀ j k, θ * ratioError B f i j k ≤ Real.log K + Real.log n +
        2 * Real.log (1 + |(j : ℝ)|) + 2 * Real.log (1 + |(k : ℝ)|))
      (hgc : ∀ j k, θ * ratioError B g i j k ≤ Real.log L + Real.log n +
        2 * Real.log (1 + |(j : ℝ)|) + 2 * Real.log (1 + |(k : ℝ)|)) :
      ratioValue g - ratioValue f ≤ B * (C * N * (1 + Real.log K + Real.log L) / θ) := by
    let j := ratioBestList (Real.sqrt (B / n)) f
    have hj : j 0 = 0 := (ratioBestList_spec hn hB f hf).1
    obtain ⟨hinc, hP⟩ := ratioValue_increment hn hB i hfg hf hg
    refine hinc.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ hθ).mpr ?_) hB.le)
    have h₁ := log_label_le hn hθ hD hK j hj hP i.castSucc
    have h₂ := log_label_le hn hθ hD hK j hj hP i.succ
    have h₃ := hfc (j i.castSucc) (j i.succ)
    have h₄ := hgc (j i.castSucc) (j i.succ)
    have hKt := Real.log_nonneg hK
    have hLt := Real.log_nonneg hL
    have h₅ := mul_le_mul_of_nonneg_right hC' (show 0 ≤ 1 + Real.log K + Real.log L by positivity)
    have h₆ := mul_nonneg (show 0 ≤ Real.log K + Real.log L by positivity)
      (show 0 ≤ 18 * N + 8 * Real.log (1 + M) by positivity)
    change _ ≤ C * N * (1 + Real.log K + Real.log L)
    nlinarith only [h₁, h₂, h₃, h₄, h₅, h₆, hNn, hLt]
  let R := B * (C * N * (1 + Real.log K + Real.log L) / θ)
  have hf' := hbound hK hL hfg hf hg hfc hgc
  have hg' := hbound hL hK (fun k hk => (hfg k hk).symm) hg hf hgc hfc
  have hR : |ratioValue f - ratioValue g| ≤ R := by
    apply abs_le.mpr
    constructor
    · dsimp [R]; linarith only [hf']
    · simpa only [add_right_comm (1 : ℝ)] using hg'
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hR 2
  rw [sq_abs] at hsq
  refine hsq.trans ?_
  have hlogs : (1 + Real.log K + Real.log L) ^ 2 ≤ 6 * (1 + K + L) := by
    nlinarith only [log_sq_le_twice hK, log_sq_le_twice hL,
      sq_nonneg (Real.log K - Real.log L), sq_nonneg (1 - Real.log K),
      sq_nonneg (1 - Real.log L)]
  calc
    R ^ 2 = (C ^ 2 / θ ^ 2 * N ^ 2 * B ^ 2) * (1 + Real.log K + Real.log L) ^ 2 := by
      dsimp [R]
      ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hlogs
        (show 0 ≤ C ^ 2 / θ ^ 2 * N ^ 2 * B ^ 2 by positivity)
      convert hh using 1
      dsimp [C, N, M]
      ring

private theorem ratioValue_memLp {n : ℕ} (hn : 0 < n) {θ D B : ℝ} (hθ : 0 < θ)
    (hD : 1 ≤ D) (hB : 0 < B) (P : Measure (RatioSteps n)) [IsProbabilityMeasure P]
    (K : RatioSteps n → ℝ) (hKi : Integrable K P)
    (hK : ∀ᵐ f ∂P, 1 ≤ K f ∧ ∀ j : Fin (n + 1) → ℤ, j 0 = 0 →
      (∑ i, ratioError B f i (j i.castSucc) (j i.succ)) - ratioEnergy j / 8 ≤
        (n * Real.log D + Real.log (K f)) / θ) :
    MemLp ratioValue 2 P := by
  let a := (n : ℝ) / 2 + n * Real.log D / θ
  have ha : 0 ≤ a := by
    have := Real.log_nonneg hD
    dsimp [a]
    positivity
  rw [memLp_two_iff_integrable_sq measurable_ratioValue.aestronglyMeasurable]
  have hi : Integrable (fun f => B ^ 2 * (2 * a ^ 2 + (4 / θ ^ 2) * K f)) P :=
    ((integrable_const _).add (hKi.const_mul _)).const_mul _
  refine hi.mono' (measurable_ratioValue.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hK] with f hf
  have hlog := Real.log_nonneg hf.1
  have hb := abs_ratioValue_le hn hB f hf.2
  have hb' : |ratioValue f| ≤ B * (a + Real.log (K f) / θ) := by
    simpa only [a, add_div, add_assoc] using hb
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hb' 2
  rw [sq_abs] at hsq
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine hsq.trans ?_
  have hq : (Real.log (K f) / θ) ^ 2 ≤ 2 * K f / θ ^ 2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (log_sq_le_twice hf.1) (sq_nonneg _)
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have he : 4 / θ ^ 2 * K f = 2 * (2 * K f / θ ^ 2) := by ring
  rw [he]
  nlinarith only [hq, sq_nonneg (a - Real.log (K f) / θ)]

private theorem integral_resample_le {n : ℕ} (hn : 0 < n) {θ D B H : ℝ}
    (hθ : 0 < θ) (hD : 1 ≤ D) (hB : 0 < B)
    (μ : Fin n → Measure FieldMap) [∀ i, IsProbabilityMeasure (μ i)]
    (K : RatioSteps n → ℝ) (hKi : Integrable K (Measure.pi μ))
    (hI : (∫ f, K f ∂Measure.pi μ) ≤ H) (hF : MemLp ratioValue 2 (Measure.pi μ))
    (hK : ∀ᵐ f ∂Measure.pi μ, 1 ≤ K f ∧
      (∀ j : Fin (n + 1) → ℤ, j 0 = 0 →
        (∑ k, ratioError B f k (j k.castSucc) (j k.succ)) - ratioEnergy j / 8 ≤
          (n * Real.log D + Real.log (K f)) / θ) ∧
      ∀ i j k, θ * ratioError B f i j k ≤
        Real.log (K f) + Real.log n + 2 * Real.log (1 + |(j : ℝ)|) +
          2 * Real.log (1 + |(k : ℝ)|))
    (i : Fin n) :
    (∫ f, ∫ y, (ratioValue f - ratioValue (Function.update f i y)) ^ 2 ∂μ i ∂Measure.pi μ) ≤
      6 * (18 + (8 * Real.log (1 + (4 + 16 * (Real.log D + 1) / θ)) + 9) /
        Real.log 2) ^ 2 / θ ^ 2 * Real.log (2 + n) ^ 2 * B ^ 2 * (1 + 2 * H) := by
  let P := Measure.pi μ
  let P' := P.prod (μ i)
  let Z := fun z : RatioSteps n × FieldMap => Function.update z.1 i z.2
  let c := 6 * (18 + (8 * Real.log (1 + (4 + 16 * (Real.log D + 1) / θ)) + 9) /
    Real.log 2) ^ 2 / θ ^ 2 * Real.log (2 + n) ^ 2 * B ^ 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hm₁ : MeasurePreserving (Prod.fst : RatioSteps n × FieldMap → RatioSteps n) P' P :=
    measurePreserving_fst
  have hm₂ : MeasurePreserving Z P' P := measurePreserving_update_fin μ i
  have h₁ : Integrable (fun z : RatioSteps n × FieldMap => K z.1) P' :=
    hm₁.integrable_comp_of_integrable hKi
  have h₂ : Integrable (fun z => K (Z z)) P' := hm₂.integrable_comp_of_integrable hKi
  have hi := (memLp_resampleDiff_fin μ hF i).integrable_sq
  rw [← integral_prod _ hi]
  have hcmp : ∀ᵐ z ∂P', (ratioValue z.1 - ratioValue (Z z)) ^ 2 ≤
      c * (1 + K z.1 + K (Z z)) := by
    filter_upwards [hm₁.quasiMeasurePreserving.ae hK, hm₂.quasiMeasurePreserving.ae hK] with z hf hg
    exact increment_sq_of_controls hn hθ hD hB hf.1 hg.1 i
      (fun k hk => Function.update_of_ne hk _ _) hf.2.1 hg.2.1 (hf.2.2 i) (hg.2.2 i)
  refine (integral_mono_ae hi (((integrable_const _).add h₁).add h₂ |>.const_mul c) hcmp).trans ?_
  change (∫ z : RatioSteps n × FieldMap, c * (1 + K z.1 + K (Z z)) ∂P') ≤ c * (1 + 2 * H)
  have he₁ : (∫ z : RatioSteps n × FieldMap, K z.1 ∂P') = ∫ f, K f ∂P := by
    rw [← integral_map hm₁.aemeasurable (by simpa only [hm₁.map_eq] using hKi.1), hm₁.map_eq]
  have he₂ : (∫ z, K (Z z) ∂P') = ∫ f, K f ∂P := by
    rw [← integral_map hm₂.aemeasurable (by simpa only [hm₂.map_eq] using hKi.1), hm₂.map_eq]
  rw [integral_const_mul, integral_add (f := fun z => 1 + K z.1) ((integrable_const _).add h₁) h₂,
    integral_add (integrable_const _) h₁, integral_const, probReal_univ, one_smul, he₁, he₂]
  exact mul_le_mul_of_nonneg_left (by linarith only [hI]) hc

/-- Variance of the crossing infimum on the independent product of the step laws. -/
theorem variance_ratioValue_le (θ C₀ : ℝ) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 0 < n → ∀ {B : ℝ}, 0 < B →
      ∀ (μ : Fin n → Measure FieldMap) [∀ i, IsProbabilityMeasure (μ i)],
      (∀ i j k, ∫⁻ a, ENNReal.ofReal (Real.exp
        (θ * (ratioCellSup a (1 / (n : ℝ)) (Real.sqrt (B / n)) j k / B))) ∂μ i ≤
          ENNReal.ofReal C₀) →
      variance (ratioValue (n := n)) (Measure.pi μ) ≤
        C * n * Real.log (2 + n) ^ 2 * B ^ 2 := by
  obtain ⟨D, H, hD, hH, hc⟩ := exists_ratioControls θ C₀ hθ
  let T := 18 + (8 * Real.log (1 + (4 + 16 * (Real.log D + 1) / θ)) + 9) / Real.log 2
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD' := Real.log_nonneg hD
  have hT : 0 < T := by
    have h : 0 ≤ Real.log (1 + (4 + 16 * (Real.log D + 1) / θ)) :=
      Real.log_nonneg (by apply le_add_of_nonneg_right; positivity)
    dsimp [T]
    positivity
  refine ⟨6 * T ^ 2 / θ ^ 2 * (1 + 2 * H), by positivity, ?_⟩
  intro n hn B hB μ _ hm
  obtain ⟨K, hKi, hI, hK⟩ := hc hn B μ hm
  have hF := ratioValue_memLp hn hθ hD hB (Measure.pi μ) K hKi
    (hK.mono fun _ h => ⟨h.1, h.2.1⟩)
  rw [variance_eq_sub hF]
  refine (efronStein_fin n (fun _ => FieldMap) μ ratioValue measurable_ratioValue hF).trans ?_
  let c := 6 * T ^ 2 / θ ^ 2 * Real.log (2 + n) ^ 2 * B ^ 2 * (1 + 2 * H)
  have hh (i : Fin n) :
      (∫ f, ∫ y, (ratioValue f - ratioValue (Function.update f i y)) ^ 2 ∂μ i ∂Measure.pi μ) ≤ c :=
    integral_resample_le hn hθ hD hB μ K hKi hI hF hK i
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hh i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  refine (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans ?_
  have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hc₀ : 0 ≤ c := by dsimp [c]; positivity
  calc
    (1 / 2 : ℝ) * (n * c) ≤ 1 * (n * c) :=
      mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hn' hc₀)
    _ = _ := by dsimp [c]; ring

end FPPFluctuations.Ratio
