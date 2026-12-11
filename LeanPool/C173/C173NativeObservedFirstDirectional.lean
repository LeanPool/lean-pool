/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173ObservedStrongFirst
public import LeanPool.C173.C173NativeMixedScoreGrowth
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # First strong native observed root derivative on the physical graph chart -/
@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators

namespace C173.Call47
open Pathwise RootDensity Call46
open Call45 (stiffnessShiftSize)

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}

omit [Fintype ι] in
private theorem measurable_state_interval {H : ℝ} (hH : 0 ≤ H)
    {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    Measurable (fun p : StatePath ι H ↦ ∫ t in 0..H, f (extendPath hH p t)) := by
  have hproj : Continuous (projIcc 0 H hH) := continuous_projIcc
  have hj : Continuous (fun z : StatePath ι H × ℝ ↦ f (extendPath hH z.1 z.2)) :=
    hf.comp (continuous_eval.comp (continuous_fst.prodMk (hproj.comp continuous_snd)))
  have hm := hj.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 H))
  simpa only [intervalIntegral.integral_of_le hH] using hm.measurable

private theorem measurable_linearScore {H : ℝ} (hH : 0 ≤ H)
    (K₀ K D : ι → ι → ℝ) (T u du : ℝ) :
    Measurable (fun p : StatePath ι H ↦
      mixedActionLinearScore K₀ K D T u du H (extendPath hH p)) := by
  have hW : Continuous (quarticPotential (fun _ : ι ↦ du) 0 D) := by
    unfold quarticPotential
    fun_prop
  have he (t : ℝ) : Continuous (fun p : StatePath ι H ↦ extendPath hH p t) :=
    continuous_eval_const (projIcc 0 H hH t)
  have hMass : Continuous (radiusSq : (ι → ℝ) → ℝ) := by unfold radiusSq; fun_prop
  have hProd : Continuous (fun x : ι → ℝ ↦ ∑ i, mixedDirectionalForce D du x i *
      (quarticForce K₀ 0 0 x i + extraForce K₀ K u x i)) := by
    unfold mixedDirectionalForce quarticForce extraForce Call33.deltaForce
    fun_prop
  exact (((((hW.comp (he 0)).measurable.add (hW.comp (he H)).measurable).neg.div_const
      (2 * T)).add measurable_const).add ((measurable_state_interval hH hMass).const_mul (3
        * du/2))).sub
      ((measurable_state_interval hH hProd).div_const (2 * T))

private theorem measurable_quadraticScore {H : ℝ} (hH : 0 ≤ H)
    (D : ι → ι → ℝ) (T du : ℝ) :
    Measurable (fun p : StatePath ι H ↦
      mixedActionQuadraticScore D T du H (extendPath hH p)) := by
  have h : Continuous (fun x : ι → ℝ ↦ ∑ i, (mixedDirectionalForce D du x i) ^ 2) := by
    unfold mixedDirectionalForce
    fun_prop
  exact (measurable_state_interval hH h).neg.div_const (4 * T)

private theorem physicalEnergyPower_nonneg (H : ℝ≥0) (n : ℕ) (p : StatePath ι H) :
    0 ≤ physicalEnergyPower H n p := by
  have hr (v : ι → ℝ) : 0 ≤ radiusSq v := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  unfold physicalEnergyPower
  exact add_nonneg (add_nonneg (pow_nonneg (hr _) _) (pow_nonneg (hr _) _))
    (intervalIntegral.integral_nonneg H.coe_nonneg (fun _ _ ↦ pow_nonneg (hr _) _))

/-- The first relative strong derivative of the literal B5 observed root,
on a compact affine segment of the native graph parameter chart. Only
physical box bounds and the explicit harmonic clock margin are hypotheses.
The parameter root is assigned a dummy zero outside the physical segment. -/
theorem native_graph_observed_first_directional_root [DecidableEq ι] [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj]
    {α κ T a k u da dk du amin U ρmax : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (hmin : 0 < amin) (hU : 0 ≤ U) (hρmax : 0 ≤ ρmax)
    {H : ℝ≥0} (hH : 0 < H) {s : Set ℝ} (hcs : Convex ℝ s) (hsk : IsCompact s)
    {τ : ℝ} (hτ : τ ∈ s)
    (hBox : ∀ t ∈ s, amin ≤ a + t * da ∧ 0 ≤ k + t * dk ∧ 0 ≤ u + t * du ∧ u + t * du ≤ U)
    (hNear : ∀ t ∈ s, stiffnessShiftSize (harmonicGraphMatrix G α κ)
      (harmonicGraphMatrix G (a + t * da) (k + t * dk)) ≤ ρmax)
    (_hB5 : ρmax < α / 4)
    (hMoment : 2 * (((ρmax + 2 * absEntries (harmonicGraphMatrix G α κ) * ρmax + ρmax ^
      2) / (4 * T)) *
      ((H : ℝ) + 2)) < α / (2 * T))
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) :
    let K₀ := harmonicGraphMatrix G α κ
    let K := harmonicGraphMatrix G a k
    let V := harmonicGraphMatrix G da dk
    let R (t : ℝ) (p : StatePath ι H) :=
      mixedFullStatePathDensityReal H.coe_nonneg K₀ (affineStiffness K V t) T (u + t * du) p
    let Z (t : ℝ) := gibbsNormalizer (fun _ ↦ u + t * du) 0 (affineStiffness K V t) T
    let Z' (t : ℝ) := ∫ x, (-quarticPotential (fun _ ↦ du) 0 V x/T) *
      gibbsWeight (fun _ ↦ u + t * du) 0 (affineStiffness K V t) T x
    let D (t : ℝ) (p : StatePath ι H) := R t p *
      (mixedActionLinearScore K₀ K V T u du H (extendPath H.coe_nonneg p) +
        2 * t * mixedActionQuadraticScore V T du H (extendPath H.coe_nonneg p)-Z' t/Z t)
    let μ := P.map (path.stateSegment H)
    let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    let ν := μ.map obs
    let η := condDistrib id obs μ
    let root (t : ℝ) (y : C(Horizon H, ℝ)) : ℝ := by
      classical
      exact if t ∈ s then √(∫ p, R t p ∂η y) else 0
    let deriv (y : C(Horizon H, ℝ)) :=
      (∫ p, D τ p ∂η y)/(2*√(∫ p, R τ p ∂η y))
    ∃ (hr : ∀ t, MemLp (root t) 2 ν) (hd : MemLp deriv 2 ν),
      HasDerivWithinAt (fun t ↦ (hr t).toLp (root t)) (hd.toLp deriv) s τ := by
  classical
  let K₀ := harmonicGraphMatrix G α κ
  let K := harmonicGraphMatrix G a k
  let V := harmonicGraphMatrix G da dk
  let μ := P.map (path.stateSegment H)
  let R (t : ℝ) (p : StatePath ι H) :=
    mixedFullStatePathDensityReal H.coe_nonneg K₀ (affineStiffness K V t) T (u + t * du) p
  let Z (t : ℝ) := gibbsNormalizer (fun _ ↦ u + t * du) 0 (affineStiffness K V t) T
  let Z' (t : ℝ) := ∫ x, (-quarticPotential (fun _ ↦ du) 0 V x/T) *
    gibbsWeight (fun _ ↦ u + t * du) 0 (affineStiffness K V t) T x
  let L (p : StatePath ι H) := mixedActionLinearScore K₀ K V T u du H (extendPath H.coe_nonneg p)
  let B (p : StatePath ι H) := mixedActionQuadraticScore V T du H (extendPath H.coe_nonneg p)
  let S (t : ℝ) (p : StatePath ι H) := L p + 2 * t * B p-Z' t/Z t
  let D (t : ℝ) (p : StatePath ι H) := R t p * S t p
  have hEnt (A : ι → ι → ℝ) : 0 ≤ absEntries A := sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _
    ↦ abs_nonneg _))
  have hk₀ : 0 ≤ absEntries K₀ := hEnt K₀
  have hCo : ∀ t ∈ s, ∀ x, amin/2 * radiusSq x ≤
      quarticPotential (fun _ ↦ u + t * du) 0 (affineStiffness K V t) x := by
    intro t ht x
    obtain ⟨ha, hk, hu, _⟩ := hBox t ht
    have hr : 0 ≤ radiusSq x := sum_nonneg (fun _ _ ↦ sq_nonneg _)
    have hp := (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha (by norm_num)) hr).trans
      (harmonicGraphMatrix_coercive G _ hk x)
    have ht0 : 0 ≤ ∑ i, (u + t * du) * (x i) ^ 4 := sum_nonneg (fun _ _ ↦ by positivity)
    rw [harmonicGraphMatrix_affine]
    simp only [quarticPotential, Pi.zero_apply, zero_mul, sum_const_zero, zero_div,
      add_zero] at hp ⊢
    linarith only [hp, ht0]
  obtain ⟨z, hz, cZ, hcZ, hZ⟩ := native_affine_partition_compact_bounds K V hT
    (by positivity : 0 < amin/2) hcs hsk ⟨τ, hτ⟩ hCo
  let Z₀ := gibbsNormalizer 0 0 K₀ T
  have hZ₀ : 0 < Z₀ := by
    have h := native_graph_affine_partition_pos_and_derivative G hT hα
      (convex_singleton (0 : ℝ)) (mem_singleton 0)
      (a := α) (k := κ) (u := 0) (da := 0) (dk := 0) (du := 0)
      (fun _ _ ↦ by simpa only [mul_zero, add_zero] using ⟨le_rfl, hκ, le_rfl⟩)
    change 0 < gibbsNormalizer (fun _ : ι ↦ (0 : ℝ)) 0 (harmonicGraphMatrix G α κ) T
    simpa only [zero_mul, add_zero] using h.1
  obtain ⟨tMax, htMax, hMax⟩ := hsk.exists_isMaxOn ⟨τ, hτ⟩ (continuous_abs.continuousOn)
  let M := |tMax|
  have hM : 0 ≤ M := abs_nonneg _
  have hMt (t : ℝ) (ht : t ∈ s) : |t| ≤ M := hMax ht
  obtain ⟨cA, hcA, hA⟩ := native_action_affine_scores_le_sixth_energy K₀ K V hT u du H
  let cS := cA * (1 + 2 * M) + cZ/z
  have hcS : 0 ≤ cS := by dsimp [cS]; positivity
  let b := (ρmax + 2 * absEntries K₀ * ρmax + ρmax ^ 2)/(4 * T)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let B₀ := H * (ρmax/2 + 9 * (Fintype.card ι : ℝ) * T * U/(8 * amin))
  let C := (Z₀/z) * Real.exp B₀
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let J₂ := physicalEnergyPower (ι := ι) H 1
  let J₆ := physicalEnergyPower (ι := ι) H 3
  let E (p : StatePath ι H) := (C * max 1 (cS ^ 2)) * (Real.exp (b * J₂ p) * (1 + J₆ p) ^ 2)
  have hE : Integrable E μ :=
    (integrable_native_endpoint_root_envelope G hα hκ hT hb hH hMoment 2 path hind).const_mul _
  have hEm : Measurable E := (((Real.continuous_exp.measurable.comp
    ((measurable_physicalEnergyPower H 1).const_mul b)).mul
      ((measurable_const.add (measurable_physicalEnergyPower H 3)).pow_const 2))).const_mul _
  have hR (t : ℝ) : Measurable (R t) :=
    ((Real.continuous_exp.comp (continuous_mixedFullAction H.coe_nonneg K₀
      (affineStiffness K V t) T (u + t * du))).const_mul (Z₀/Z t)).measurable
  have hD (t : ℝ) : Measurable (D t) :=
    (hR t).mul (((measurable_linearScore H.coe_nonneg K₀ K V T u du).add
      ((measurable_quadraticScore H.coe_nonneg V T du).const_mul (2 * t))).sub measurable_const)
  have hPt (t : ℝ) (ht : t ∈ s) (p : StatePath ι H) : 0 < R t p ∧
      R t p ≤ E p ∧ (D t p) ^ 2 ≤ R t p * E p ∧
      HasDerivWithinAt (fun q ↦ R q p) (D t p) s t := by
    obtain ⟨ha, hk, hu, huU⟩ := hBox t ht
    have hz' : 0 < Z t := hz.trans_le (hZ t ht).1
    have hRate : mixedSignedEnergyRate K₀ (affineStiffness K V t) T ≤ b := by
      let ρ := stiffnessShiftSize K₀ (affineStiffness K V t)
      have hρ : 0 ≤ ρ := sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ abs_nonneg _))
      have hρle : ρ ≤ ρmax := by
        simpa only [ρ, K₀, K, V, harmonicGraphMatrix_affine] using hNear t ht
      change (ρ + (2 * absEntries K₀ * ρ + ρ ^ 2))/(4 * T) ≤ b
      dsimp only [b]
      have hm : 2 * absEntries K₀ * ρ ≤ 2 * absEntries K₀ * ρmax :=
        mul_le_mul_of_nonneg_left hρle (by positivity)
      have hs := pow_le_pow_left₀ hρ hρle 2
      exact div_le_div_of_nonneg_right (by linarith only [hρle, hm, hs]) (by positivity)
    have hAct := native_mixed_full_action_le_energy G K₀ (hmin.trans_le ha) hk hu hT H p
    have hAct'b := hAct
    simp only at hAct'b
    rw [← harmonicGraphMatrix_affine G a k da dk t] at hAct'b
    have hρ : stiffnessShiftSize K₀ (affineStiffness K V t) ≤ ρmax := by
      simpa only [K₀, K, V, harmonicGraphMatrix_affine] using hNear t ht
    have hc0 : 9 * (Fintype.card ι : ℝ) * T * (u + t * du)/(8 * (a + t * da)) ≤
        9 * (Fintype.card ι : ℝ) * T * U/(8 * amin) := by
      have haPos := hmin.trans_le ha
      apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huU (by positivity))
        (by positivity : 0 ≤ 8 * (a + t * da))).trans
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hx₀ : 0 ≤ J₂ p := physicalEnergyPower_nonneg H 1 p
    have hBulk : mixedFullAction K₀ (affineStiffness K V t) T (u + t * du) H (extendPath
      H.coe_nonneg p) ≤
        B₀ + b * J₂ p := hAct'b.trans (add_le_add
          (mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right hρ (by norm_num)) hc0)
            H.coe_nonneg) (mul_le_mul_of_nonneg_right hRate hx₀))
    have hRBound : R t p ≤ C * Real.exp (b * J₂ p) := by
      change (Z₀/Z t) * _ ≤ _
      calc
        _ ≤ (Z₀/z) * Real.exp (B₀ + b * J₂ p) :=
          mul_le_mul (div_le_div_of_nonneg_left hZ₀.le hz (hZ t ht).1)
            (Real.exp_le_exp.mpr hBulk) (Real.exp_nonneg _) (by positivity)
        _ = _ := by rw [Real.exp_add]; unfold C; ring
    have hRpos : 0 < R t p := by
      change 0 < (Z₀/Z t) * _
      positivity
    have hj : 0 ≤ J₆ p := physicalEnergyPower_nonneg H 3 p
    have hj1 : 1 ≤ 1 + J₆ p := by linarith
    have hScoreZ : |Z' t/Z t| ≤ cZ/z := by
      rw [abs_div, abs_of_pos hz']
      exact (div_le_div_of_nonneg_right (hZ t ht).2 hz'.le).trans
        (div_le_div_of_nonneg_left hcZ hz (hZ t ht).1)
    have hScore : |S t p| ≤ cS * (1 + J₆ p) := by
      have hp := hA p
      change |L p| + |B p| ≤ cA * (1 + J₆ p) at hp
      have hpL : |L p| ≤ cA * (1 + J₆ p) := by linarith only [hp, abs_nonneg (B p)]
      have hpB : |B p| ≤ cA * (1 + J₆ p) := by linarith only [hp, abs_nonneg (L p)]
      have hTscore : |2 * t * B p| ≤ (2 * M) * (cA * (1 + J₆ p)) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ)<2)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hMt t ht) (by norm_num)) hpB
          (abs_nonneg _) (by positivity)
      have hZn : |-(Z' t/Z t)| ≤ (cZ/z) * (1 + J₆ p) := by
        rw [abs_neg]
        exact hScoreZ.trans (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hj1 (show 0 ≤ cZ/z by positivity))
      unfold S
      rw [sub_eq_add_neg]
      calc
        _ ≤ |L p + 2 * t * B p|+|-(Z' t/Z t)| := abs_add_le _ _
        _ ≤ cA * (1 + J₆ p) + (2 * M) * (cA * (1 + J₆ p)) + (cZ/z) * (1 + J₆ p) :=
          add_le_add ((abs_add_le _ _).trans (add_le_add hpL hTscore)) hZn
        _ = _ := by dsimp only [cS]; ring
    have hJpow : 1 ≤ (1 + J₆ p) ^ 2 := by nlinarith only [hj, hj1]
    have hAexp : 0 ≤ C * Real.exp (b * J₂ p) := by positivity
    have hEge : C * Real.exp (b * J₂ p) ≤ E p := by
      have hMax : 1 ≤ max 1 (cS ^ 2) := le_max_left _ _
      have hf : 1 ≤ max 1 (cS ^ 2) * (1 + J₆ p) ^ 2 := by
        simpa only [mul_one] using mul_le_mul hMax hJpow (by norm_num) (by positivity)
      have h := mul_le_mul_of_nonneg_left hf hAexp
      rw [mul_one] at h
      convert h using 1
      unfold E
      ring
    have hm : 0 < amin/2 := by positivity
    refine ⟨hRpos, hRBound.trans hEge, ?_, ?_⟩
    · change (R t p * S t p) ^ 2 ≤ R t p * E p
      have hSsq := pow_le_pow_left₀ (abs_nonneg _) hScore 2
      rw [sq_abs, mul_pow] at hSsq
      have hRs := mul_le_mul hRBound hSsq (sq_nonneg (S t p)) hAexp
      have hsc :=
        mul_le_mul_of_nonneg_right (le_max_right 1 (cS ^ 2))
          (show 0 ≤ (C * Real.exp (b * J₂ p)) * (1 + J₆ p) ^ 2 by positivity)
      have hDom : R t p * (S t p) ^ 2 ≤ E p := by
        dsimp only [E]
        nlinarith only [hRs, hsc]
      have hh := mul_le_mul_of_nonneg_left hDom hRpos.le
      nlinarith only [hh]
    · exact native_mixed_real_density_affine_hasDerivWithinAt H.coe_nonneg p K₀ K V
        hT hm hcs ht hCo
  let : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P _
  exact hasDerivWithinAt_native_observed_root_of_score_envelope μ hcs hτ R D E
    hEm hE (fun t _ ↦ hR t) (fun t _ ↦ hD t) hPt

end C173.Call47
