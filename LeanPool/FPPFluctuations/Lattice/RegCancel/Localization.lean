/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.RegCancel.Prefix
public import LeanPool.FPPFluctuations.Lattice.RegStop
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Lattice.RegCancel.Tail
import LeanPool.FPPFluctuations.Lattice.RegCancel.Moment
import LeanPool.FPPFluctuations.Lattice.RegLow.Direct
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval

/-! Uniform first-hit moments and simultaneous height localization. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

theorem regCancel_middle_bounds {n : ℕ} (hn : 6 ≤ n) {i : ℤ} (hi : i ∈ regMiddle n) :
    0 < i ∧ i < n := by
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
  omega

theorem regCancel_middle_card_le {n : ℕ} (hn : 1 ≤ n) : (regMiddle n).card ≤ n := by
  rw [regMiddle, Int.card_Icc]
  omega

theorem regCancel_mem_heights_iff (μ : PtNorm 1) (η : ℝ) (n : ℕ) (t : ℝ) (i y : ℤ) :
    y ∈ regHeights μ η n t i ↔ |(y : ℝ) - t * i| ≤ (n : ℝ) ^ η * scaleR μ n t ^ 2 := by
  rw [regHeights, Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]

section Inputs
variable (h_reg_measure_low_le_of_atom_lt_half :
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧
          ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℕ, 1 ≤ s → ∀ h : ℝ,
          let b := deriv (slopeCost μ) t
          let q := scaleR μ s t
          (∀ k : ℕ, 1 ≤ k → k ≤ s →
            P (regLowFailure μ t b s h (c₂ / q) (C * k * scaleR μ ((s : ℝ) / k) t)) ≤
              ENNReal.ofReal (C * Real.exp (-(c₁ * k))) ∧
            P (regLowTerminalFailure μ t b s h (c₂ / q) (C * k * scaleR μ ((s : ℝ) / k) t)) ≤
              ENNReal.ofReal (C * Real.exp (-(c₁ * k)))) ∧
          (∀ v : ℝ, 1 ≤ v →
            P (regLowFailure μ t b s h (c₂ / q) (C * v * q)) ≤
              ENNReal.ofReal (C * Real.exp (-(c₁ * v))) ∧
            P (regLowTerminalFailure μ t b s h (c₂ / q) (C * v * q)) ≤
              ENNReal.ofReal (C * Real.exp (-(c₁ * v)))))
variable (h_passageTime_scaleR_bounds_of_atom_lt_half :
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
          AEMeasurable (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
          ENNReal.ofReal ((c * scaleR μ n t) ^ 2) ≤
              evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
          evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ≤
              ENNReal.ofReal ((C * scaleR μ n t) ^ 2) ∧
          (∀ x : ℝ, 1 ≤ x →
            P {ω | C * x ^ 2 * scaleR μ n t <
                |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
              ENNReal.ofReal (Real.exp (-x))) ∧
          ENNReal.ofReal c ≤
            P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
                n * slopeCost μ t - c * scaleR μ n t})

include h_reg_measure_low_le_of_atom_lt_half h_passageTime_scaleR_bounds_of_atom_lt_half

private theorem regCancel_uniform_firstHit_tail (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∃ N : ℕ, 6 ≤ N ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, N ≤ n →
      ∀ (γ : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t)),
      (∀ᵐ ω ∂P, walkCost ω (γ ω) = passageTime ω 0 (regTarget n t)) →
      ∀ i : ℤ, 0 < i → i < n → ∀ x : ℝ, 1 ≤ x →
      P {ω | B * x ^ 2 * scaleR μ n t <
          |regPrefixCost μ t (deriv (slopeCost μ) t) i ω (γ ω)| ∨
        ∃ y : ℤ, regFirstHit i (γ ω) = some (vtx i y) ∧
          B * x ^ 2 * scaleR μ n t ^ 2 < |(y : ℝ) - t * i|} ≤
        ENNReal.ofReal (K * Real.exp (-x)) := by
  obtain ⟨a, c, D, ha, hc, hD, hlow⟩ :=
    h_reg_measure_low_le_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨_, U, _, hU, N, hprior⟩ :=
    h_passageTime_scaleR_bounds_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨ρ, _, hρ, _, hrough⟩ := regLow_rough_scale μ
  obtain ⟨B, K, hB, hK, htail⟩ := regCancel_firstHit_tail hP μ hρ ha hc hD hU
    (fun t ht s hs h v hv => (hlow t ht s hs h).2 v hv) N
    (fun t ht n hn => (hprior t ht n hn).2.2.2.1)
  refine ⟨B, K, hB, hK, max 6 N, le_max_left _ _, ?_⟩
  intro t ht n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact htail t ht n ((le_max_right _ _).trans hn) (hrough t ht n hnR).1

theorem reg_prefixCost_mean_bound_of_atom_lt_half_of_inputs (F : Measure ℝ≥0) [IsProbabilityMeasure
  F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 6 ≤ N ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, N ≤ n →
      ∀ (γ : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t)),
      (∀ w, MeasurableSet {ω | γ ω = w}) →
      (∀ᵐ ω ∂P, (γ ω).IsPath ∧ walkCost ω (γ ω) = passageTime ω 0 (regTarget n t)) →
      ∀ i : ℤ, 0 < i → i < n →
        let A := fun ω => regPrefixCost μ t (deriv (slopeCost μ) t) i ω (γ ω)
        Integrable A P ∧ Integrable (fun ω => A ω ^ 2) P ∧
        (∫ ω, A ω ^ 2 ∂P) ≤ C * (n : ℝ) ^ 2 ∧ |∫ ω, A ω ∂P| ≤ C * scaleR μ n t := by
  obtain ⟨B, K, hB, hK, N, hN, htail⟩ :=
    regCancel_uniform_firstHit_tail h_reg_measure_low_le_of_atom_lt_half
      h_passageTime_scaleR_bounds_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨C, hC, hmoment⟩ := regCancel_moments (Ω := Config 1) K hK
  obtain ⟨ρ, H, hρ, hH, hrough⟩ := regLow_rough_scale μ
  let L := C * B
  have hL : 0 < L := mul_pos hC hB
  refine ⟨max L ((L * H) ^ 2), hL.trans_le (le_max_left _ _), N, hN, ?_⟩
  intro t ht n hn γ hγ hgeo i hi hin A
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨hq, hQ⟩ := hrough t ht n hnR
  have hq₀ := hρ.trans_le hq
  have htA (x : ℝ) (hx : 1 ≤ x) :
      P {ω | (B * scaleR μ n t) * x ^ 2 < |A ω|} ≤ ENNReal.ofReal (K * Real.exp (-x)) := by
    refine (measure_mono ?_).trans (htail t ht n hn γ (hgeo.mono fun _ hw => hw.2) i hi hin x hx)
    intro ω hω
    exact Or.inl (by simpa only [mem_ofPred_eq, A, mul_assoc, mul_comm (scaleR μ n t) (x ^ 2)]
      using hω)
  obtain ⟨hi₁, hi₂, hm₂, hm₁⟩ :=
    hmoment P A (regCancel_prefixCost_measurable μ t _ i γ hγ) _ (mul_pos hB hq₀) htA
  have hsqrt : Real.sqrt n ≤ (n : ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr hnR)]
  have hQ' : scaleR μ n t ≤ H * n := hQ.trans (mul_le_mul_of_nonneg_left hsqrt hH.le)
  refine ⟨hi₁, hi₂, hm₂.trans ?_, hm₁.trans ?_⟩
  · rw [← mul_assoc]
    calc
      _ ≤ ((L * H) * n) ^ 2 := by
        apply pow_le_pow_left₀ (mul_nonneg hL.le hq₀.le) _ 2
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hQ' hL.le
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hq₀.le

omit h_reg_measure_low_le_of_atom_lt_half h_passageTime_scaleR_bounds_of_atom_lt_half in
private theorem regCancel_eventually_window {η p B : ℝ} (hη : 0 < η) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop,
      1 ≤ (n : ℝ) ^ (η / 4) ∧ B * ((n : ℝ) ^ (η / 4)) ^ 2 ≤ (n : ℝ) ^ η ∧
      (n : ℝ) * Real.exp (-((n : ℝ) ^ (η / 4))) ≤ (n : ℝ) ^ (-p) := by
  have hq : 0 < η / 4 := by positivity
  have ht := (tendsto_rpow_atTop hq).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd := (tendsto_rpow_atTop (show 0 < η / 2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog := ((isLittleO_log_rpow_atTop hq).bound
    (show 0 < (p + 1)⁻¹ by positivity)).natCast_atTop
  filter_upwards [ht.eventually_ge_atTop 1, hd.eventually_ge_atTop B, hlog,
    eventually_ge_atTop 1] with n hn₁ hB hlogn hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨hn₁, ?_, ?_⟩
  · rw [← Real.rpow_mul_natCast hnR.le, show η / 4 * (2 : ℕ) = η / 2 by push_cast; ring]
    conv_rhs => rw [show η = η / 2 + η / 2 by ring, Real.rpow_add hnR]
    exact mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hnR.le _)
  · have hlog' : (p + 1) * Real.log n ≤ (n : ℝ) ^ (η / 4) := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (η / 4)),
        inv_mul_eq_div] at hlogn
      have hh := (le_div_iff₀ (show 0 < p + 1 by positivity)).mp hlogn
      exact (mul_le_mul_of_nonneg_left (le_abs_self (Real.log n)) (show 0 ≤
        p + 1 by linarith)).trans
        (by simpa only [mul_comm] using hh)
    have h := Real.exp_le_exp.mpr (neg_le_neg hlog')
    rw [show -((p + 1) * Real.log n) = Real.log n * (-(p + 1)) by ring,
      ← Real.rpow_def_of_pos hnR] at h
    calc
      _ ≤ (n : ℝ) * (n : ℝ) ^ (-(p + 1)) := mul_le_mul_of_nonneg_left h hnR.le
      _ = _ := by
        conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hnR]
        congr 1
        ring

theorem reg_measure_firstHit_outside_window_le_of_atom_lt_half_of_inputs (F : Measure ℝ≥0)
  [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ η : ℝ, 0 < η → ∀ p : ℝ, 0 < p → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 6 ≤ N ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, N ≤ n →
      ∀ (γ : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t)),
      (∀ w, MeasurableSet {ω | γ ω = w}) →
      (∀ᵐ ω ∂P, (γ ω).IsPath ∧ walkCost ω (γ ω) = passageTime ω 0 (regTarget n t)) →
        P {ω | ∃ i ∈ regMiddle n, ∃ y : ℤ, regFirstHit i (γ ω) = some (vtx i y) ∧
          y ∉ regHeights μ η n t i} ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-p)) := by
  obtain ⟨B, K, _, hK, N₀, hN₀, htail⟩ :=
    regCancel_uniform_firstHit_tail h_reg_measure_low_le_of_atom_lt_half
      h_passageTime_scaleR_bounds_of_atom_lt_half F hexp hatom P hP μ hμ
  intro η hη p hp
  obtain ⟨N, hN⟩ := eventually_atTop.mp (regCancel_eventually_window (B := B) hη hp)
  refine ⟨K, hK, max N₀ N, hN₀.trans (le_max_left _ _), ?_⟩
  intro t ht n hn γ _hγ hgeo
  have hn₀ := (le_max_left N₀ N).trans hn
  obtain ⟨hx, hbudget, hnexp⟩ := hN n ((le_max_right N₀ N).trans hn)
  let x := (n : ℝ) ^ (η / 4)
  let E (i : ℤ) := {ω : Config 1 | ∃ y : ℤ, regFirstHit i (γ ω) = some (vtx i y) ∧
    y ∉ regHeights μ η n t i}
  have hE (i : ℤ) (hi : i ∈ regMiddle n) :
      P (E i) ≤ ENNReal.ofReal (K * Real.exp (-x)) := by
    obtain ⟨hi₀, hin⟩ := regCancel_middle_bounds (hN₀.trans hn₀) hi
    refine (measure_mono ?_).trans
      (htail t ht n hn₀ γ (hgeo.mono fun _ hw => hw.2) i hi₀ hin x hx)
    rintro ω ⟨y, hy, hy'⟩
    refine Or.inr ⟨y, hy, ?_⟩
    exact (mul_le_mul_of_nonneg_right hbudget (sq_nonneg _)).trans_lt
      (lt_of_not_ge (fun h => hy' ((regCancel_mem_heights_iff μ η n t i y).mpr h)))
  calc
    _ ≤ P (⋃ i ∈ regMiddle n, E i) := by
      apply measure_mono
      rintro ω ⟨i, hi, y, hy, hy'⟩
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, y, hy, hy'⟩⟩
    _ ≤ ∑ i ∈ regMiddle n, P (E i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ regMiddle n, ENNReal.ofReal (K * Real.exp (-x)) :=
      Finset.sum_le_sum hE
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
        (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (le_trans (b := (n : ℝ) * (K * Real.exp (-x))) ?_ ?_)
      · exact mul_le_mul_of_nonneg_right (show ((regMiddle n).card : ℝ) ≤ n by
          exact_mod_cast regCancel_middle_card_le (n := n) (by omega)) (by positivity)
      · rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left hnexp hK.le

end Inputs

end FPPLattice
