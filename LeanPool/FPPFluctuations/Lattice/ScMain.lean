/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Algebra.Order.Round
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Lattice.ScTail.Main
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-!
# The lattice fluctuation estimate and its moments

The regular-record closure gives the estimate at lattice slopes. Scale
comparison transfers it to arbitrary slopes with a rounded terminal ordinate.
The bounds on the second moment and the mean follow from summing over annuli.
-/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

/-- Theorem A at lattice slopes, conditional on the SC-CORE record estimate. -/
theorem measure_abs_passageTime_sub_gt_le_envelopeB_of_atom_lt_half_of_inputs
    (h_sc_core_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
      (_hρ' : ρ < 1 / 2),
      ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → A₀ ≤ A → ScRecordTail P μ ρ n A →
        ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x →
          P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
              |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x →
      P {ω | C * x ^ 2 * envelopeB μ ρ 1 n ((y : ℝ) / n) <
          |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
        ENNReal.ofReal (Real.exp (-x)) := by
  exact measure_abs_passageTime_sub_gt_le_envelopeB_of_scCore F hexp hatom P hP μ hμ ρ hρ hρ'
    (h_sc_core_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ')

private theorem scMain_abs_round_le (n : ℕ) {t : ℝ} (ht : |t| ≤ 2) :
    |(round ((n : ℝ) * t) : ℝ)| ≤ 2 * n := by
  have hm : Monotone (round : ℝ → ℤ) := by
    intro a b hab
    simp only [round_eq]
    exact Int.floor_mono (add_le_add hab le_rfl)
  have hlo : ((-(2 * n) : ℤ) : ℝ) ≤ n * t := by
    push_cast
    calc
      -(2 * (n : ℝ)) = n * (-2) := by ring
      _ ≤ n * t := mul_le_mul_of_nonneg_left (abs_le.mp ht).1 (Nat.cast_nonneg n)
  have hhi : n * t ≤ ((2 * n : ℤ) : ℝ) := by
    push_cast
    calc
      (n : ℝ) * t ≤ n * 2 := mul_le_mul_of_nonneg_left (abs_le.mp ht).2 (Nat.cast_nonneg n)
      _ = 2 * n := mul_comm _ _
  have hl := hm hlo
  have hh := hm hhi
  rw [round_intCast] at hl hh
  exact abs_le.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hh⟩

private theorem scMain_round_slope_error (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n : ℝ) * |(round ((n : ℝ) * t) : ℝ) / n - t| ≤ 1 / 2 := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  calc
    (n : ℝ) * |(round ((n : ℝ) * t) : ℝ) / n - t| =
        |(round ((n : ℝ) * t) : ℝ) - n * t| := by
      have h : (n : ℝ) * ((round ((n : ℝ) * t) : ℝ) / n - t) =
          (round ((n : ℝ) * t) : ℝ) - n * t := by
        rw [mul_sub, mul_div_cancel₀ _ hn₀.ne']
      rw [← h, abs_mul, abs_of_nonneg hn₀.le]
    _ ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round _

private theorem scMain_abs_center_sub_le (μ : PtNorm 1) (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    |(n : ℝ) * slopeCost μ ((round ((n : ℝ) * t) : ℝ) / n) - n * slopeCost μ t| ≤
      μ.val (pt2 0 1) / 2 := by
  let s : ℝ := (round ((n : ℝ) * t) : ℝ) / n
  have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  change |(n : ℝ) * slopeCost μ s - n * slopeCost μ t| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg hn₀]
  calc
    (n : ℝ) * |slopeCost μ s - slopeCost μ t| ≤ n * (μ.val (pt2 0 1) * |s - t|) :=
      mul_le_mul_of_nonneg_left (abs_slopeCost_sub_le μ s t) hn₀
    _ = μ.val (pt2 0 1) * (n * |s - t|) := by ring
    _ ≤ μ.val (pt2 0 1) * (1 / 2) :=
      mul_le_mul_of_nonneg_left (scMain_round_slope_error n hn t) (apply_nonneg _ _)
    _ = _ := by ring

/-- Theorem A for a rounded terminal ordinate, centered at the original slope. -/
theorem measure_abs_passageTime_round_sub_gt_le_envelopeB_of_atom_lt_half_of_inputs
    (h_sc_core_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
      (_hρ' : ρ < 1 / 2),
      ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → A₀ ≤ A → ScRecordTail P μ ρ n A →
        ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x →
          P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
              |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 1 ≤ x →
      P {ω | C * x ^ 2 * envelopeB μ ρ 1 n t <
          |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
        ENNReal.ofReal (Real.exp (-x)) := by
  obtain ⟨C, hC, htail⟩ :=
    measure_abs_passageTime_sub_gt_le_envelopeB_of_atom_lt_half_of_inputs
      h_sc_core_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
  obtain ⟨K, hK, hshift⟩ := envelopeB_shift μ hρ hρ'.le
  obtain ⟨c, _, hc, _, hbounds⟩ := envelopeB_bounds μ hρ hρ'.le
  let D := μ.val (pt2 0 1) / 2
  have hD : 0 ≤ D := div_nonneg (apply_nonneg _ _) (by norm_num)
  refine ⟨C * (K * (1 + 1 / c)) + D / c, by positivity, ?_⟩
  intro t ht n hn x hx
  let y := round ((n : ℝ) * t)
  let s : ℝ := (y : ℝ) / n
  let B := envelopeB μ ρ 1 n t
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hx₂ : 1 ≤ x ^ 2 := one_le_pow₀ hx
  have hcB : c ≤ B := by
    have h := (hbounds t (ht.trans (by norm_num)) 1 n le_rfl hn').1
    rw [one_pow, mul_one] at h
    exact (le_mul_of_one_le_right hc.le (Real.one_le_rpow hn' hρ.le)).trans h
  have hunit : 1 ≤ B / c := (le_div_iff₀ hc).2 (by simpa only [one_mul] using hcB)
  have hsqrt : Real.sqrt ((n : ℝ) * |s - t|) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((scMain_round_slope_error n hn t).trans (by norm_num))
  have hBs : envelopeB μ ρ 1 n s ≤ (K * (1 + 1 / c)) * B := by
    calc
      envelopeB μ ρ 1 n s ≤ K * (B + 1 * Real.sqrt ((n : ℝ) * |s - t|)) :=
        hshift t s 1 n zero_lt_one hn'
      _ ≤ K * (B + B / c) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hsqrt.trans hunit)) hK.le
      _ = _ := by ring
  have hthreshold :
      C * x ^ 2 * envelopeB μ ρ 1 n s + D ≤
        (C * (K * (1 + 1 / c)) + D / c) * x ^ 2 * B := by
    have hDx : D ≤ D * (x ^ 2 * (B / c)) :=
      le_mul_of_one_le_right hD (one_le_mul_of_one_le_of_one_le hx₂ hunit)
    calc
      _ ≤ C * x ^ 2 * ((K * (1 + 1 / c)) * B) + D * (x ^ 2 * (B / c)) :=
        add_le_add (mul_le_mul_of_nonneg_left hBs (mul_nonneg hC.le (sq_nonneg _))) hDx
      _ = _ := by ring
  refine (measure_mono ?_).trans (htail n hn y (scMain_abs_round_le n ht) x hx)
  intro ω hω
  change _ < |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ t| at hω
  change C * x ^ 2 * envelopeB μ ρ 1 n s <
    |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ s|
  have htriangle := abs_sub_le (passageTime ω 0 (vtx n y) : ℝ)
    (n * slopeCost μ s) (n * slopeCost μ t)
  have herror : |(n : ℝ) * slopeCost μ s - n * slopeCost μ t| ≤ D :=
    scMain_abs_center_sub_le μ n hn t
  exact lt_of_add_lt_add_right
    ((hthreshold.trans_lt hω).trans_le (htriangle.trans (add_le_add le_rfl herror)))

private theorem scMain_shell_summable :
    Summable fun m : ℕ => ((m : ℝ) + 1) ^ 4 * Real.exp (-(m : ℝ)) := by
  have h := (summable_nat_add_iff 1).2
    (Real.summable_pow_mul_exp_neg_nat_mul 4 zero_lt_one)
  refine (h.mul_left (Real.exp 1)).congr fun m => ?_
  push_cast
  rw [← mul_assoc, mul_comm (Real.exp 1), mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem scMain_exists_shell (z : ℝ) :
    ∃ m : ℕ, z ≤ ((m : ℝ) + 1) ^ 2 ∧ (m = 0 ∨ (m : ℝ) ^ 2 < z) := by
  have hex : ∃ m : ℕ, z ≤ ((m : ℝ) + 1) ^ 2 := by
    obtain ⟨m, hm⟩ := exists_nat_ge z
    exact ⟨m, hm.trans (by nlinarith only [sq_nonneg (m : ℝ), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)])⟩
  let m := Nat.find hex
  refine ⟨m, Nat.find_spec hex, ?_⟩
  cases hm : m with
  | zero => exact Or.inl rfl
  | succ k =>
    have hk : k < Nat.find hex := by change k < m; omega
    have hlt := lt_of_not_ge (Nat.find_min hex hk)
    exact Or.inr (by simpa only [Nat.cast_succ] using hlt)

private theorem scMain_lintegral_sq_le_shell_sum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    (htail : ∀ x : ℝ, 1 ≤ x →
      P {ω | x ^ 2 < |Z ω|} ≤ ENNReal.ofReal (Real.exp (-x))) :
    (∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P) ≤
      ENNReal.ofReal (∑' m : ℕ, ((m : ℝ) + 1) ^ 4 * Real.exp (-(m : ℝ))) := by
  let E (m : ℕ) := {ω | |Z ω| ≤ ((m : ℝ) + 1) ^ 2 ∧ (m = 0 ∨ (m : ℝ) ^ 2 < |Z ω|)}
  let W (m : ℕ) := ENNReal.ofReal (((m : ℝ) + 1) ^ 4)
  have habs : Measurable (fun ω => |Z ω|) := continuous_abs.measurable.comp hZ
  have hE (m : ℕ) : MeasurableSet (E m) := by
    by_cases hm : m = 0
    · simpa only [E, hm, true_or, and_true, Nat.cast_zero] using
        (measurableSet_le habs measurable_const :
          MeasurableSet {ω | |Z ω| ≤ ((0 : ℝ) + 1) ^ 2})
    · simp only [E, hm, false_or, Set.ofPred_and]
      exact (measurableSet_le habs measurable_const).inter
        (measurableSet_lt measurable_const habs)
  have hmeasure (m : ℕ) : P (E m) ≤ ENNReal.ofReal (Real.exp (-(m : ℝ))) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa only [Nat.cast_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, measure_univ]
        using (measure_mono (subset_univ (E 0)) : P (E 0) ≤ P univ)
    · have hsub : E m ⊆ {ω | (m : ℝ) ^ 2 < |Z ω|} :=
        fun _ hω => hω.2.resolve_left hm.ne'
      exact (measure_mono hsub).trans (htail m (by exact_mod_cast hm))
  have hpoint (ω : Ω) : ENNReal.ofReal (Z ω ^ 2) ≤
      ∑' m : ℕ, (E m).indicator (fun _ => W m) ω := by
    obtain ⟨m, hm₁, hm₂⟩ := scMain_exists_shell |Z ω|
    have hm : ω ∈ E m := ⟨hm₁, hm₂⟩
    refine le_trans ?_ (le_tsum _ m)
    rw [Set.indicator_of_mem hm]
    apply ENNReal.ofReal_le_ofReal
    calc
      Z ω ^ 2 = |Z ω| ^ 2 := (sq_abs _).symm
      _ ≤ (((m : ℝ) + 1) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hm₁ 2
      _ = ((m : ℝ) + 1) ^ 4 := by ring
  calc
    _ ≤ ∫⁻ ω, ∑' m : ℕ, (E m).indicator (fun _ => W m) ω ∂P := lintegral_mono hpoint
    _ = ∑' m : ℕ, ∫⁻ ω, (E m).indicator (fun _ => W m) ω ∂P :=
      lintegral_tsum fun m => (measurable_const.indicator (hE m)).aemeasurable
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (((m : ℝ) + 1) ^ 4 * Real.exp (-(m : ℝ))) := by
      apply tsum_le_tsum
      intro m
      dsimp only
      rw [lintegral_indicator_const (hE m), ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' le_rfl (hmeasure m)
    _ = _ := (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) scMain_shell_summable).symm

private theorem scMain_moments_of_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ∃ K : ℝ, 0 < K ∧ ∀ {X : Ω → ℝ}, Measurable X → ∀ {a b : ℝ}, 0 < b →
      (∀ x : ℝ, 1 ≤ x →
        P {ω | b * x ^ 2 < |X ω - a|} ≤ ENNReal.ofReal (Real.exp (-x))) →
      MemLp X 2 P ∧ evariance X P ≤ ENNReal.ofReal ((K * b) ^ 2) ∧
        (∫ ω, X ω ∂P) - a ≤ K * b := by
  let S := ∑' m : ℕ, ((m : ℝ) + 1) ^ 4 * Real.exp (-(m : ℝ))
  have hS : 0 ≤ S := tsum_nonneg fun _ => by positivity
  refine ⟨1 + S, by linarith only [hS], ?_⟩
  intro X hX a b hb htail
  let Z (ω : Ω) := (X ω - a) / b
  have hZ : Measurable Z := (hX.sub_const a).div_const b
  have hnormalized (x : ℝ) (hx : 1 ≤ x) :
      P {ω | x ^ 2 < |Z ω|} ≤ ENNReal.ofReal (Real.exp (-x)) := by
    refine (measure_mono ?_).trans (htail x hx)
    intro ω hω
    change x ^ 2 < |(X ω - a) / b| at hω
    change b * x ^ 2 < |X ω - a|
    rw [abs_div, abs_of_pos hb, lt_div_iff₀ hb, mul_comm] at hω
    exact hω
  have hsq := scMain_lintegral_sq_le_shell_sum P hZ hnormalized
  change (∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P) ≤ ENNReal.ofReal S at hsq
  have hZsq : Integrable (fun ω => Z ω ^ 2) P :=
    ⟨(hZ.pow_const _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg (Z ω))).2
        (hsq.trans_lt ENNReal.ofReal_lt_top)⟩
  have hZ₂ : MemLp Z 2 P := (memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).2 hZsq
  have hZ₁ : Integrable Z P := hZ₂.integrable one_le_two
  have hrealSq : (∫ ω, Z ω ^ 2 ∂P) ≤ S := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg (Z ω))
      (hZ.pow_const _).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsq).trans_eq (ENNReal.toReal_ofReal hS)
  have hrecover : X = fun ω => b * Z ω + a := by
    funext ω
    dsimp only [Z]
    rw [mul_div_cancel₀ _ hb.ne', sub_add_cancel]
  have hX₂ : MemLp X 2 P := by
    rw [hrecover]
    exact (hZ₂.const_mul b).add (memLp_const a)
  refine ⟨hX₂, ?_, ?_⟩
  · rw [← ofReal_variance hX₂]
    apply ENNReal.ofReal_le_ofReal
    have hv : variance X P = b ^ 2 * variance Z P := by
      rw [hrecover, variance_add_const ((hZ.const_mul b).aestronglyMeasurable), variance_const_mul]
    rw [hv]
    have hvZ : variance Z P ≤ S := (variance_le_expectation_sq hZ.aestronglyMeasurable).trans
      hrealSq
    calc
      b ^ 2 * variance Z P ≤ b ^ 2 * S := mul_le_mul_of_nonneg_left hvZ (sq_nonneg _)
      _ ≤ b ^ 2 * (1 + S) ^ 2 := by
        exact mul_le_mul_of_nonneg_left (by nlinarith only [hS, sq_nonneg S]) (sq_nonneg _)
      _ = _ := by ring
  · have hmean : (∫ ω, Z ω ∂P) ≤ 1 + S := by
      calc
        _ ≤ ∫ ω, 1 + Z ω ^ 2 ∂P :=
          integral_mono hZ₁ ((integrable_const 1).add hZsq)
            (fun ω => by nlinarith only [sq_nonneg (Z ω - 1 / 2)])
        _ = 1 + ∫ ω, Z ω ^ 2 ∂P := by
          rw [integral_add (integrable_const 1) hZsq, integral_const, probReal_univ, one_smul]
        _ ≤ _ := add_le_add le_rfl hrealSq
    have hmeanX : (∫ ω, X ω ∂P) - a = b * ∫ ω, Z ω ∂P := by
      rw [hrecover, integral_add (hZ₁.const_mul b) (integrable_const a),
        integral_const_mul, integral_const, probReal_univ, one_smul, add_sub_cancel_right]
    rw [hmeanX, mul_comm (1 + S) b]
    exact mul_le_mul_of_nonneg_left hmean hb.le

private theorem scMain_envelopeB_pos (μ : PtNorm 1) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ)
    (hn : 1 ≤ n) (t : ℝ) : 0 < envelopeB μ ρ 1 n t := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  exact ((scaleRA_spec μ zero_lt_one (zero_lt_one.trans_le hn') t).1).trans_le
    (scaleRA_le_envelopeB μ hρ zero_lt_one hn' t)

/-- Variance and mean excess bounds at lattice slopes. -/
theorem passageTime_moments_le_envelopeB_of_atom_lt_half_of_inputs
    (h_sc_core_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
      (_hρ' : ρ < 1 / 2),
      ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → A₀ ≤ A → ScRecordTail P μ ρ n A →
        ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x →
          P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
              |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n →
      evariance (fun ω => (passageTime ω 0 (vtx n y) : ℝ)) P ≤
          ENNReal.ofReal ((C * envelopeB μ ρ 1 n ((y : ℝ) / n)) ^ 2) ∧
        (∫ ω, (passageTime ω 0 (vtx n y) : ℝ) ∂P) - n * slopeCost μ ((y : ℝ) / n) ≤
          C * envelopeB μ ρ 1 n ((y : ℝ) / n) := by
  obtain ⟨C, hC, htail⟩ :=
    measure_abs_passageTime_sub_gt_le_envelopeB_of_atom_lt_half_of_inputs
      h_sc_core_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
  obtain ⟨K, hK, hmoments⟩ := scMain_moments_of_tail P
  refine ⟨K * C, mul_pos hK hC, ?_⟩
  intro n hn y hy
  let t : ℝ := (y : ℝ) / n
  obtain ⟨_, hvar, hmean⟩ := hmoments (a := n * slopeCost μ t)
    (measurable_passageTime_real 0 (vtx n y))
    (mul_pos hC (scMain_envelopeB_pos μ hρ n hn t))
    (fun x hx => by rw [mul_right_comm C]; exact htail n hn y hy x hx)
  simpa only [mul_assoc] using And.intro hvar hmean

/-- Square integrability and the variance bound for a rounded terminal ordinate. -/
theorem evariance_passageTime_round_le_envelopeB_of_atom_lt_half_of_inputs
    (h_sc_core_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
      (_hρ' : ρ < 1 / 2),
      ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → A₀ ≤ A → ScRecordTail P μ ρ n A →
        ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x →
          P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
              |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ n : ℕ, 1 ≤ n →
      MemLp (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) 2 P ∧
        evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ≤
          ENNReal.ofReal ((C * envelopeB μ ρ 1 n t) ^ 2) := by
  obtain ⟨C, hC, htail⟩ :=
    measure_abs_passageTime_round_sub_gt_le_envelopeB_of_atom_lt_half_of_inputs
      h_sc_core_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
  obtain ⟨K, hK, hmoments⟩ := scMain_moments_of_tail P
  refine ⟨K * C, mul_pos hK hC, ?_⟩
  intro t ht n hn
  obtain ⟨hLp, hvar, _⟩ := hmoments (a := n * slopeCost μ t)
    (measurable_passageTime_real 0 (vtx n (round ((n : ℝ) * t))))
    (mul_pos hC (scMain_envelopeB_pos μ hρ n hn t))
    (fun x hx => by simpa only [mul_right_comm C] using htail t ht n hn x hx)
  simpa only [mul_assoc] using And.intro hLp hvar

end FPPLattice

end
