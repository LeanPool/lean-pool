/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.PhaseCrossover
public import LeanPool.C182DirectionalRank.PhaseNoLineTags
import all LeanPool.C182DirectionalRank.PhaseTraceUpper
import Mathlib.Tactic

/-! Uniform phase bound for three pockets with no common open affine line. -/

@[expose] public section
noncomputable section

open Filter RCLike MeasureTheory ContinuousLinearMap C182TriadOp C182Infinite U22V
open C182Joint (Config)
open scoped InnerProductSpace CStarAlgebra ComplexConjugate ComplexOrder ENNReal

namespace C182FiniteTag

private theorem form_floor_of_spectral {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : End H} (hB : IsSelfAdjoint B) {c : ℝ}
    (h : ∀ x ∈ spectrum ℝ B, c ≤ x) :
    ∀ f : H, c * ‖f‖^2 ≤ (⟪f, B f⟫_ℂ).re := by
  have ho := (algebraMap_le_iff_le_spectrum hB).mpr h
  intro f
  have hp := (nonneg_iff_isPositive.mp (sub_nonneg.mpr ho)).re_inner_nonneg_right f
  rw [sub_apply, inner_sub_right, map_sub, sub_nonneg] at hp
  convert hp using 1
  rw [Algebra.algebraMap_eq_smul_one, ← algebraMap_smul ℂ c (1 : End H), smul_apply,
    one_apply_eq_self, inner_smul_right, RCLike.algebraMap_eq_ofReal,
    re_ofReal_mul, inner_self_eq_norm_sq]

private theorem phase_model_selfAdjoint
    {d m k : ℕ} (hd : 0 < d) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (ab : Bornology.IsBounded A)
    (R : ℝ) (hR : 0 < R) :
    IsSelfAdjoint (actualNormalizedB u unit S Ω A bound hA R) := by
  let X := apertureX u unit S Ω A bound hA R
  let K := actualModeCovariance u unit S Ω A bound hA R
  have hX : ‖X‖ < 1 :=
    actual_tagged_strict_contraction hd S Ω A meas bound sep hA ma ab hR u unit
  have hK : 0 ≤ K := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self X)
  have hKn : ‖K‖ < 1 := by
    change ‖X.adjoint.comp X‖ < 1
    rw [norm_adjoint_comp_self]
    simpa only [pow_two, one_mul] using
      pow_lt_pow_left₀ hX (norm_nonneg X) two_ne_zero
  exact ((actualTagBlocks S Ω).normalizedGram_strict K hK hKn).isSelfAdjoint

/-- Without a common transversal, the polynomial floor at the fixed singular
phase controls all phases with one constant. The resulting physical excess
is between zero and order R^d log R uniformly over the full phase circle. -/
theorem actual_round_no_transversal_phase_ceiling
    {D : ℕ} (a : ℝ) (ha : 0 < a)
    (Ω : Fin 3 → Set (Site (D + 2))) (op : ∀ i, IsOpen (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (noHit : ∀ x nu : Site (D+2), ‖nu‖ = 1 → ¬ (∀ i, ∃ r : ℝ, x + r • nu ∈ Ω i)) :
    let A : Set (Site (D+2)) := Metric.ball 0 a
    let S : Finset (Fin 3) := Finset.univ
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ z : ℂ, ‖z‖ = 1 →
        ∃ P : Measure (Config (ProbePoint (D+2) S)), IsProbabilityMeasure P ∧
          (∀ U ⊆ S, 0 < commonMaskedHole P U ∧
            commonMaskedHole P U = ∑' n, (-1 : ℝ)^n * modeCoefficient (unitPhaseTag z) U Ω A R n) ∧
          0 ≤ commonMaskedExcess P ∧ commonMaskedExcess P ≤ C * R^(D+2) * Real.log R := by
  classical
  intro A S
  have hd : 0 < D+2 := by omega
  have meas (i : Fin 3) : MeasurableSet (Ω i) := (op i).measurableSet
  have hA : volume A ≠ ⊤ := (measure_ball_lt_top (μ := volume)).ne
  have ma : MeasurableSet A := Metric.isOpen_ball.measurableSet
  have ab : Bornology.IsBounded A := Metric.isBounded_ball
  let piTag := unitPhaseTag (-1)
  have hpi : ∀ i, ‖piTag i‖ = 1 := native_unitPhaseTag_norm (-1) (by simp)
  obtain ⟨b, hb, hFloor⟩ := actual_visible_independent_round_polynomial_floor a ha
    piTag hpi S Ω meas bound sep (no_transversal_pi_visible_independent Ω noHit)
  let b0 := min (b/3) 1
  have hb0 : 0 < b0 := lt_min (by positivity) zero_lt_one
  have hb01 : b0 ≤ 1 := min_le_right _ _
  let n : ℕ := 3*(D+2)
  let K := 2*(Fintype.card (S × S):ℝ)^2 * physicalTraceBudget S Ω A 1
  have hK : 0 ≤ K := by unfold K physicalTraceBudget; positivity
  have log2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hA0 : 0 ≤ 1-Real.log b0 :=
    sub_nonneg.mpr ((Real.log_nonpos hb0.le hb01).trans zero_le_one)
  let L := 4*((1-Real.log b0)/Real.log 2 + (n:ℝ))
  have hL : 0 ≤ L :=
    mul_nonneg (by norm_num) (add_nonneg (div_nonneg hA0 log2.le) (Nat.cast_nonneg _))
  refine ⟨L*K, mul_nonneg hL hK, ?_⟩
  filter_upwards [hFloor, eventually_ge_atTop (2:ℝ)] with R hF hR
  intro z hz
  obtain ⟨q, hq, hqr, rfl⟩ := unitPhase_cubic_sector z hz
  have hR1 : 1 ≤ R := (by norm_num : (1:ℝ) ≤ 2).trans hR
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  let u := unitPhaseTag (-(q^3))
  have hu : ∀ i, ‖u i‖ = 1 := native_unitPhaseTag_norm (-(q^3)) hz
  let Bπ := actualNormalizedB piTag hpi S Ω A bound hA R
  let B := actualNormalizedB u hu S Ω A bound hA R
  have hBπ : IsSelfAdjoint Bπ :=
    phase_model_selfAdjoint hd piTag hpi S Ω A meas bound sep hA ma ab R hR0
  have hB : IsSelfAdjoint B :=
    phase_model_selfAdjoint hd u hu S Ω A meas bound sep hA ma ab R hR0
  let g := nativePhaseGauge q
  have hg : ∀ i, ‖g i‖ = 1 := by
    intro i
    fin_cases i <;> simp [g, nativePhaseGauge, hq, norm_pow]
  let U := ∑ i : S, g i.val • (actualTagBlocks S Ω).P i
  let Bg := actualNormalizedB (nativeGaugedPiTags q)
    (nativeGaugedPiTags_norm q hq) S Ω A bound hA R
  have hc := actualNormalizedB_rephase_unitary hd piTag hpi g hg S Ω A meas bound sep hA ma ab R hR0
  have adj : U.adjoint * U = 1 := hc.1
  have same : Bg = U.adjoint * Bπ * U := hc.2.2
  have normU (f : H2 (probeMeasure S Ω)) : ‖U f‖^2 = ‖f‖^2 := by
    have hf : U.adjoint (U f) = f := DFunLike.congr_fun adj f
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← adjoint_inner_right, hf]
  let beta := b0/R^n
  have powR : 0 < R^n := pow_pos hR0 _
  have hBeta : 0 < beta := div_pos hb0 powR
  have hBeta1 : beta ≤ 1 := (div_le_one₀ powR).mpr (hb01.trans (one_le_pow₀ hR1))
  have floor : ∀ σ ∈ spectrum ℝ B, beta ≤ σ := by
    apply spectral_floor_of_form hB
    intro f
    have lπ : (b/R^n)*‖U f‖^2 ≤ (⟪U f, Bπ (U f)⟫_ℂ).re :=
      form_floor_of_spectral hBπ hF (U f)
    have gaugeRay : (⟪f, Bg f⟫_ℂ).re = (⟪U f, Bπ (U f)⟫_ℂ).re := by
      rw [same]
      change (⟪f, U.adjoint (Bπ (U f))⟫_ℂ).re = _
      rw [adjoint_inner_right]
    have lz := (actualNormalizedB_triad_gauge_forms hd q hq hqr Ω A meas bound sep hA ma ab R hR0
        f).2.2
    change (1/3:ℝ)*(⟪f, Bg f⟫_ℂ).re ≤ (⟪f, B f⟫_ℂ).re at lz
    rw [normU, ← gaugeRay] at lπ
    have lBeta : beta ≤ (1/3)*(b/R^n) := by
      calc
        beta ≤ (b/3)/R^n := div_le_div_of_nonneg_right (min_le_left _ _) powR.le
        _ = _ := by ring
    have lScaled := mul_le_mul_of_nonneg_left lπ (by norm_num : (0:ℝ) ≤ 1/3)
    calc
      beta * ‖f‖^2 ≤ ((1/3)*(b/R^n)) * ‖f‖^2 :=
        mul_le_mul_of_nonneg_right lBeta (sq_nonneg _)
      _ ≤ (1/3)*(⟪f, Bg f⟫_ℂ).re := by simpa only [mul_assoc] using lScaled
      _ ≤ _ := lz
  obtain ⟨P, hP, hm, hn, hUp⟩ := actual_measured_bounds_of_spectral_floor hd u hu S Ω A
    meas bound sep hA ma ab R hR0 beta hBeta hBeta1 hB floor
  have logR := Real.log_le_log (by norm_num : (0:ℝ) < 2) hR
  have hlogBeta : Real.log beta = Real.log b0 - (n:ℝ)*Real.log R := by
    dsimp only [beta]
    rw [Real.log_div hb0.ne' powR.ne', Real.log_pow]
  have scale : 1-Real.log b0 ≤ ((1-Real.log b0)/Real.log 2)*Real.log R := by
    calc
      _ = ((1-Real.log b0)/Real.log 2)*Real.log 2 := by field_simp [log2.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left logR (div_nonneg hA0 log2.le)
  have hlogUpper : 4*(1-Real.log beta) ≤ L*Real.log R := by
    rw [hlogBeta]
    dsimp [L]
    linarith only [scale]
  have hK_R : 2*(Fintype.card (S × S):ℝ)^2 * physicalTraceBudget S Ω A R = K*R^(D+2) := by
    unfold K physicalTraceBudget
    rw [div_pow, one_div, inv_pow]
    ring
  refine ⟨P, hP, hm, hn, ?_⟩
  rw [hK_R] at hUp
  calc
    _ ≤ 4*(1-Real.log beta)*(K*R^(D+2)) := hUp
    _ ≤ (L*Real.log R)*(K*R^(D+2)) :=
      mul_le_mul_of_nonneg_right hlogUpper (mul_nonneg hK (pow_nonneg hR0.le _))
    _ = _ := by ring

end C182FiniteTag
