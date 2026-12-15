/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalKPZ.SHF.Flow.ThinSlabSeparatedCompactMomentLimit
public import LeanPool.CriticalKPZ.SHF.Flow.SubseqDenseMoments
public import LeanPool.CriticalPolymerMoments.SHF.Flow.SlabProductsCore
import Mathlib.Tactic.FinCases
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Probability.Independence.Integration

/-! Compact moment convergence on touching polymer blocks follows from independence of consecutive
slabs. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set ProbabilityTheory BoundedContinuousFunction
open Critical2DKPZ.SHF.Limit Critical2DKPZ.SHF.Tsai Critical2DKPZ.DeltaBose
open scoped CompactlySupported Topology BoundedContinuousFunction

namespace Critical2DKPZ.SHF.Flow

private theorem integrable_slabAdjacent_pairing_sq_of_integrable_sixth
    (f : Disorder → ℝ) (h6 : Integrable (fun ω => |f ω| ^ 6) disorderLaw)
    (hfm : Measurable f) : Integrable (fun ω => f ω ^ 2) disorderLaw := by
  have hmajor : Integrable (fun ω => 1 + |f ω| ^ 6) disorderLaw :=
    (integrable_const (1 : ℝ)).add h6
  have hsm : AEStronglyMeasurable (fun ω => f ω ^ 2) disorderLaw :=
    ((continuous_id.pow 2).comp_aestronglyMeasurable hfm.aestronglyMeasurable)
  have hpoint (ω : Disorder) : ‖f ω ^ 2‖ ≤ 1 + |f ω| ^ 6 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hle : |f ω| ≤ 1
    · have hsquare : |f ω| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hle
      have hpow : f ω ^ 2 = |f ω| ^ 2 := by rw [sq_abs]
      rw [hpow]
      calc
        |f ω| ^ 2 ≤ 1 := hsquare
        _ ≤ 1 + |f ω| ^ 6 := le_add_of_nonneg_right (by positivity)
    · have hge : 1 ≤ |f ω| := le_of_not_ge hle
      have hpow : |f ω| ^ 2 ≤ |f ω| ^ 6 := by
        calc
          |f ω| ^ 2 ≤ |f ω| ^ 2 * |f ω| ^ 4 := by
            exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hge)
          _ = |f ω| ^ 6 := by ring
      rw [← sq_abs]
      exact hpow.trans (le_add_of_nonneg_left (by positivity))
  exact hmajor.mono' hsm (Eventually.of_forall hpoint)

/-- The product of squared compact tensor masses on two touching polymer slabs is eventually
integrable and uniformly bounded. The sixth-moment input supplies the required second moments,
and disorder-block independence factors their product. -/
theorem eventually_slabAdjacentTensorMass_sq_bound (ϑ : ℝ)
    (hFlatSixthMomentInput : FlatSixthMomentBound ϑ) {s t u : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (htu : t < u)
    (g g' : C_c(Plane, ℝ)) (hg : ∀ x, 0 ≤ g x) (hg' : ∀ x, 0 ≤ g' x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      Integrable (fun ω =>
        (∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N s t ω) ^ 2 *
        (∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N t u ω) ^ 2) disorderLaw ∧
      ∫ ω,
        (∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N s t ω) ^ 2 *
        (∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N t u ω) ^ 2
        ∂disorderLaw ≤ C := by
  classical
  let ψ : C_c(Plane × Plane, ℝ) := compactTensorTest g g'
  let A : ℕ → Disorder → ℝ := fun N ω => ∫ p, ψ p ∂polymerMeasure ϑ N s t ω
  let B : ℕ → Disorder → ℝ := fun N ω => ∫ p, ψ p ∂polymerMeasure ϑ N t u ω
  have hAeq (N : ℕ) (ω : Disorder) : A N ω =
      ∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N s t ω := by
    simp [A, ψ, compactTensorTest_apply]
  have hBeq (N : ℕ) (ω : Disorder) : B N ω =
      ∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N t u ω := by
    simp [B, ψ, compactTensorTest_apply]
  have hAnonneg (N : ℕ) (ω : Disorder) : 0 ≤ A N ω := by
    rw [hAeq]
    exact integral_nonneg fun p => mul_nonneg (hg _) (hg' _)
  have hBnonneg (N : ℕ) (ω : Disorder) : 0 ≤ B N ω := by
    rw [hBeq]
    exact integral_nonneg fun p => mul_nonneg (hg _) (hg' _)
  let C₀ : ℝ := (u - s) / 2
  have hC₀ : 0 < C₀ := by dsimp [C₀]; linarith
  obtain ⟨CA, hCA⟩ := eventually_compactTensor_product_rpow_bound ϑ hFlatSixthMomentInput
    1 (by norm_num) (by norm_num) hs hst (fun _ : Fin 1 => g) (fun _ => g')
  obtain ⟨CB, hCB⟩ := eventually_compactTensor_product_rpow_bound ϑ hFlatSixthMomentInput
    1 (by norm_num) (by norm_num) (by linarith) htu (fun _ : Fin 1 => g) (fun _ => g')
  have hA6 : ∀ᶠ N : ℕ in atTop,
      Integrable (fun ω => |A N ω| ^ 6) disorderLaw ∧
        ∫ ω, |A N ω| ^ 6 ∂disorderLaw ≤ CA := by
    filter_upwards [hCA] with N hN
    have heq (ω : Disorder) :
        |∏ i : Fin 1, ∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N s t ω| ^
          ((6 : ℝ) / ((1 : ℕ) : ℝ)) = |A N ω| ^ 6 := by
      have hbase : (∏ i : Fin 1,
          ∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N s t ω) = A N ω := by
        simp [hAeq]
      rw [hbase]
      norm_num [Real.rpow_natCast]
    refine ⟨hN.1.congr (Eventually.of_forall fun ω => heq ω), ?_⟩
    have hIntEq : ∫ ω, |A N ω| ^ 6 ∂disorderLaw =
        ∫ ω, |∏ i : Fin 1,
          ∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N s t ω| ^
            ((6 : ℝ) / ((1 : ℕ) : ℝ)) ∂disorderLaw := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ω => (heq ω).symm
    rw [hIntEq]
    exact hN.2
  have hB6 : ∀ᶠ N : ℕ in atTop,
      Integrable (fun ω => |B N ω| ^ 6) disorderLaw ∧
        ∫ ω, |B N ω| ^ 6 ∂disorderLaw ≤ CB := by
    filter_upwards [hCB] with N hN
    have heq (ω : Disorder) :
        |∏ i : Fin 1, ∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N t u ω| ^
          ((6 : ℝ) / ((1 : ℕ) : ℝ)) = |B N ω| ^ 6 := by
      have hbase : (∏ i : Fin 1,
          ∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N t u ω) = B N ω := by
        simp [hBeq]
      rw [hbase]
      norm_num [Real.rpow_natCast]
    refine ⟨hN.1.congr (Eventually.of_forall fun ω => heq ω), ?_⟩
    have hIntEq : ∫ ω, |B N ω| ^ 6 ∂disorderLaw =
        ∫ ω, |∏ i : Fin 1,
          ∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N t u ω| ^
            ((6 : ℝ) / ((1 : ℕ) : ℝ)) ∂disorderLaw := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ω => (heq ω).symm
    rw [hIntEq]
    exact hN.2
  have hAmeas (N : ℕ) : Measurable (A N) := by
    dsimp [A]
    exact measurable_polymerPairing ϑ N s t ψ
  have hBmeas (N : ℕ) : Measurable (B N) := by
    dsimp [B]
    exact measurable_polymerPairing ϑ N t u ψ
  have hA2meas (N : ℕ) : Measurable (fun ω => A N ω ^ 2) :=
    (continuous_id.pow 2).measurable.comp (hAmeas N)
  have hB2meas (N : ℕ) : Measurable (fun ω => B N ω ^ 2) :=
    (continuous_id.pow 2).measurable.comp (hBmeas N)
  let times : Fin 3 → ℝ := ![s, t, u]
  have htimes : StrictMono times := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [times]
    linarith
  have hBlocks (N : ℕ) := iIndepFun_polymerRadonMeasure_consecutive ϑ N 2 times htimes
  have hAcont : Continuous (fun μ : RandomMeasure.PlanePairRadonMeasure =>
      RandomMeasure.vaguePairing μ ψ) := RandomMeasure.continuous_vaguePairing ψ
  have hAeqRadon (N : ℕ) (ω : Disorder) :
      A N ω = RandomMeasure.vaguePairing (polymerRadonMeasure ϑ N s t ω) ψ := by
    simp [A, RandomMeasure.vaguePairing, polymerRadonMeasure]
  have hBeqRadon (N : ℕ) (ω : Disorder) :
      B N ω = RandomMeasure.vaguePairing (polymerRadonMeasure ϑ N t u ω) ψ := by
    simp [B, RandomMeasure.vaguePairing, polymerRadonMeasure]
  have hIndep (N : ℕ) :
      (fun ω => A N ω ^ 2) ⟂ᵢ[disorderLaw] (fun ω => B N ω ^ 2) := by
    have h := (hBlocks N).indepFun (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
    have h' : (fun ω => polymerRadonMeasure ϑ N s t ω) ⟂ᵢ[disorderLaw]
        (fun ω => polymerRadonMeasure ϑ N t u ω) := by
      simpa [times] using h
    have h'' := h'.comp hAcont.measurable hAcont.measurable
    have hPow := h''.comp (continuous_id.pow 2).measurable (continuous_id.pow 2).measurable
    have hEqPow : (fun ω => A N ω ^ 2) = fun ω =>
        (RandomMeasure.vaguePairing (polymerRadonMeasure ϑ N s t ω) ψ) ^ 2 := by
      funext ω
      rw [hAeqRadon]
    have hEqPow' : (fun ω => B N ω ^ 2) = fun ω =>
        (RandomMeasure.vaguePairing (polymerRadonMeasure ϑ N t u ω) ψ) ^ 2 := by
      funext ω
      rw [hBeqRadon]
    have hPow' : (fun ω =>
        (RandomMeasure.vaguePairing (polymerRadonMeasure ϑ N s t ω) ψ) ^ 2) ⟂ᵢ[disorderLaw]
        (fun ω =>
          (RandomMeasure.vaguePairing (polymerRadonMeasure ϑ N t u ω) ψ) ^ 2) := by
      simpa only [Function.comp_def, Pi.pow_apply, id_eq] using hPow
    rw [hEqPow, hEqPow']
    exact hPow'
  let MA : ℝ := 1 + max CA 0
  let MB : ℝ := 1 + max CB 0
  have hMA : 0 < MA := by dsimp [MA]; positivity
  have hMB : 0 < MB := by dsimp [MB]; positivity
  have hA2 : ∀ᶠ N : ℕ in atTop,
      Integrable (fun ω => A N ω ^ 2) disorderLaw ∧
        ∫ ω, A N ω ^ 2 ∂disorderLaw ≤ MA := by
    filter_upwards [hA6] with N hN
    have hInt := integrable_slabAdjacent_pairing_sq_of_integrable_sixth (A N) hN.1 (hAmeas N)
    have hmajor : Integrable (fun ω => 1 + |A N ω| ^ 6) disorderLaw :=
      (integrable_const (1 : ℝ)).add hN.1
    have hpoint (ω : Disorder) : A N ω ^ 2 ≤ 1 + |A N ω| ^ 6 := by
      have h := hAnonneg N ω
      by_cases hle : A N ω ≤ 1
      · have hpow : (A N ω) ^ 2 ≤ 1 := pow_le_one₀ h hle
        exact hpow.trans (le_add_of_nonneg_right (by positivity))
      · have hge : 1 ≤ A N ω := le_of_not_ge hle
        have hpow : (A N ω) ^ 2 ≤ (A N ω) ^ 6 := by
          calc
            (A N ω) ^ 2 ≤ (A N ω) ^ 2 * (A N ω) ^ 4 :=
              le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hge)
            _ = (A N ω) ^ 6 := by ring
        rw [abs_of_nonneg h]
        exact hpow.trans (le_add_of_nonneg_left (by positivity))
    have hbound : ∫ ω, A N ω ^ 2 ∂disorderLaw ≤ MA := by
      calc
        ∫ ω, A N ω ^ 2 ∂disorderLaw ≤ ∫ ω, 1 + |A N ω| ^ 6 ∂disorderLaw :=
          integral_mono hInt hmajor (fun ω => by
            simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hpoint ω)
        _ = 1 + ∫ ω, |A N ω| ^ 6 ∂disorderLaw := by
          rw [integral_add (integrable_const _) hN.1, integral_const]
          simp [Measure.real, measure_univ]
        _ ≤ MA := by
          dsimp [MA]
          linarith [hN.2, le_max_left CA 0]
    exact ⟨hInt, hbound⟩
  have hB2 : ∀ᶠ N : ℕ in atTop,
      Integrable (fun ω => B N ω ^ 2) disorderLaw ∧
        ∫ ω, B N ω ^ 2 ∂disorderLaw ≤ MB := by
    filter_upwards [hB6] with N hN
    have hInt := integrable_slabAdjacent_pairing_sq_of_integrable_sixth (B N) hN.1 (hBmeas N)
    have hmajor : Integrable (fun ω => 1 + |B N ω| ^ 6) disorderLaw :=
      (integrable_const (1 : ℝ)).add hN.1
    have hpoint (ω : Disorder) : B N ω ^ 2 ≤ 1 + |B N ω| ^ 6 := by
      have h := hBnonneg N ω
      by_cases hle : B N ω ≤ 1
      · have hpow : (B N ω) ^ 2 ≤ 1 := pow_le_one₀ h hle
        exact hpow.trans (le_add_of_nonneg_right (by positivity))
      · have hge : 1 ≤ B N ω := le_of_not_ge hle
        have hpow : (B N ω) ^ 2 ≤ (B N ω) ^ 6 := by
          calc
            (B N ω) ^ 2 ≤ (B N ω) ^ 2 * (B N ω) ^ 4 :=
              le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hge)
            _ = (B N ω) ^ 6 := by ring
        rw [abs_of_nonneg h]
        exact hpow.trans (le_add_of_nonneg_left (by positivity))
    have hbound : ∫ ω, B N ω ^ 2 ∂disorderLaw ≤ MB := by
      calc
        ∫ ω, B N ω ^ 2 ∂disorderLaw ≤ ∫ ω, 1 + |B N ω| ^ 6 ∂disorderLaw :=
          integral_mono hInt hmajor (fun ω => by
            simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hpoint ω)
        _ = 1 + ∫ ω, |B N ω| ^ 6 ∂disorderLaw := by
          rw [integral_add (integrable_const _) hN.1, integral_const]
          simp [Measure.real, measure_univ]
        _ ≤ MB := by
          dsimp [MB]
          linarith [hN.2, le_max_left CB 0]
    exact ⟨hInt, hbound⟩
  refine ⟨MA * MB, mul_pos hMA hMB, ?_⟩
  filter_upwards [hA2, hB2] with N hNA hNB
  have hprodInt := (hIndep N).integrable_mul hNA.1 hNB.1
  have hfactor := (hIndep N).integral_fun_mul_eq_mul_integral
    (hA2meas N).aestronglyMeasurable (hB2meas N).aestronglyMeasurable
  have hfun (ω : Disorder) : A N ω ^ 2 * B N ω ^ 2 =
      (∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N s t ω) ^ 2 *
        (∫ p, g p.1 * g' p.2 ∂polymerMeasure ϑ N t u ω) ^ 2 := by
    rw [hAeq, hBeq]
  refine ⟨hprodInt.congr (Eventually.of_forall hfun), ?_⟩
  rw [← integral_congr_ae (Eventually.of_forall hfun), hfactor]
  exact mul_le_mul hNA.2 hNB.2 (integral_nonneg fun ω => sq_nonneg _) hMA.le


/-- Annealed tensor moments on two touching polymer slabs factor and converge to the product
of their two-replica moment-kernel integrals.
Eventual integrability of the compact tensor products follows by domination using
`eventually_slabAdjacentTensorMass_sq_bound`. -/
theorem tendsto_slabAdjacentTensorMoment (ϑ : ℝ)
    (hPolymerMomentInput : PolymerMomentLimit ϑ) (hFlatSixthMomentInput : FlatSixthMomentBound ϑ)
    {s t u : ℝ} (hs : 0 ≤ s) (hst : s < t) (htu : t < u)
    (φ ψ : Fin 2 → C_c(Plane × Plane, ℝ)) :
    Tendsto
      (fun N => ∫ ω,
        slabPairingTensorFunctional φ (polymerRadonMeasure ϑ N s t ω) *
          slabPairingTensorFunctional ψ (polymerRadonMeasure ϑ N t u ω)
          ∂disorderLaw)
      atTop
      (nhds
        ((∫ x : Configuration 2, ∫ y : Configuration 2,
            (∏ i, φ i (x i, y i)) *
              (momentKernel 2 (ϑ - Real.eulerMascheroniConstant) (t - s) x y).toReal) *
          (∫ x : Configuration 2, ∫ y : Configuration 2,
            (∏ i, ψ i (x i, y i)) *
              (momentKernel 2 (ϑ - Real.eulerMascheroniConstant) (u - t) x y).toReal))) := by
  let times : Fin 3 → ℝ := ![s, t, u]
  have htimes : StrictMono times := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [times]
    linarith
  have hAcont : Continuous (slabPairingTensorFunctional φ) := by
    change Continuous (fun μ =>
      RandomMeasure.vaguePairing μ (φ 0) * RandomMeasure.vaguePairing μ (φ 1))
    exact (RandomMeasure.continuous_vaguePairing (φ 0)).mul
      (RandomMeasure.continuous_vaguePairing (φ 1))
  have hBcont : Continuous (slabPairingTensorFunctional ψ) := by
    change Continuous (fun μ =>
      RandomMeasure.vaguePairing μ (ψ 0) * RandomMeasure.vaguePairing μ (ψ 1))
    exact (RandomMeasure.continuous_vaguePairing (ψ 0)).mul
      (RandomMeasure.continuous_vaguePairing (ψ 1))
  have hAmeas (N : ℕ) : Measurable
      (fun ω => slabPairingTensorFunctional φ (polymerRadonMeasure ϑ N s t ω)) :=
    hAcont.measurable.comp (measurable_polymerRadonMeasure ϑ N s t)
  have hBmeas (N : ℕ) : Measurable
      (fun ω => slabPairingTensorFunctional ψ (polymerRadonMeasure ϑ N t u ω)) :=
    hBcont.measurable.comp (measurable_polymerRadonMeasure ϑ N t u)
  have hBlocks (N : ℕ) :=
    iIndepFun_polymerRadonMeasure_consecutive ϑ N 2 times htimes
  have hIndep (N : ℕ) :
      (fun ω => slabPairingTensorFunctional φ (polymerRadonMeasure ϑ N s t ω)) ⟂ᵢ[disorderLaw]
        (fun ω => slabPairingTensorFunctional ψ (polymerRadonMeasure ϑ N t u ω)) := by
    have h := (hBlocks N).indepFun (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
    have h' : (fun ω => polymerRadonMeasure ϑ N s t ω) ⟂ᵢ[disorderLaw]
        (fun ω => polymerRadonMeasure ϑ N t u ω) := by
      simpa [times] using h
    exact h'.comp hAcont.measurable hBcont.measurable
  let Fφ : C_c((Fin 2 → Plane × Plane), ℝ) := slabCompactPiTensorTest φ
  let Fψ : C_c((Fin 2 → Plane × Plane), ℝ) := slabCompactPiTensorTest ψ
  have hφPi := polymerMeasure_pi_moment_tendsto_of ϑ hPolymerMomentInput hFlatSixthMomentInput 2
    (by norm_num) (by norm_num) hs hst Fφ Fφ.continuous Fφ.hasCompactSupport
  have hψPi := polymerMeasure_pi_moment_tendsto_of ϑ hPolymerMomentInput hFlatSixthMomentInput 2
    (by norm_num) (by norm_num) (by linarith : 0 ≤ t) htu Fψ Fψ.continuous Fψ.hasCompactSupport
  have hφSource :
      (fun N => ∫ ω, slabPairingTensorFunctional φ
        (polymerRadonMeasure ϑ N s t ω) ∂disorderLaw) =
      (fun N => ∫ ω, ∫ q, Fφ q ∂
        (Measure.pi fun _ : Fin 2 => polymerMeasure ϑ N s t ω) ∂disorderLaw) := by
    funext N
    apply integral_congr_ae
    filter_upwards [] with ω
    have hSigma : SigmaFinite (polymerMeasure ϑ N s t ω) :=
      @MeasureTheory.sigmaFinite_of_locallyFinite (Plane × Plane) _
        (polymerMeasure ϑ N s t ω) inferInstance inferInstance
        (isLocallyFiniteMeasure_polymerMeasure ϑ N s t ω)
    have h := integral_slabCompactPiTensorTest
      (polymerMeasure ϑ N s t ω) hSigma φ
    have hpair : slabPairingTensorFunctional φ (polymerRadonMeasure ϑ N s t ω) =
        ∏ i, ∫ p, φ i p ∂polymerMeasure ϑ N s t ω := by
      simp [slabPairingTensorFunctional, RandomMeasure.vaguePairing, polymerRadonMeasure]
    have hinner : ∫ q, Fφ q ∂
        (Measure.pi fun _ : Fin 2 => polymerMeasure ϑ N s t ω) =
        ∏ i, ∫ p, φ i p ∂polymerMeasure ϑ N s t ω := by
      simpa only [Fφ, slabCompactPiTensorTest_apply] using h
    exact hpair.trans hinner.symm
  have hψSource :
      (fun N => ∫ ω, slabPairingTensorFunctional ψ
        (polymerRadonMeasure ϑ N t u ω) ∂disorderLaw) =
      (fun N => ∫ ω, ∫ q, Fψ q ∂
        (Measure.pi fun _ : Fin 2 => polymerMeasure ϑ N t u ω) ∂disorderLaw) := by
    funext N
    apply integral_congr_ae
    filter_upwards [] with ω
    have hSigma : SigmaFinite (polymerMeasure ϑ N t u ω) :=
      @MeasureTheory.sigmaFinite_of_locallyFinite (Plane × Plane) _
        (polymerMeasure ϑ N t u ω) inferInstance inferInstance
        (isLocallyFiniteMeasure_polymerMeasure ϑ N t u ω)
    have h := integral_slabCompactPiTensorTest
      (polymerMeasure ϑ N t u ω) hSigma ψ
    have hpair : slabPairingTensorFunctional ψ (polymerRadonMeasure ϑ N t u ω) =
        ∏ i, ∫ p, ψ i p ∂polymerMeasure ϑ N t u ω := by
      simp [slabPairingTensorFunctional, RandomMeasure.vaguePairing, polymerRadonMeasure]
    have hinner : ∫ q, Fψ q ∂
        (Measure.pi fun _ : Fin 2 => polymerMeasure ϑ N t u ω) =
        ∏ i, ∫ p, ψ i p ∂polymerMeasure ϑ N t u ω := by
      simpa only [Fψ, slabCompactPiTensorTest_apply] using h
    exact hpair.trans hinner.symm
  have hφLimit : Tendsto
      (fun N => ∫ ω, slabPairingTensorFunctional φ
        (polymerRadonMeasure ϑ N s t ω) ∂disorderLaw)
      atTop (nhds (∫ x : Configuration 2, ∫ y : Configuration 2,
        (∏ i, φ i (x i, y i)) *
          (momentKernel 2 (ϑ - Real.eulerMascheroniConstant) (t - s) x y).toReal)) := by
    rw [hφSource]
    simpa only [Fφ, slabCompactPiTensorTest_apply] using hφPi
  have hψLimit : Tendsto
      (fun N => ∫ ω, slabPairingTensorFunctional ψ
        (polymerRadonMeasure ϑ N t u ω) ∂disorderLaw)
      atTop (nhds (∫ x : Configuration 2, ∫ y : Configuration 2,
        (∏ i, ψ i (x i, y i)) *
          (momentKernel 2 (ϑ - Real.eulerMascheroniConstant) (u - t) x y).toReal)) := by
    rw [hψSource]
    simpa only [Fψ, slabCompactPiTensorTest_apply] using hψPi
  have hfact (N : ℕ) :
      ∫ ω,
        slabPairingTensorFunctional φ (polymerRadonMeasure ϑ N s t ω) *
          slabPairingTensorFunctional ψ (polymerRadonMeasure ϑ N t u ω)
          ∂disorderLaw =
        (∫ ω, slabPairingTensorFunctional φ
          (polymerRadonMeasure ϑ N s t ω) ∂disorderLaw) *
        (∫ ω, slabPairingTensorFunctional ψ
          (polymerRadonMeasure ϑ N t u ω) ∂disorderLaw) := by
    exact (hIndep N).integral_fun_mul_eq_mul_integral
      (hAmeas N).aestronglyMeasurable (hBmeas N).aestronglyMeasurable
  have hfun :
      (fun N => ∫ ω,
        slabPairingTensorFunctional φ (polymerRadonMeasure ϑ N s t ω) *
          slabPairingTensorFunctional ψ (polymerRadonMeasure ϑ N t u ω)
          ∂disorderLaw) =
        (fun N => (∫ ω, slabPairingTensorFunctional φ
          (polymerRadonMeasure ϑ N s t ω) ∂disorderLaw) *
          (∫ ω, slabPairingTensorFunctional ψ
          (polymerRadonMeasure ϑ N t u ω) ∂disorderLaw)) := by
    funext N
    exact hfact N
  rw [hfun]
  exact hφLimit.mul hψLimit


/-- Touching four-replica tensor moments converge to the two-block kernel integral, with eventual
integrability supplied by `eventually_slabAdjacentTensorMass_sq_bound`. -/
theorem tendsto_slabAdjacentTensorIntegral (ϑ : ℝ)
    (hPolymerMomentInput : PolymerMomentLimit ϑ) (hFlatSixthMomentInput : FlatSixthMomentBound ϑ)
    {s t u : ℝ} (hs : 0 ≤ s) (hst : s < t) (htu : t < u)
    (φ : Fin 4 → C_c(Plane × Plane, ℝ)) :
    Tendsto
      (fun N => ∫ ω, ∫ q, slabCompactPiTensorTest φ q ∂
        (slabTwoBlockPiMeasure (polymerMeasure ϑ N s t ω)
          (polymerMeasure ϑ N t u ω)) ∂disorderLaw)
      atTop
      (𝓝 (slabSeparatedMomentIntegral (ϑ - Real.eulerMascheroniConstant) (t - s) (u - t)
        (slabCompactPiTensorTest φ))) := by
  let φ₁ : Fin 2 → C_c(Plane × Plane, ℝ) := fun i => φ (i.castAdd 2)
  let φ₂ : Fin 2 → C_c(Plane × Plane, ℝ) := fun i => φ (i.natAdd 2)
  have hsource (N : ℕ) :
      (∫ ω, ∫ q, slabCompactPiTensorTest φ q ∂
        (slabTwoBlockPiMeasure (polymerMeasure ϑ N s t ω)
          (polymerMeasure ϑ N t u ω)) ∂disorderLaw) =
      ∫ ω,
        slabPairingTensorFunctional φ₁ (polymerRadonMeasure ϑ N s t ω) *
          slabPairingTensorFunctional φ₂ (polymerRadonMeasure ϑ N t u ω)
          ∂disorderLaw := by
    apply integral_congr_ae
    filter_upwards [] with ω
    have hμ : SigmaFinite (polymerMeasure ϑ N s t ω) :=
      @MeasureTheory.sigmaFinite_of_locallyFinite (Plane × Plane) _
        (polymerMeasure ϑ N s t ω) inferInstance inferInstance
        (isLocallyFiniteMeasure_polymerMeasure ϑ N s t ω)
    have hν : SigmaFinite (polymerMeasure ϑ N t u ω) :=
      @MeasureTheory.sigmaFinite_of_locallyFinite (Plane × Plane) _
        (polymerMeasure ϑ N t u ω) inferInstance inferInstance
        (isLocallyFiniteMeasure_polymerMeasure ϑ N t u ω)
    have hprod := integral_slabCompactPiTensorTest_twoBlock hμ hν φ
    have hpair₁ : slabPairingTensorFunctional φ₁
        (polymerRadonMeasure ϑ N s t ω) =
        ∏ i : Fin 2, ∫ p, φ₁ i p ∂polymerMeasure ϑ N s t ω := by
      simp [slabPairingTensorFunctional, RandomMeasure.vaguePairing, polymerRadonMeasure]
    have hpair₂ : slabPairingTensorFunctional φ₂
        (polymerRadonMeasure ϑ N t u ω) =
        ∏ i : Fin 2, ∫ p, φ₂ i p ∂polymerMeasure ϑ N t u ω := by
      simp [slabPairingTensorFunctional, RandomMeasure.vaguePairing, polymerRadonMeasure]
    rw [hpair₁, hpair₂]
    simpa only [φ₁, φ₂] using hprod
  have htensor := tendsto_slabAdjacentTensorMoment ϑ hPolymerMomentInput hFlatSixthMomentInput hs
    hst htu φ₁ φ₂
  have htarget := integral_slabSeparatedMomentPiMeasure_tensor
    (ϑ - Real.eulerMascheroniConstant) (τ₁ := t - s) (τ₂ := u - t)
    (by linarith) (by linarith) φ
  rw [show (fun N => ∫ ω, ∫ q, slabCompactPiTensorTest φ q ∂
      (slabTwoBlockPiMeasure (polymerMeasure ϑ N s t ω)
        (polymerMeasure ϑ N t u ω)) ∂disorderLaw) =
      (fun N => ∫ ω,
        slabPairingTensorFunctional φ₁ (polymerRadonMeasure ϑ N s t ω) *
          slabPairingTensorFunctional φ₂ (polymerRadonMeasure ϑ N t u ω)
          ∂disorderLaw) from funext hsource]
  rw [htarget]
  exact htensor


private instance instThinSlabConfigurationBorel : BorelSpace (Configuration 2) := by
  infer_instance

private instance instThinSlabConfigurationPairBorel : BorelSpace (Configuration 2 × Configuration 2)
  := by
  infer_instance

private instance instThinSlabSeparatedArrayBorel :
    BorelSpace (Fin 2 → Configuration 2 × Configuration 2) := by
  infer_instance

/-- Touching-block moment convergence extends to compact continuous four-replica tests, with an
integrable majorant supplied by `eventually_slabAdjacentTensorMass_sq_bound`. -/
theorem tendsto_slabAdjacentCompactIntegral (ϑ : ℝ)
    (hPolymerMomentInput : PolymerMomentLimit ϑ) (hFlatSixthMomentInput : FlatSixthMomentBound ϑ)
    {s t u : ℝ} (hs : 0 ≤ s) (hst : s < t) (htu : t < u)
    (F : C_c((Fin 4 → Plane × Plane), ℝ)) :
    Tendsto
      (fun N => ∫ ω, ∫ q, F q ∂
        (slabTwoBlockPiMeasure (polymerMeasure ϑ N s t ω)
          (polymerMeasure ϑ N t u ω)) ∂disorderLaw)
      atTop
      (𝓝 (slabSeparatedMomentIntegral (ϑ - Real.eulerMascheroniConstant) (t - s) (u - t) F)) := by
  let π : ℕ → Disorder → Measure (Fin 4 → Plane × Plane) := fun N ω =>
    slabTwoBlockPiMeasure (polymerMeasure ϑ N s t ω) (polymerMeasure ϑ N t u ω)
  refine tendsto_slabCompactIntegral_of_tensor π
    (fun N => measurable_slab_two_block_polymer ϑ N s t t u)
    (fun N ω => slab_two_block_locallyFinite _ _
      (isLocallyFiniteMeasure_polymerMeasure ϑ N s t ω)
      (isLocallyFiniteMeasure_polymerMeasure ϑ N t u ω))
    (ϑ - Real.eulerMascheroniConstant) (t - s) (u - t)
    (sub_pos.mpr hst) (sub_pos.mpr htu) ?_ ?_ F
  · intro g g' hg hg'
    obtain ⟨C, hC, hM⟩ := eventually_slabAdjacentTensorMass_sq_bound
      ϑ hFlatSixthMomentInput hs hst htu g g' hg hg'
    refine ⟨C, hC, ?_⟩
    have heq (N : ℕ) (ω : Disorder) := integral_slab_tensor_majorant_eq
      _ _ (isLocallyFiniteMeasure_polymerMeasure ϑ N s t ω)
      (isLocallyFiniteMeasure_polymerMeasure ϑ N t u ω) g g'
    simpa only [π, heq] using hM
  · exact tendsto_slabAdjacentTensorIntegral ϑ hPolymerMomentInput hFlatSixthMomentInput
      hs hst htu

end Critical2DKPZ.SHF.Flow

end
