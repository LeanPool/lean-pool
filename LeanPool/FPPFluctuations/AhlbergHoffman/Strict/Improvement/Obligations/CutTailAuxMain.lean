/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutTailAuxGeometry
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutTailAuxMix
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutTailAuxLocal
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutTailAuxMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutTailAuxTail
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodSlopeMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GaugeTail
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrepareTracking
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanNonneg
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyQuantitiesMeasurable

/-!
# Assembly of `cutTail`

The statement of `cutTail` is proved from the mean bound `periodSlope_mean`, the gauge tail estimate
`gaugeTail`, the tracking of prepared copies `prepare_tracking` and the helpers of this namespace.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.CutTailAux

theorem norm_abCoord_smul_copyDirection_le {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) {Λ
  : Type} (c : RoadCopy Λ) (τ : ℝ) :
    ‖abCoord g (τ • copyDirection g c)‖ ≤ |τ| := by
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg τ)).2 fun i => ?_
  rw [abCoord_smul']
  cases hb : c.isB
  · simp only [copyDirection, hb, Bool.cond_false]
    fin_cases i
    · simp [(abCoord_directionA g).1]
    · simp [(abCoord_directionA g).2]
  · simp only [copyDirection, hb, Bool.cond_true]
    fin_cases i
    · simp [(abCoord_directionB g).1]
    · simp [(abCoord_directionB g).2]

theorem norm_abCoord_copyNominal_sub_le {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) (n :
  ℕ+) {Λ : Type} (c : RoadCopy Λ)
    {lo hi t : ℝ} (ht : t ∈ Icc lo hi) :
    ‖abCoord g (copyNominal g n c t - copyNominal g n c lo)‖ ≤ hi - lo := by
  have h : copyNominal g n c t - copyNominal g n c lo = (t - lo) • copyDirection g c := by
    unfold copyNominal
    module
  rw [h]
  refine (norm_abCoord_smul_copyDirection_le g c _).trans ?_
  rw [abs_of_nonneg (by linarith [ht.1])]
  linarith [ht.2]

/-- The statement of `cutTail`, proved from the helpers of `CutTailAux`. -/
theorem cutTail_main
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s : ℚ, ∃ r₀₀ : ℕ, ∀ r₀ : ℕ, r₀₀ ≤ r₀ → ∀ S rObs K H m : ℕ, 4 < m → H =
      4 * (m + 2) →
      20 * (H + r₀ + 10) < K → rObs = 4 * K + 2 * r₀ + 10 → Even S → 100 * (rObs + r₀) < S →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ g : RoadGeometry f, g.s = s → NearFaceEndpoints δ₀ g →
      ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n,
        ∀ b : ℤ × ℤ,
          letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
          (∀ ℓ : Bool × ℤ,
            ∫⁻ x, cutControl π S rObs K H (π.value + (n : ℝ) ^ (9 / 10 : ℝ)) b ℓ x
              ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal C) ∧
          ∀ t : ℝ, 0 < t →
            worldLaw P π.U (Bool × ℤ)
                {x | ENNReal.ofReal t <
                  cutExcess π ⟨S, rObs, K, H, m, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩ b x} ≤
              4 * min 1 (ENNReal.ofReal (C / t) ^ m) := by
  obtain ⟨δ₁, hδ₁, C₁, hC₁, hslope⟩ := periodSlope_mean P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₂, hδ₂, hgt⟩ := gaugeTail P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s => ⟨0, fun r₀ _ S rObs K H m hm hH hK hrObs hS hSS =>
    ?_⟩⟩
  obtain ⟨R, hR, hgs⟩ := hgt 1 (2 * (H : ℝ) + 12) (2 * (H : ℝ) + 12)
  obtain ⟨C₂, hC₂, hgC⟩ := hgs s
  refine ⟨((2 * ((4 * K : ℕ) : ℝ) + 1) ^ 2) * (((S : ℝ) + 9) * C₁) + 2 * C₂, by positivity,
    fun g hgs' hnear => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hslope g (hnear.mono (min_le_left _ _))
  obtain ⟨N₂, hN₂⟩ := hgC g hgs' (hnear.mono (min_le_right _ _))
  refine ⟨1, max (max N₁ N₂) ⟨⌈3 * latticeConstant g⌉₊ + 1, Nat.succ_pos _⟩, fun n _ hn π b => ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn₃ : 3 * latticeConstant g ≤ (n : ℝ) := by
    have h1 : (⟨⌈3 * latticeConstant g⌉₊ + 1, Nat.succ_pos _⟩ : ℕ+) ≤ n := (le_max_right _ _).trans
      hn
    have h2 : ⌈3 * latticeConstant g⌉₊ + 1 ≤ (n : ℕ) := h1
    have h3 : ((⌈3 * latticeConstant g⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
    push_cast at h3
    linarith [Nat.le_ceil (3 * latticeConstant g)]
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hprob := WorldLawIndep.isProbabilityMeasure_worldLaw P π.U (Bool × ℤ)
  -- positivity of the value and of the gauge scale
  have hβ : 0 < π.value := by
    have hA := periodMean_nonneg P F hPF p hp hMoment hAtom μ hμ f π.roadA
    have := hA.trans (le_max_left (periodMean f.h π.roadA) (periodMean f.h π.roadB))
    unfold RoadPair.value
    linarith
  have ha : 0 < π.value + (n : ℝ) ^ (9 / 10 : ℝ) := by
    have := Real.rpow_nonneg (Nat.cast_nonneg (n : ℕ)) (9 / 10 : ℝ)
    linarith
  have hmp : MergePres P π (Bool × ℤ) := mergePres hPF π (Bool × ℤ)
  have hgood : ∀ ℓ : Bool × ℤ, ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
      GoodTot P π (gridRoad g n 0 ℓ) rObs x := fun ℓ =>
    ae_goodTot hmp ((prepare_tracking P F hPF p hp hMoment hAtom μ hμ f g n π (gridRoad g n 0
      ℓ)).mono
      fun w hw i => hw i) rObs
  have hmajor : ∀ ℓ : Bool × ℤ, ∃ T : World π.U (Bool × ℤ) → ℝ≥0∞, Measurable T ∧
      (∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
        cutControl π S rObs K H (π.value + (n : ℝ) ^ (9 / 10 : ℝ)) b ℓ x ≤ T x) ∧
      ∫⁻ x, T x ∂(worldLaw P π.U (Bool × ℤ)) ≤
        ENNReal.ofReal (((2 * ((4 * K : ℕ) : ℝ) + 1) ^ 2) * (((S : ℝ) + 9) * C₁) + 2 * C₂) := by
    intro ℓ
    set c := gridRoad g n 0 ℓ with hc
    set lo : ℝ := (longitudinal ℓ.1 b : ℝ) - (H : ℝ) - 6 with hlo
    set hi : ℝ := (longitudinal ℓ.1 b : ℝ) + (H : ℝ) + 6 with hhi
    obtain ⟨V, hVm, -, hVmean, hVae⟩ := hN₂ n hn₂ π ({c} : Finset (RoadCopy (Bool × ℤ)))
      (copyNominal g n c lo) (fun _ => lo) (fun _ => hi) (by simp)
      (by
        intro c' hc'
        rw [Finset.mem_singleton] at hc'
        rw [hc']
        refine ⟨by simp only [hlo, hhi]; linarith, fun t ht => ?_⟩
        refine (norm_abCoord_copyNominal_sub_le g n c ht).trans ?_
        simp only [hlo, hhi]; linarith)
    have hslopeM : ∀ i : ℤ, Measurable (fun w : World π.U (Bool × ℤ) => periodSlope π c w i) :=
      fun i =>
      (copyQuantities_measurable P F hPF p hp hMoment hAtom μ hμ f g n π c 0 i).2.2.2.1
    have hslopeI : ∀ i : ℤ, ∫⁻ x, ENNReal.ofReal |periodSlope π c x i| ∂(worldLaw P π.U (Bool × ℤ))
      ≤
        ENNReal.ofReal (C₁ * π.value) := fun i => hN₁ n hn₁ π c i
    refine ⟨majorant π S rObs K (π.value + (n : ℝ) ^ (9 / 10 : ℝ)) b ℓ V,
      measurable_majorant hslopeM hVm, ?_, ?_⟩
    · refine cutControl_le_majorant ?_
      filter_upwards [hVae] with x hx
      simp only [Finset.mem_singleton, forall_eq] at hx
      exact hx
    · exact lintegral_majorant_le hmp hslopeM hβ hC₁.le hslopeI ha hVm hC₂.le hVmean
  refine ⟨fun ℓ => ?_, fun t ht => ?_⟩
  · obtain ⟨T, -, hle, hmean⟩ := hmajor ℓ
    exact (lintegral_mono_ae hle).trans hmean
  · exact cutExcess_tail hPF π hn₃ S rObs K H m _ b hgood hmajor hm ht

end AhlbergHoffman.Strict.Improvement.CutTailAux
