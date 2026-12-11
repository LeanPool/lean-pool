/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringActualMixedMoments
public import LeanPool.C173.C173NativeSpringActualCrossQuarticPosterior
public import LeanPool.C173.C173NativeProfileFourTrapQuarticCovarianceZero
public import LeanPool.C173.C173NativeProfileFourClockPolynomialProduct
import LeanPool.C173.C173Call44NativeFubiniCandidate
public import LeanPool.C173.C173NativeSpringCommonSecondLog
public import LeanPool.C173.C173NativeProfileE2ExactWord
import LeanPool.C173.C173NativeSpringActualMixedRootDecomposition
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The exact original mixed root word is annihilated by four probes -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38 C173.Call40 C173.Call47 C173.Hierarchy
open C173.StaticEq30 (pairSimpleGraph pairStiffness_eq_harmonicGraphMatrix)

private theorem four_mixed_cast_path {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K K' : Site → Site → ℝ} {T : ℝ}
    (e : K = K') (p : GibbsQuarticPath P K 0 0 T) (hi : p.InitialNoiseIndependent)
    (H : ℝ≥0) :
    let q : GibbsQuarticPath P K' 0 0 T :=
      cast (congrArg (fun M ↦ GibbsQuarticPath P M 0 0 T) e) p
    q.InitialNoiseIndependent ∧ q.stateSegment H = p.stateSegment H := by
  subst K'
  exact ⟨hi, rfl⟩

/-- The literal original harmonic mixed [a,u] root, on the original
observed probability law, pairs to zero with the measured four bridge
witness. The physical cross action, translated dark covariance, partition
normalizer and root first-score product are all retained. -/
theorem nativeProfile_four_probe_actual_mixed_root_zero
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph G) α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a b c : Fin 4 → Horizon (H : ℝ))
    (hab : ∀ i, (a i : ℝ) ≤ b i) (hbc : ∀ i, (b i : ℝ) ≤ c i)
    (hsep : ∀ i j, i < j → (c i : ℝ) ≤ a j) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α κ
    let μ := P.map (path.stateSegment H)
    let ν := homogeneousObservedLaw (H := H) path
    let W := nativeProfileFourBridgeProbe α a b c
    NativeProbeZero ν W (nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T
      [(1, 0, 0), (0, 0, 1)] (α, κ, 0)) := by
  let Γ := pairSimpleGraph G
  let K := harmonicGraphMatrix Γ α κ
  let X := path.stateSegment H
  let μ := P.map X
  let obs : StatePath Site H → Call34.BrightPath H := Call34.observe
  let ν := homogeneousObservedLaw (H := H) path
  let W := nativeProfileFourBridgeProbe α a b c
  let θ : NativeGraphParams := (α, κ, 0)
  let da : NativeGraphParams := (1, 0, 0)
  let du : NativeGraphParams := (0, 0, 1)
  let F word := nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T word θ
  let S (d : NativeGraphParams) (x : StatePath Site H) :=
    nativeGraphActionSlope Γ H.coe_nonneg x K T θ d
  let Z word := nativeGraphPartitionRatio Γ T word θ
  let ζ := Z [da, du]-Z [da] * Z [du]
  let C (x : StatePath Site H) := nativeGraphActionCross Γ H.coe_nonneg x T du da
  let D := P.map (Call34.darkProject ∘ X)
  let D₀ := Call34.shiftedDarkKernel D (0 : Call34.BrightPath H)
  let CY (y : Call34.BrightPath H) := ∫ x, C x ∂Call34.shiftedDarkKernel D y
  let CV (y : Call34.BrightPath H) :=
    cov[fun x => S da (x + Call34.brightLift y), fun x => S du (x + Call34.brightLift y);D₀]
  have eK : (pairStiffness G α κ : Site → Site → ℝ) = K :=
    pairStiffness_eq_harmonicGraphMatrix G α κ
  let sh : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T :=
    cast (congrArg (fun M : Site → Site → ℝ => GibbsQuarticPath P M 0 0 T) eK.symm) path
  have hsh : sh.InitialNoiseIndependent := (four_mixed_cast_path eK.symm path hind H).1
  have es : sh.stateSegment H = X := (four_mixed_cast_path eK.symm path hind H).2
  have hK : (pairStiffness G α κ).PosDef := by
    rw [eK]
    exact harmonicGraphMatrix_posDef Γ hα hκ
  let SA (y : Call34.BrightPath H) := nativeProfileTrapScoreOnPath α T y
  let SG (y : Call34.BrightPath H) := nativeProfileE1Score α κ T y
  have observed : ∀ᵐ y ∂ν, F [da, du] y =
      (SG y * SA y) / 4 + (CY y + CV y - ζ) / 2 := by
    have decomposition := native_spring_actual_mixed_root_decomposition (P := P) G hα hκ hT
      path hind hH
    exact decomposition
  have h16 : Fintype.card Site = 16 := by norm_num [Site]
  have hYCov := nativeProfile_four_probe_actual_trap_quartic_covariance_zero G hα hκ hκ hT hK
    path sh hind hsh hH a b c hab hbc hsep
  dsimp only at hYCov
  rw [es] at hYCov
  have hCV : NativeProbeZero ν W CV := hYCov
  have hV (n : ℕ) : NativeProbeZero ν W (fun y ↦ nativeProfileReadoutPower y n) := by
    let : IsFiniteMeasure (vertexTimeMeasure H .trace) := Call44.vertex_time_finite H .trace
    have hh := nativeProfile_four_probe_low_slot_clock_zero (τ := vertexTimeMeasure H .trace)
      Γ h16 hα hκ hT path hind hH a b c hab hbc hsep
      (fun (_ : Unit) (t : Horizon (H : ℝ)) ↦ t) (fun _ ↦ measurable_id) (List.replicate n ())
      (by decide) (fun _ ↦ 1) measurable_const 1 (fun _ ↦ by simp)
    have rep (s : ℝ) (m : ℕ) :
      Call29.occurrenceProduct (fun _ : Unit ↦ s) (List.replicate m ()) = s ^ m := by
      induction m with
      | zero => rfl
      | succ m ih => rw [List.replicate_succ, Call29.occurrenceProduct, ih, pow_succ']
    simpa only [rep, one_mul, nativeProfileReadoutPower] using hh
  let : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ obs
  obtain ⟨hW, hW0⟩ := nativeProfile_four_bridge_observed_memLp_centered Γ h16 hα hκ hT path hind
    hH a b c hab hbc hsep
  have hI : Integrable W ν := hW.integrable (by norm_num)
  let v := nativeProfileDarkVariance α κ T
  let τ := ∫ _ : Horizon (H : ℝ), (1 : ℝ) ∂vertexTimeMeasure H .force
  let d₄ : ℝ := -(16/(2 * T))/(16 : ℝ) ^ 4
  let d₂ : ℝ := -(16/(2 * T)) * (6 * v/16 ^ 2)
  let d₀ : ℝ := -(16/(2 * T)) * (3 * v ^ 2 * τ)
  have hCY : NativeProbeZero ν W CY := by
    have p := (((hV 4).const_mul d₄).add ((hV 2).const_mul d₂)).add (NativeProbeZero.const
      hI hW0 d₀)
    refine p.ae_congr (Eventually.of_forall fun y ↦ ?_)
    have eq := (native_spring_actual_cross_quartic_posterior_one_slot G hα hκ hT sh hsh hH y).2
    dsimp only at eq
    rw [es] at eq
    change CY y = -(16/(2 * T)) * (nativeProfileReadoutPower y 4/16 ^ 4+
      (6 * v/16 ^ 2) * nativeProfileReadoutPower y 2 + 3 * v ^ 2 * τ) at eq
    change d₄ * nativeProfileReadoutPower y 4 + d₂ * nativeProfileReadoutPower y 2 + d₀ = CY y
    rw [eq]
    dsimp only [d₄, d₂, d₀]
    ring
  have hProd := nativeProfile_four_probe_clock_polynomial_product_zero Γ h16 hα hκ hT path hind
    hH a b c hab hbc hsep (nativeProfile_quartic_score_clock_polynomial (H := H) α κ T)
    (nativeProfile_trap_score_clock_polynomial (H := H) α T)
  have hZ := NativeProbeZero.const hI hW0 (-ζ)
  have all := (hProd.const_mul (1/4)).add (((hCY.add hCV).add hZ).const_mul (1/2))
  apply all.ae_congr
  filter_upwards [observed] with y e
  change (1/4) * (SG y * SA y) + (1/2) * (CY y + CV y + -ζ) = F [da, du] y
  rw [e]
  ring

end C173.SpringBridge
