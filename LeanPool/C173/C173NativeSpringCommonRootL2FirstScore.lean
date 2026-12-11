/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringCommonSecondLog
public import LeanPool.C173.C173NativeProfileE1ExactWord

/-! # C173 Native Spring Common Root L2 First Score -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38 C173.Call47
open C173.StaticEq30 (pairSimpleGraph)
open C173.Call45 (stiffnessShiftSize)

/-- Same-reference actual first native root word and second log word
at every admitted nearby physical κ-axis point. The baseline density
is one against the same true observed law despite moving the dark
spring. This is the exact native B6→L2/squared-first-score readback. -/
theorem native_spring_common_root_L2_and_first_score
    {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {P : Measure Ω} {P' : Measure Ω'} {P'' : Measure Ω''}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure P'']
    (G : PairGraph) {α κ k T U ρ : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hk : 0 ≤ k) (hT : 0 < T) (hU : 0 < U)
    (hρ : 0 ≤ ρ) (hρsmall : ρ < α / 4)
    (hNear : stiffnessShiftSize (harmonicGraphMatrix (pairSimpleGraph G) α κ)
      (harmonicGraphMatrix (pairSimpleGraph G) α k) ≤ ρ)
    {H : ℝ≥0} (hH : 0 < H)
    (hMoment : 2 * (((ρ + 2 * absEntries (harmonicGraphMatrix (pairSimpleGraph G) α κ) * ρ +
      ρ ^ 2) / (4 * T)) *
      ((H : ℝ) + 2)) < α / (2 * T))
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph G) α κ) 0 0 T)
    (shifted : GibbsQuarticPath P' (harmonicGraphMatrix (pairSimpleGraph G) α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) (hshifted : shifted.InitialNoiseIndependent)
    (targets : ∀ u : ℝ, 0 ≤ u →
      GibbsQuarticPath P'' (harmonicGraphMatrix (pairSimpleGraph G) α k) (fun _ ↦ u) 0 T) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α κ
    let μ := P.map (path.stateSegment H)
    let obs : StatePath Site H → Call34.BrightPath H := Call34.observe
    let R w := nativeGraphConditionalMixedJet Γ H.coe_nonneg μ K T w (α, k, 0)
    let F w := nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T w (α, k, 0)
    ∀ᵐ y ∂μ.map obs,
      F [] y = 1 ∧ F [(0, 0, 1)] y = (1/2) * nativeProfileE1Score α k T y ∧
      (R [(0, 0, 1), (0, 0, 1)] y-(R [(0, 0, 1)] y) ^ 2)/2 =
        F [(0, 0, 1), (0, 0, 1)] y-(F [(0, 0, 1)] y) ^ 2 := by
  let Γ := pairSimpleGraph G
  let K := harmonicGraphMatrix Γ α κ
  let K' := harmonicGraphMatrix Γ α k
  let μ := P.map (path.stateSegment H)
  let μ' := P'.map (shifted.stateSegment H)
  let obs : StatePath Site H → Call34.BrightPath H := Call34.observe
  let ν := μ.map obs
  let d : NativeGraphParams := (0, 0, 1)
  let R w := nativeGraphConditionalMixedJet Γ H.coe_nonneg μ K T w (α, k, 0)
  let F w := nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T w (α, k, 0)
  let G' w := nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ' K' T w (α, k, 0)
  have hQ : μ'.map obs = ν := native_harmonic_observation_law_eq Γ Γ rfl hα hk hκ hT
    shifted path hshifted hind hH
  have E (w : List NativeGraphParams) (hw : w ∈ ([[], [d], [d, d]] : List (List
    NativeGraphParams))) :
      F w =ᵐ[ν] G' w :=
    native_spring_quartic_two_word_reference_ae G hα hκ hk hT hU hρ hρsmall hNear hH hMoment
      path shifted hind hshifted targets w hw
  have e1 := nativeProfile_E1_quartic_root_word G hα hk hT hH shifted hshifted
  change G' [d] =ᵐ[μ'.map obs] fun y => (1/2) * nativeProfileE1Score α k T y at e1
  rw [hQ] at e1
  change ∀ᵐ y ∂ν, F [] y = 1 ∧
    F [d] y = (1/2) * nativeProfileE1Score α k T y ∧
    (R [d, d] y-(R [d] y) ^ 2)/2 = F [d, d] y-(F [d] y) ^ 2
  filter_upwards [E [] (by simp), E [d] (by simp), e1] with y h0 h1 hy
  have g0 : G' [] y = 1 := by
    calc
      _ = √(nativeGraphConditionalMixedJet Γ H.coe_nonneg μ' K' T [] (α, k, 0) y) :=
        nativeGraphConditionalMixedRootJet_nil Γ H.coe_nonneg μ' K' T (α, k, 0) y
      _ = √(1 : ℝ) := congrArg Real.sqrt
        (native_spring_original_base_density Γ H.coe_nonneg μ' hα hk hT y)
      _ = 1 := Real.sqrt_one
  have f0 : F [] y = 1 := h0.trans g0
  exact ⟨f0, h1.trans hy, native_spring_log_second_root_readback Γ H.coe_nonneg μ K T
    (α, k, 0) d y f0⟩

end C173.SpringBridge
