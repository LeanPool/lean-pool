/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringPairedNativeB6Derivative

/-! # C173 Native Spring Paired B6 Word Integrable -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call47
open C173.Call45 (stiffnessShiftSize)

/-- Fixed original bridge-pair integrability of each measured B6 word in
its actual compact native parameter chart. -/
theorem native_spring_actual_paired_B6_word_integrable
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T amin U ρ : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (hmin : 0 < amin) (hU : 0 ≤ U) (hρ : 0 ≤ ρ)
    {H : ℝ≥0} (hH : 0 < H) {s : Set NativeGraphParams}
    (hsk : IsCompact s) (hsn : s.Nonempty)
    (hBox : ∀ θ ∈ s, amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 ∧ θ.2.2 ≤ U)
    (hNear : ∀ θ ∈ s, stiffnessShiftSize (harmonicGraphMatrix G α κ)
      (harmonicGraphMatrix G θ.1 θ.2.1) ≤ ρ)
    (hMoment : 2 * (((ρ + 2 * absEntries (harmonicGraphMatrix G α κ) * ρ + ρ ^ 2) / (4 * T)) *
      ((H : ℝ) + 2)) < α / (2 * T))
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) (a b c p q r : Horizon (H : ℝ))
    (word : List NativeGraphParams) (θ : NativeGraphParams) (hθ : θ ∈ s) :
    let μ := P.map (path.stateSegment H)
    let Y (w : Ω) := Call34.observe (path.stateSegment H w)
    let U₁ := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
    let U₂ := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
    let W (w : Ω) := (U₁ w ^ 2-Var[U₁;P]) * (U₂ w ^ 2-Var[U₂;P])
    let F := nativeGraphConditionalMixedRootJet G H.coe_nonneg μ
      (harmonicGraphMatrix G α κ) T word θ
    Integrable (fun w => W w * F (Y w)) P := by
  classical
  let μ := P.map (path.stateSegment H)
  let Y (w : Ω) := Call34.observe (path.stateSegment H w)
  let Obs : StatePath ι H → Call34.BrightPath H := Call34.observe
  let ν := μ.map Obs
  let K₀ := harmonicGraphMatrix G α κ
  let U₁ := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
  let U₂ := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
  let W (w : Ω) := (U₁ w ^ 2-Var[U₁;P]) * (U₂ w ^ 2-Var[U₂;P])
  let D := springBridgeWitnessOnObserved ν α a b c p q r
  let F := nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K₀ T
  let A (word : List NativeGraphParams) (θ : NativeGraphParams) (y : Call34.BrightPath H) :=
    if θ ∈ s then F word θ y else 0
  have hObs : Measurable Obs :=
    (ContinuousMap.continuous_postcomp unweightedReadout).measurable
  have hX := path.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH)
  have hY : AEMeasurable Y P := hObs.comp_aemeasurable hX
  have qeq : ν = P.map Y := hObs.aemeasurable.map_map_of_aemeasurable hX
  have hD : MemLp D 2 ν := by
    dsimp only [D]
    rw [qeq]
    exact actual_original_two_bridge_witness_memLp G h16 hα hκ hT path hind hH a b c p q r
  have strong := nativeGraphConditionalMixedRootJet_strong_joint G hα hκ hT hmin hU hρ
    hH hsk hsn hBox hNear hMoment path hind
  change ∃ hQ : ∀ word θ, MemLp (A word θ) 2 ν,
    (∀ word, ContinuousOn (fun θ => (hQ word θ).toLp (A word θ)) s) ∧
    (∀ (word : List NativeGraphParams) (e d : NativeGraphParams) (q₀ : Set ℝ),
      Convex ℝ q₀ → (∀ t ∈ q₀, e + t • d ∈ s) → ∀ t ∈ q₀,
      HasDerivWithinAt (fun z : ℝ => (hQ word (e + z • d)).toLp (A word (e + z • d)))
        ((hQ (d::word) (e + t • d)).toLp (A (d::word) (e + t • d))) q₀ t) at strong
  obtain ⟨hQ, _⟩ := strong
  have hF : MemLp (F word θ) 2 ν := by
    simpa only [A, ite_eq_left hθ] using hQ word θ
  have iDW : Integrable (fun y => D y * F word θ y) ν := hD.integrable_mul hF
  have hm : Measurable (F word θ) :=
    measurable_nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K₀ T word θ
  have e := (actual_spring_bridge_pair_pushforward Y hY α a b c p q r (F word θ) hm).1
  have iMap : Integrable (fun y => springBridgeWitnessOnObserved (P.map Y) α a b c p q r y *
      F word θ y) (P.map Y) := by
    dsimp only [D] at iDW
    rwa [qeq] at iDW
  exact e.mp iMap

end C173.SpringBridge
