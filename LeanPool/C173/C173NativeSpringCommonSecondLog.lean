/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringSecondReference
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # True reference transport of the first two quartic words -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call47
open C173.Call38 (PairGraph Site)
open C173.StaticEq30 (pairSimpleGraph)
open C173.Call45 (stiffnessShiftSize)

variable {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
  {P : Measure Ω} {P' : Measure Ω'} {P'' : Measure Ω''}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure P'']

/-- The three literal native root words determine the normalized
second log coefficient at any harmonic axis where the native
empty density word is one. -/
theorem native_spring_log_second_root_readback {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {H : ℝ} (hH : 0 ≤ H)
    (μ : Measure (StatePath ι H)) [IsFiniteMeasure μ] (K : ι → ι → ℝ)
    (T : ℝ) (θ d : NativeGraphParams) (y : Call34.BrightPath H)
    (h : nativeGraphConditionalMixedRootJet G hH μ K T [] θ y = 1) :
    let R w := nativeGraphConditionalMixedJet G hH μ K T w θ y
    let F w := nativeGraphConditionalMixedRootJet G hH μ K T w θ y
    (R [d, d]-R [d] ^ 2)/2 = F [d, d]-(F [d]) ^ 2 := by
  let R w := nativeGraphConditionalMixedJet G hH μ K T w θ y
  let F w := nativeGraphConditionalMixedRootJet G hH μ K T w θ y
  have hr : R [] = 1 := by
    rw [nativeGraphConditionalMixedRootJet_nil] at h
    change √(R []) = 1 at h
    have hpos : 0 < √(R []) := by rw [h]; exact zero_lt_one
    have hn := Real.sqrt_pos.mp hpos
    nlinarith [Real.sq_sqrt hn.le]
  have f (w : List NativeGraphParams) : F w =
      (NativeMixedScorePoly.observedScore w).eval (fun _ => 0) (fun _ _ => 0) R := by
    unfold F nativeGraphConditionalMixedRootJet
    change √(R []) * (NativeMixedScorePoly.observedScore w).eval _ _ (fun j => R j/R []) = _
    simp only [hr, Real.sqrt_one, div_one, one_mul]
  change (R [d, d]-R [d] ^ 2)/2 = F [d, d]-(F [d]) ^ 2
  simp only [f, NativeMixedScorePoly.observedScore, NativeMixedScorePoly.diff,
    NativeMixedScorePoly.eval]
  ring

/-- Exact entire second log coefficient at spring k, on the reference
viewed from the old harmonic spring κ, with original actions averaged
under the actual native posterior at k. The two observed measures
coincide, not the full-state harmonic path laws. -/
theorem native_spring_common_observed_second_log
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
    let K' := harmonicGraphMatrix Γ α k
    let μ := P.map (path.stateSegment H)
    let μ' := P'.map (shifted.stateSegment H)
    let obs : StatePath Site H → Call34.BrightPath H := Call34.observe
    let ν := μ.map obs
    let A (x : StatePath Site H) := physicalActionA K' T H (extendPath H.coe_nonneg x)
    let B (x : StatePath Site H) := physicalActionB T H (extendPath H.coe_nonneg x)
    let Z₁ := nativeGraphPartitionRatio Γ T [(0, 0, 1)] (α, k, 0)
    let Z₂ := nativeGraphPartitionRatio Γ T [(0, 0, 1), (0, 0, 1)] (α, k, 0)
    let R w := nativeGraphConditionalMixedJet Γ H.coe_nonneg μ K T w (α, k, 0)
    ∀ᵐ y ∂ν, let η := condDistrib id obs μ' y
      (R [(0, 0, 1), (0, 0, 1)] y-(R [(0, 0, 1)] y) ^ 2)/2 =
        -(∫ x, B x ∂η) + (1/2) * Var[A;η]-(1/2) * (Z₂-Z₁ ^ 2) := by
  let Γ := pairSimpleGraph G
  let K := harmonicGraphMatrix Γ α κ
  let K' := harmonicGraphMatrix Γ α k
  let μ := P.map (path.stateSegment H)
  let μ' := P'.map (shifted.stateSegment H)
  let obs : StatePath Site H → Call34.BrightPath H := Call34.observe
  let ν := μ.map obs
  let d : NativeGraphParams := (0, 0, 1)
  let F y w := nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T w (α, k, 0) y
  let G' y w := nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ' K' T w (α, k, 0) y
  have hQ : μ'.map obs = ν := native_harmonic_observation_law_eq Γ Γ rfl hα hk hκ hT
    shifted path hshifted hind hH
  have hEq (w : List NativeGraphParams) (hw : w ∈ ([[], [d], [d, d]] : List (List
    NativeGraphParams))) :
      (fun y => F y w) =ᵐ[ν] fun y => G' y w :=
    native_spring_quartic_two_word_reference_ae G hα hκ hk hT hU hρ hρsmall hNear hH hMoment
      path shifted hind hshifted targets w hw
  have hL := native_spring_actual_observed_second_log G hα hk hT shifted hshifted hH
  change ∀ᵐ y ∂μ'.map obs, _ at hL
  rw [hQ] at hL
  dsimp only
  filter_upwards [hEq [] (by simp), hEq [d] (by simp), hEq [d, d] (by simp), hL] with y h0 h1 h2 hL
  have g0 : G' y [] = 1 := by
    calc
      _ = √(nativeGraphConditionalMixedJet Γ H.coe_nonneg μ' K' T [] (α, k, 0) y) :=
        nativeGraphConditionalMixedRootJet_nil Γ H.coe_nonneg μ' K' T (α, k, 0) y
      _ = √(1 : ℝ) := congrArg Real.sqrt
        (native_spring_original_base_density Γ H.coe_nonneg μ' hα hk hT y)
      _ = 1 := Real.sqrt_one
  have f0 : F y [] = 1 := h0.trans g0
  have A := native_spring_log_second_root_readback Γ H.coe_nonneg μ K T (α, k, 0) d y f0
  have B := native_spring_log_second_root_readback Γ H.coe_nonneg μ' K' T (α, k, 0) d y g0
  exact A.trans ((congrArg₂ (fun a b : ℝ => a-b ^ 2) h2 h1).trans (B.symm.trans hL))

end C173.SpringBridge
