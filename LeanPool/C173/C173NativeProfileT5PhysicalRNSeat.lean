/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileB6T5StrongLpJoin
public import LeanPool.C173.C173NativeOffDiagonalRootRN
public import LeanPool.C173.C173NativeProfileCommonBaseline
import Mathlib.Tactic.Positivity

/-! # Literal physical RN roots and transport on the common observation law -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
namespace C173.Call47

open Pathwise RootDensity
open Call38 (PairGraph Site pairStiffness)
open Call45 (stiffnessShiftSize)
open Hierarchy RookPath

/-- The unchanged original path RN law and nonnegative root travel
across actual equality of harmonic observation laws, not via an
independent likelihood or a change of observations. -/
theorem nativeProfile_original_RN_seat {ι Ω X : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {M : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure M]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) {H : ℝ≥0} (hH : 0 < H)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (θ : NativeGraphParams) (hu : 0 ≤ θ.2.2)
    (hNear : stiffnessShiftSize (harmonicGraphMatrix G α κ)
      (harmonicGraphMatrix G θ.1 θ.2.1) < α / 4)
    (target : GibbsQuarticPath M (harmonicGraphMatrix G θ.1 θ.2.1) (fun _ ↦ θ.2.2) 0 T) :
    let μ := P.map (path.stateSegment H)
    let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    let ν := μ.map obs
    ∀ f : C(Horizon H, ℝ) → ℝ, (f =ᵐ[ν] nativeGraphConditionalMixedRootJet G H.coe_nonneg μ
      (harmonicGraphMatrix G α κ) T [] θ) →
      ((M.map (target.stateSegment H)).map obs).rnDeriv ν =ᵐ[ν] (fun y ↦ ENNReal.ofReal ((f
        y) ^ 2)) ∧ ∀ᵐ y ∂ν, 0 ≤ f y := by
  let K : ι → ι → ℝ := harmonicGraphMatrix G α κ
  let μ := P.map (path.stateSegment H)
  let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  let ν := μ.map obs
  let A := nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K T [] θ
  dsimp only
  intro f hf
  let : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P _
  have hRN := nativeGraphConditionalMixedRootJet_matches_target_rn G θ hα hκ hT hu hNear hH
    path target
  have hPos (y : C(Horizon H, ℝ)) : 0 ≤ A y := by
    change 0 ≤ nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K T [] θ y
    rw [nativeGraphConditionalMixedRootJet_nil]
    exact Real.sqrt_nonneg _
  constructor
  · filter_upwards [hRN, hf] with y hy he
    exact hy.trans (congrArg (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)) he.symm)
  · filter_upwards [hf] with y hy
    exact hy ▸ hPos y

/-- The frozen fourth path coefficient and the strong T5 contrast may be
used directly in either copy of the literally equal original harmonic
observation measure. In particular, the Shrikhande physical B6 chart
can consume the Rook-native T5 target without a new law. -/
theorem nativeProfile_B6_T5_strong_fourth_equal_reference {Ω Ω' X X' : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X] [MeasurableSpace X']
    {P : Measure Ω} {P' : Measure Ω'} {M : Measure X} {M' : Measure X'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure M]
      [IsProbabilityMeasure M']
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H)
    (R' : ∀ u : ℝ, 0 < u → GibbsQuarticPath M (pairStiffness .rook α κ) (fun _ ↦ u) 0 T)
    (S' : ∀ u : ℝ, 0 < u → GibbsQuarticPath M' (pairStiffness .shrikhande α κ) (fun _ ↦ u) 0 T)
    (ν : Measure (Call34.BrightPath H)) (hν : ν = homogeneousObservedLaw (H := H) R) :
    let q := nativePathFourth (H := H) R S
    ∀ (f g : ℝ → Lp ℝ 2 ν),
      (∀ᶠ u in 𝓝[Ioi (0 : ℝ)] 0,
        (positiveWindowLawFamily ν R' u).rnDeriv ν =ᵐ[ν] (fun y ↦ ENNReal.ofReal ((f u y) ^ 2)) ∧
          ∀ᵐ y ∂ν, 0 ≤ f u y) →
      (∀ᶠ u in 𝓝[Ioi (0 : ℝ)] 0,
        (positiveWindowLawFamily ν S' u).rnDeriv ν =ᵐ[ν] (fun y ↦ ENNReal.ofReal ((g u y) ^ 2)) ∧
          ∀ᵐ y ∂ν, 0 ≤ g u y) →
      ∃ hq : MemLp q 2 ν,
        Tendsto (fun u ↦ (u ^ 4)⁻¹ • (f u-g u)) (𝓝[Ioi (0 : ℝ)] 0)
          (𝓝 ((1/2 : ℝ) • hq.toLp q)) := by
  subst ν
  exact nativeProfile_B6_T5_strong_fourth_join hα hκ hT R S hiR hiS hH R' S'

end C173.Call47
