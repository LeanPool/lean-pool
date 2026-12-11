/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringTwoBridgeWitnessL2
public import LeanPool.C173.C173NativeOffDiagonalRootHilbert
public import LeanPool.C173.C173NativeProfileFourProbeHilbert
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # C173 Native Spring Paired Native B6 Derivative -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call47
open C173.Call45 (stiffnessShiftSize)

/-- The true native common-reference B6 [u,u] word along the real spring
segment differentiates against the original fixed measured bridge witness.
The coefficient is the exact head-insertion word [k,u,u]; no Schwarz
permutation and no derivative of a product of L² functions are used. -/
theorem native_spring_actual_paired_quartic_second_word_derivative
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T amin U ρ klo khi : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (hmin : 0 < amin) (hU : 0 ≤ U) (hρ : 0 ≤ ρ)
    {H : ℝ≥0} (hH : 0 < H) {s : Set NativeGraphParams}
    (hsk : IsCompact s) (hsn : s.Nonempty)
    (hBox : ∀ θ ∈ s, amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 ∧ θ.2.2 ≤ U)
    (hNear : ∀ θ ∈ s, stiffnessShiftSize (harmonicGraphMatrix G α κ)
      (harmonicGraphMatrix G θ.1 θ.2.1) ≤ ρ)
    (hMoment : 2 * (((ρ + 2 * absEntries (harmonicGraphMatrix G α κ) * ρ + ρ ^ 2) / (4 * T)) *
      ((H : ℝ) + 2)) < α / (2 * T))
    (hkl : klo < κ) (hkh : κ < khi)
    (hSegment : ∀ k ∈ Icc klo khi, (α, k, 0) ∈ s)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) (a b c p q r : Horizon (H : ℝ)) :
    let μ := P.map (path.stateSegment H)
    let Y (w : Ω) := Call34.observe (path.stateSegment H w)
    let U₁ := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
    let U₂ := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
    let W (w : Ω) := (U₁ w ^ 2-Var[U₁;P]) * (U₂ w ^ 2-Var[U₂;P])
    let F word k := nativeGraphConditionalMixedRootJet G H.coe_nonneg μ
      (harmonicGraphMatrix G α κ) T word (α, k, 0)
    HasDerivAt (fun k => ∫ w, W w * F [(0, 0, 1), (0, 0, 1)] k (Y w) ∂P)
      (∫ w, W w * F [(0, 1, 0), (0, 0, 1), (0, 0, 1)] κ (Y w) ∂P) κ := by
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
  let base : NativeGraphParams := (α, 0, 0)
  let v : NativeGraphParams := (0, 1, 0)
  let u : NativeGraphParams := (0, 0, 1)
  have coord (k : ℝ) : base + k • v = (α, k, 0) := by
    change (α + k * 0, 0 + k * 1, 0 + k * 0) = _
    simp
  have hs (k : ℝ) (hk : k ∈ Icc klo khi) : base + k • v ∈ s := by
    rw [coord]
    exact hSegment k hk
  have ht : κ ∈ Icc klo khi := ⟨hkl.le, hkh.le⟩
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
  obtain ⟨hQ, _, deriv⟩ := strong
  let L : Lp ℝ 2 ν →L[ℝ] ℝ := nativeProfileWitnessFunctional hD
  let Pword (word : List NativeGraphParams) (k : ℝ) : ℝ :=
    ∫ w, W w * F word (α, k, 0) (Y w) ∂P
  have read (word : List NativeGraphParams) (k : ℝ) (hk : k ∈ Icc klo khi) :
      L ((hQ word (base + k • v)).toLp (A word (base + k • v))) = Pword word k := by
    rw [show L ((hQ word (base + k • v)).toLp (A word (base + k • v))) =
      ∫ y, D y * ((hQ word (base + k • v)).toLp (A word (base + k • v))) y ∂ν from
      nativeProfile_witness_functional_integral hD _]
    calc
      _ = ∫ y, D y * F word (α, k, 0) y ∂ν := by
        apply integral_congr_ae
        filter_upwards [(hQ word (base + k • v)).coeFn_toLp] with y hy
        rw [hy]
        simp only [A, ite_eq_left (hs k hk)]
        rw [coord]
      _ = Pword word k := by
        have hF : Measurable (F word (α, k, 0)) :=
          measurable_nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K₀ T word (α, k, 0)
        have er : (∫ y, springBridgeWitnessOnObserved (P.map Y) α a b c p q r y*
            F word (α, k, 0) y ∂(P.map Y)) = Pword word k :=
          (actual_spring_bridge_pair_pushforward Y hY α a b c p q r
            (F word (α, k, 0)) hF).2
        dsimp only [D]
        rw [qeq]
        exact er
  have dL := (deriv [u, u] base v (Icc klo khi) (convex_Icc _ _) hs κ ht).hasDerivAt
    (Icc_mem_nhds hkl hkh)
  have dPair := (L.hasFDerivAt).comp_hasDerivAt κ dL
  change HasDerivAt (fun k => L ((hQ [u, u] (base + k • v)).toLp (A [u, u] (base + k • v))))
    (L ((hQ [v, u, u] (base + κ • v)).toLp (A [v, u, u] (base + κ • v)))) κ at dPair
  rw [read [v, u, u] κ ht] at dPair
  change HasDerivAt (Pword [u, u]) (Pword [v, u, u] κ) κ
  refine dPair.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hkl hkh] with k hk
  exact (read [u, u] k hk).symm

end C173.SpringBridge
