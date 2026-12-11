/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173HarmonicGraphMasterBox
public import LeanPool.C173.C173NativeProfileActualTheorem6FixedBox

/-! The native fixed-window Theorem 6 with its numerical box supplied internally. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal InnerProductSpace

namespace C173.Call47

open Pathwise RootDensity Hierarchy RookPath C173.SpringBridge
open Call38 (PairGraph)
open C173.StaticEq30 (pairSimpleGraph)
open Call45 (stiffnessShiftSize)

/-- The common numerical master rectangle for the literal Rook–Shrikhande pair. -/
theorem nativeProfile_masterBox_exists {α κ T : ℝ} {H : ℝ≥0}
    (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T) :
    let K (G : PairGraph) (a k : ℝ) := harmonicGraphMatrix (pairSimpleGraph G) a k
    ∃ amin U ρ alo ahi klo khi : ℝ,
      0 < amin ∧ 0 < U ∧ 0 < ρ ∧ ρ < α / 4 ∧
      alo < α ∧ α < ahi ∧ klo < κ ∧ κ < khi ∧
      let s := nativeGraphRectangle (alo, klo, 0) (ahi, khi, U)
      (∀ θ ∈ s, amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 ∧ θ.2.2 ≤ U) ∧
      (∀ G : PairGraph, ∀ θ ∈ s,
        stiffnessShiftSize (K G α κ) (K G θ.1 θ.2.1) ≤ ρ) ∧
      (∀ G : PairGraph,
        2 * (((ρ + 2 * absEntries (K G α κ) * ρ + ρ ^ 2) / (4 * T)) *
          ((H : ℝ) + 2)) < α / (2 * T)) := by
  let : Fintype PairGraph :=
    ⟨{PairGraph.rook, PairGraph.shrikhande}, fun G ↦ by cases G <;> simp⟩
  let : ∀ G : PairGraph, DecidableRel (pairSimpleGraph G).Adj :=
    C173.StaticEq30.instDecidablePairAdj
  simpa only [nativeGraphRectangle, absEntries] using
    harmonicGraphMasterBox_exists pairSimpleGraph (H := H) hα hκ hT

/-- At every positive baseline and fixed positive window, there is a master
rectangle and a positive search radius for the native physical families. On
each search box within that radius, the infimum over all physical competitors
has the exact positive three-column Hellinger residual limit. -/
theorem nativeProfile_actual_theorem6
    {ΩR ΩS Ωh ΩRu ΩSu : Type}
    [MeasurableSpace ΩR] [MeasurableSpace ΩS] [MeasurableSpace Ωh]
    [MeasurableSpace ΩRu] [MeasurableSpace ΩSu]
    {P : Measure ΩR} {Q : Measure ΩS} {L : Measure Ωh} {PR : Measure ΩRu} {QS : Measure ΩSu}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure L]
    [IsProbabilityMeasure PR] [IsProbabilityMeasure QS]
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T)
    {H : ℝ≥0} (hH : 0 < H)
    (R : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph .rook) α κ) 0 0 T)
    (S : GibbsQuarticPath Q (harmonicGraphMatrix (pairSimpleGraph .shrikhande) α κ) 0 0 T)
    (hR : R.InitialNoiseIndependent) (hS : S.InitialNoiseIndependent)
    (har : ∀ a k : ℝ, 0 < a → 0 ≤ k →
      GibbsQuarticPath L (harmonicGraphMatrix (pairSimpleGraph .shrikhande) a k) 0 0 T)
    (hiHar : ∀ a k ha hk, (har a k ha hk).InitialNoiseIndependent)
    (Ru : ∀ g : ℝ, 0 < g → GibbsQuarticPath PR (harmonicGraphMatrix (pairSimpleGraph .rook) α κ)
      (fun _ ↦ g) 0 T)
    (Su : ∀ θ : NativeGraphParams, 0 < θ.1 → 0 ≤ θ.2.1 → 0 ≤ θ.2.2 →
      GibbsQuarticPath QS (harmonicGraphMatrix (pairSimpleGraph .shrikhande) θ.1 θ.2.1)
        (fun _ ↦ θ.2.2) 0 T) :
    ∃ amin U alo ahi klo khi : ℝ,
      0 < amin ∧ 0 < U ∧ alo < α ∧ α < ahi ∧ klo < κ ∧ κ < khi ∧
      (∀ θ ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, U),
        amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 ∧ θ.2.2 ≤ U) ∧
      let Γ := pairSimpleGraph .shrikhande
      let K₀ := harmonicGraphMatrix Γ α κ
      let μ := Q.map (S.stateSegment H)
      let ν := homogeneousObservedLaw (H := H) S
      let master := nativeGraphRectangle (alo, klo, 0) (ahi, khi, U)
      let q₄ := nativePathFourth (H := H) R S
      let J (w : List NativeGraphParams) (θ : NativeGraphParams) (y : Call34.BrightPath H) : ℝ :=
        @ite ℝ (θ ∈ master) (Classical.propDecidable _)
          (nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K₀ T w θ y) 0
      ∃ (hJ : ∀ w θ, MemLp (J w θ) 2 ν) (hq : MemLp q₄ 2 ν),
        let x : NativeGraphParams := (α, κ, 0)
        let B w θ := (hJ w θ).toLp (J w θ)
        let A := B [nativeGraphBasis 0] x
        let U₀ := B [nativeGraphBasis 2] x
        let K := (1/2 : ℝ) • B [nativeGraphBasis 2, nativeGraphBasis 2, nativeGraphBasis 1] x -
          (3 * nativeProfileDarkSpringSlope α κ T) • B [nativeGraphBasis 2, nativeGraphBasis 0] x
        let q := (1/2 : ℝ) • hq.toLp q₄
        let lawR (g : ℝ) := if hg : 0 < g then homogeneousObservedLaw (H := H) (Ru g hg) else ν
        let lawS (θ : NativeGraphParams) := if ht : 0 < θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 then
          homogeneousObservedLaw (H := H) (Su θ ht.1 ht.2.1 ht.2.2) else ν
        ∃ δ > 0, ∀ (al ah kl kh u : ℝ),
          α-δ ≤ al → al < α → α < ah → ah ≤ α + δ →
          κ-δ ≤ kl → kl < κ → κ < kh → kh ≤ κ + δ → 0 < u → u ≤ δ →
          let s := nativeGraphRectangle (al, kl, 0) (ah, kh, u)
          let Cost (g : ℝ) := sInf (Set.range fun θ : s ↦ hierarchySquaredHellinger ν (lawR
            g) (lawS θ.val)/g ^ 8)
          ∃ z : ℝ × ℝ × ℝ,
            let m := ‖q-nativeProfileNuisance A U₀ K z‖
            0 < m ∧ (∀ w, m ≤ ‖q-nativeProfileNuisance A U₀ K w‖) ∧
              Tendsto Cost (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (m ^ 2)) ∧
              ∀ᶠ g in 𝓝[Ioi (0 : ℝ)] 0, m ^ 2/2 < Cost g := by
  have hMaster := nativeProfile_masterBox_exists (H := H) hα hκ hT
  rcases hMaster with ⟨amin, U, ρ, alo, ahi, klo, khi, hmin, hU, hρ, hρsmall, hal, hah, hkl, hkh,
    hBox, hNear, hMoment⟩
  refine ⟨amin, U, alo, ahi, klo, khi, hmin, hU, hal, hah, hkl, hkh, hBox, ?_⟩
  exact nativeProfile_actual_theorem6_fixed_box
    (amin := amin) (U := U) (ρ := ρ) (H := H)
    (alo := alo) (ahi := ahi) (klo := klo) (khi := khi)
    hα hκ hT hmin hU hρ.le hρsmall hH hal hah hkl hkh
    hBox hNear hMoment R S hR hS har hiHar Ru Su

end C173.Call47
