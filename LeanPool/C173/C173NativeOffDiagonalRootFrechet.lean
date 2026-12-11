/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeOffDiagonalRootHilbert
public import LeanPool.C173.C173NativeCoordinateTaylor

/-! # True joint physical half-box regularity of the actual observed root density -/
@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace C173.Call47
open Pathwise RootDensity Call46
open Call45 (stiffnessShiftSize)

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {P : Measure Ω} (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- On the actual compact physical (trap, spring, quartic) rectangle,
the square root of the fixed-law observed Radon–Nikodym representative
has a genuine joint relative Fréchet Taylor family at every finite
order; in particular it is jointly ContDiffOn ℝ 5. The coefficient
fields are the ordered actual mixed conditional root words. No
negative-quartic path law or artificial extension is used. -/
theorem nativeGraphObservedRoot_joint_frechet [IsProbabilityMeasure P]
    {α κ T amin U ρmax : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (hmin : 0 < amin) (hU : 0 ≤ U) (hρmax : 0 ≤ ρmax)
    {H : ℝ≥0} (hH : 0 < H) (lo hi : NativeGraphParams)
    (hsn : (nativeGraphRectangle lo hi).Nonempty)
    (hBox : ∀ θ ∈ nativeGraphRectangle lo hi,
      amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 ∧ θ.2.2 ≤ U)
    (hNear : ∀ θ ∈ nativeGraphRectangle lo hi,
      stiffnessShiftSize (harmonicGraphMatrix G α κ)
        (harmonicGraphMatrix G θ.1 θ.2.1) ≤ ρmax)
    (hMoment : 2 * (((ρmax +
      2 * absEntries (harmonicGraphMatrix G α κ) * ρmax + ρmax ^ 2) / (4 * T)) *
      ((H : ℝ) + 2)) < α / (2 * T))
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) :
    let s := nativeGraphRectangle lo hi
    let K₀ := harmonicGraphMatrix G α κ
    let μ := P.map (path.stateSegment H)
    let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    let ν := μ.map obs
    let Q (w : List NativeGraphParams) (θ : NativeGraphParams) (y : C(Horizon H, ℝ)) : ℝ := by
      classical
      exact if θ ∈ s then nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K₀ T w θ y else 0
    ∃ hQ : ∀ w θ, MemLp (Q w θ) 2 ν,
      (∀ θ ∈ s, ∀ y, Q [] θ y = Real.sqrt
        (nativeGraphConditionalMixedJet G H.coe_nonneg μ K₀ T [] θ y)) ∧
      (∀ N : ℕ, HasFTaylorSeriesUpToOn (N : ℕ) (fun θ ↦ (hQ [] θ).toLp (Q [] θ))
        (nativeGraphCoordinateWordSeries (fun w θ ↦ (hQ w θ).toLp (Q w θ))) s) ∧
      ContDiffOn ℝ 5 (fun θ ↦ (hQ [] θ).toLp (Q [] θ)) s := by
  classical
  have hsk : IsCompact (nativeGraphRectangle lo hi) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨hQ,hC,hD⟩ := nativeGraphConditionalMixedRootJet_strong_joint G hα hκ hT
    hmin hU hρmax hH hsk hsn hBox hNear hMoment path hind
  refine ⟨hQ,?_,?_,?_⟩
  · intro θ hθ y
    let K₀ : ι → ι → ℝ := harmonicGraphMatrix G α κ
    let μ := P.map (path.stateSegment H)
    let : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P _
    exact (ite_eq_left hθ).trans (nativeGraphConditionalMixedRootJet_nil G H.coe_nonneg μ K₀ T θ y)
  · intro N
    exact hasFTaylorSeriesUpToOn_nativeGraphCoordinateWords _ N hC
      (fun w i z q hq hLine t ht ↦ hD w z (nativeGraphBasis i) q hq hLine t ht)
  · exact (hasFTaylorSeriesUpToOn_nativeGraphCoordinateWords _ 5 hC
      (fun w i z q hq hLine t ht ↦ hD w z (nativeGraphBasis i) q hq hLine t ht)).contDiffOn

end C173.Call47
