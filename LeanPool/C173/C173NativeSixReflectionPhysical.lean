/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeOffDiagonalRootFrechet
public import LeanPool.C173.C173NativeSixReflectionJoin
import Mathlib.Tactic.Positivity

/-! # Seating the exact Hilbert reflection (B6) in the native observed density -/
@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace C173.Call47
open Pathwise RootDensity Call46
open Call45 (stiffnessShiftSize)

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {P : Measure Ω} (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- The frozen six-weight Hilbert map (B6), applied to the *actual*
observed square root for the fixed harmonic law, is jointly C⁵ at the
quartic-zero center of any seated physical box with positive widths.
It agrees with the original square root on that whole physical box;
the artificial negative half evaluates only the positive-quartic
physical model. -/
theorem nativeGraphObservedRoot_B6_joint_contDiffAt [IsProbabilityMeasure P]
    {α κ T amin U ρmax : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (hmin : 0 < amin) (hU : 0 < U) (hρmax : 0 ≤ ρmax)
    {H : ℝ≥0} (hH : 0 < H) (alo ahi klo khi : ℝ)
    (hal : alo < α) (hah : α < ahi) (hkl : klo < κ) (hkh : κ < khi)
    (hBox : ∀ θ ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, U),
      amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 ∧ θ.2.2 ≤ U)
    (hNear : ∀ θ ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, U),
      stiffnessShiftSize (harmonicGraphMatrix G α κ)
        (harmonicGraphMatrix G θ.1 θ.2.1) ≤ ρmax)
    (hMoment : 2 * (((ρmax + 2 * absEntries (harmonicGraphMatrix G α κ) * ρmax + ρmax ^
      2) / (4 * T)) *
      ((H : ℝ) + 2)) < α / (2 * T))
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) :
    let s := nativeGraphRectangle (alo, klo, 0) (ahi, khi, U)
    let t := nativeGraphRectangle (alo, klo, -U/6) (ahi, khi, U)
    let K₀ := harmonicGraphMatrix G α κ
    let μ := P.map (path.stateSegment H)
    let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    let ν := μ.map obs
    let Q (w : List NativeGraphParams) (θ : NativeGraphParams) (y : C(Horizon H, ℝ)) : ℝ := by
      classical
      exact if θ ∈ s then nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K₀ T w θ y else 0
    ∃ hQ : ∀ w θ, MemLp (Q w θ) 2 ν,
      let f θ := (hQ [] θ).toLp (Q [] θ)
      let p := nativeGraphCoordinateWordSeries (fun w θ ↦ (hQ w θ).toLp (Q w θ))
      (∀ θ ∈ s, ∀ y, Q [] θ y = Real.sqrt
        (nativeGraphConditionalMixedJet G H.coe_nonneg μ K₀ T [] θ y)) ∧
      (∀ θ ∈ s, nativeGraphSixReflection f θ = f θ) ∧
      HasFTaylorSeriesUpToOn 5 (nativeGraphSixReflection f) (nativeGraphSixReflectionSeries p) t ∧
      ContDiffAt ℝ 5 (nativeGraphSixReflection f) (α, κ, 0) := by
  let s := nativeGraphRectangle (alo, klo, 0) (ahi, khi, U)
  let t := nativeGraphRectangle (alo, klo, -U/6) (ahi, khi, U)
  have hs : (α, κ, 0) ∈ s := ⟨⟨hal.le, hah.le⟩, ⟨hkl.le, hkh.le⟩, ⟨le_rfl, hU.le⟩⟩
  obtain ⟨hQ, h0, hp, _⟩ := nativeGraphObservedRoot_joint_frechet G hα hκ hT hmin hU.le hρmax
    hH (alo, klo, 0) (ahi, khi, U) ⟨_, hs⟩ hBox hNear hMoment path hind
  have hDiff := nativeGraphSixReflection_hasFTaylorSeries alo ahi klo khi U (hp 5)
  refine ⟨hQ, h0, ?_, hDiff, ?_⟩
  · intro θ hθ
    exact ite_eq_left hθ.2.2.1
  · have ht : t ∈ 𝓝 ((α, κ, 0) : NativeGraphParams) := by
      exact prod_mem_nhds (Icc_mem_nhds hal hah)
        (prod_mem_nhds (Icc_mem_nhds hkl hkh) (Icc_mem_nhds (div_neg_of_neg_of_pos
          (neg_neg_of_pos hU) (by positivity)) hU))
    exact hDiff.contDiffOn.contDiffAt ht

end C173.Call47
