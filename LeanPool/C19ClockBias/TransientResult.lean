/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanDarkMatterDerivation. -/
module

public import LeanPool.C19ClockBias.RegionalMargin

/-! # A signed regional overestimate on a single free history -/

@[expose] public section

noncomputable section
namespace Dent.Transient
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Filter
open Dent.Dynamic (inside inc outer)

/-- The static rule changes sign on a transient. The interval bounds a ratio,
not the absolute energy or a persistent effect. -/
theorem compact_bias :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < t ∧ Stage1.FreelyEvolves h (fun n => Dent.Dynamic.fields (source t n)) ∧
      (∀ i, (track t 0).c i = 19 ∧ (track t 1).c i = 19) ∧
      (∀ i, i ∉ newsupportBox → (track t 0).p i = 0 ∧ (track t 1).p i = 0) ∧
      measuredEstimate t 35 < 0 ∧ measuredEstimate t 36 < 0 ∧
      measuredEnergy t 37 = (∑ i ∈ ball,
        Stage2.nativeEnergy (native (track t 37)) (native (track t 38)) i) ∧
      0 < measuredEnergy t 37 ∧
      49034 * measuredEnergy t 37 < measuredEstimate t 37 ∧
      measuredEstimate t 37 < 49035 * measuredEnergy t 37 := by
  have p : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [p, windowSigns.filter_mono nhdsWithin_le_nhds,
    ratioBand.filter_mono nhdsWithin_le_nhds] with t ht s v
  obtain ⟨a, b, _⟩ := s ht
  refine ⟨ht, freeTrack t, newbaseline t, fun _ h => newoutside t h, ?_, ?_,
    (observer t 37).2, v ht⟩
  · rw [(observer t 35).1]
    exact a
  · rw [(observer t 36).1]
    exact b

end Dent.Transient
