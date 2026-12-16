/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Swap.Arrangement

/-! Interval tests over finite arrangements of swaps (pl:4945–4955). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance

/-- The interval test `E(I, r)` (x:test, pl:4947–4950), generic in the statistic `Zs e` of the
interval in sample `e` (`Z_I`, or its maximum over the modified versions): the bound holds in both
samples after every subset of the swaps `σ_l`, `l ∈ 𝒟`, `l ≤ r` (regions `S l`). -/
def arrangementTest (Zs : Bool → PairSample → ℝ≥0∞) (thr : ℝ≥0∞) (radii : Finset ℕ)
    (S : ℕ → Set RCoord) (a : Vertex 1) (r : ℕ) : Set PairSample :=
  {z | ∀ A ⊆ radii.filter (· ≤ r), ∀ e : Bool, Zs e (arrangement S a A z) ≤ thr}

/-- `E(I, r)` is invariant under every indicated swap (pl:4954: "the swaps are commuting
involutions").
-/
theorem regionSwap_mem_arrangementTest_iff (Zs : Bool → PairSample → ℝ≥0∞) (thr : ℝ≥0∞)
    (radii : Finset ℕ) (S : ℕ → Set RCoord) (a : Vertex 1) {r l : ℕ} (hl : l ∈ radii)
    (hlr : l ≤ r) (z : PairSample) :
    regionSwap (S l) a z ∈ arrangementTest Zs thr radii S a r ↔
      z ∈ arrangementTest Zs thr radii S a r := by
  have hlMem : l ∈ radii.filter (· ≤ r) := Finset.mem_filter.mpr ⟨hl, hlr⟩
  have hPreserve (x : PairSample) (hx : x ∈ arrangementTest Zs thr radii S a r) :
      regionSwap (S l) a x ∈ arrangementTest Zs thr radii S a r := by
    intro A hA e
    have hSubset : symmDiff A {l} ⊆ radii.filter (· ≤ r) :=
      Finset.symmDiff_subset_union.trans (Finset.union_subset hA (Finset.singleton_subset_iff.mpr
      hlMem))
    rw [arrangement_regionSwap]
    exact hx _ hSubset e
  constructor
  · intro hz
    simpa only [regionSwap_regionSwap] using hPreserve _ hz
  · exact hPreserve z

theorem arrangementTest_subset (Zs : Bool → PairSample → ℝ≥0∞) (thr : ℝ≥0∞) (radii : Finset ℕ)
    (S : ℕ → Set RCoord) (a : Vertex 1) (r : ℕ) :
    arrangementTest Zs thr radii S a r ⊆ {z | ∀ e : Bool, Zs e z ≤ thr} := by
  intro z hz e
  simpa only [arrangement_empty] using hz ∅ (Finset.empty_subset _) e

end FPPCurvature
