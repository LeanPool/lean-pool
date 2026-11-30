/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Ring.Real

/-! # Signed small values of a nonvanishing connected branch

Elementary intermediate-value step in the cyclic saddle-chart construction,
source §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

open Set Filter
open scoped Topology
namespace Hilbert16

/-- A continuous nonvanishing real function on a connected set, with zero as a filter
limit within that set, has a fixed sign and attains every smaller positive signed value.

Source: §2.4, lines 253–280, expanding the choice of oriented saddle face centers.
DAG: G11B_SignedConnectedZeroLimit.
Proof: choose the sign at the specified point. A value with the opposite sign would,
by the intermediate value theorem on the connected set, force a zero. Multiply by
this fixed sign. The intermediate value theorem between the zero limit and the value
at the specified point gives the whole half-open interval of positive values. -/
theorem signedConnectedZeroLimit {α : Type*} [TopologicalSpace α]
    {S : Set α} {f : α → ℝ} {l : Filter α} [NeBot l]
    (hS : IsPreconnected S) (hf : ContinuousOn f S)
    (hne : ∀ t ∈ S, f t ≠ 0) (hl : l ≤ 𝓟 S) (hlim : Tendsto f l (𝓝 0))
    (b : α) (hb : b ∈ S) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (∀ t ∈ S, 0 < ε * f t) ∧
      Ioc 0 (ε * f b) ⊆ (fun t ↦ ε * f t) '' S := by
  obtain ⟨ε, hε, hsign⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ t ∈ S, 0 < ε * f t := by
    rcases lt_or_gt_of_ne (hne b hb) with hneg | hpos
    · refine ⟨-1, Or.inr rfl, ?_⟩
      intro t ht
      have htneg : f t < 0 := by
        by_contra hn
        obtain ⟨z, hz, hfz⟩ := hS.intermediate_value hb ht hf
          ⟨hneg.le, le_of_not_gt hn⟩
        exact hne z hz hfz
      simpa only [neg_one_mul, neg_pos] using htneg
    · refine ⟨1, Or.inl rfl, ?_⟩
      intro t ht
      have htpos : 0 < f t := by
        by_contra hn
        obtain ⟨z, hz, hfz⟩ := hS.intermediate_value ht hb hf
          ⟨le_of_not_gt hn, hpos.le⟩
        exact hne z hz hfz
      simpa only [one_mul] using htpos
  refine ⟨ε, hε, hsign, ?_⟩
  have hlim' : Tendsto (fun t ↦ ε * f t) l (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul ε
  exact hS.intermediate_value_Ioc (f := fun t ↦ ε * f t) hb hl
    (continuousOn_const.mul hf) hlim'

end Hilbert16
