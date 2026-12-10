/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CardinalClosingOff
public import LeanPool.TopologyByExample.Theorems.CoveringDegree

/-!
# The Lindelöf-degree and character cardinality bound

The closing-off set exhausts a Hausdorff space: if a point were omitted, a
small open cover of the closed constructed set avoiding that point would
contradict the outside witnesses inserted during the recursion.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section

open Set Filter Topology Cardinal

namespace TopologyByExample.CardinalFunctions

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] {κ : Cardinal.{u}}

/-- A Hausdorff space with character and covering bounds kappa has at most two to kappa points. -/
theorem cardinal_le_two_power_of_bounds (hκ : ℵ₀ ≤ κ)
    (hχ : ∀ x : X, localCharacter x ≤ κ) (hL : HasCoverBound (univ : Set X) κ) :
    #X ≤ 2 ^ κ := by
  classical
  cases isEmpty_or_nonempty X with
  | inl he => simp
  | inr hn =>
    obtain ⟨x₀⟩ := hn
    choose U hU hbase using fun x : X => exists_open_indexed_localBase (hχ x)
    let H := ClosingOff.carrier U x₀
    have hH : IsClosed H := ClosingOff.isClosed_carrier U x₀ hκ hχ
    have hx₀ : x₀ ∈ H := ClosingOff.point_mem_carrier U x₀ hκ
    have hHU : H = Set.univ := by
      apply eq_univ_of_forall
      intro q
      by_contra hq
      have hchoose (x : H) : ∃ i, U x.val i ⊆ ({q} : Set X)ᶜ := by
        apply hbase x.val
        apply isClosed_singleton.isOpen_compl.mem_nhds
        intro he
        exact hq (mem_singleton_iff.mp he ▸ x.property)
      choose j hj using hchoose
      have hcov : H ⊆ ⋃ x : H, U x.val (j x) := by
        intro x hx
        exact mem_iUnion.mpr ⟨⟨x, hx⟩, (hU x (j ⟨x, hx⟩)).2⟩
      obtain ⟨f, hf⟩ := (hL.closed_subset hH).enumerated ⟨x₀, hx₀⟩
        (fun x : H => U x.val (j x)) (fun x => (hU x.val (j x)).1) hcov
      let g : κ.out → H × κ.out := fun i => (f i, j (f i))
      have hqU : q ∉ ClosingOff.prescribedUnion U H g := by
        intro hqU
        obtain ⟨i, hi⟩ := mem_iUnion.mp hqU
        exact hj (f i) hi (mem_singleton q)
      obtain ⟨x, hxH, hxU⟩ := ClosingOff.saturated U x₀ hκ g ⟨q, hqU⟩
      exact hxU (hf hxH)
    have hcard := ClosingOff.cardinal_carrier_le U x₀ hκ hχ
    simpa only [← show H = ClosingOff.carrier U x₀ from rfl, hHU, mk_univ] using hcard

/-- The general Hausdorff bound with raw character and countably inflated Lindelöf degree. -/
theorem cardinal_le_two_power_lindelofDegree_mul_character :
    #X ≤ 2 ^ (lindelofDegree X * character X) := by
  cases isEmpty_or_nonempty X with
  | inl he => simp
  | inr hn =>
    have hL : lindelofDegree X ≤ lindelofDegree X * character X :=
      le_mul_of_one_le_right zero_le one_le_character
    have hχ : character X ≤ lindelofDegree X * character X :=
      le_mul_of_one_le_left zero_le (one_le_aleph0.trans aleph0_le_lindelofDegree)
    exact cardinal_le_two_power_of_bounds (aleph0_le_lindelofDegree.trans hL)
      (fun x => (localCharacter_le_character x).trans hχ)
      (hasCoverBound_lindelofDegree.mono hL)

/-- Every first-countable Lindelöf Hausdorff space has cardinality at most continuum. -/
theorem cardinal_le_continuum_of_firstCountable_lindelof
    [FirstCountableTopology X] [LindelofSpace X] : #X ≤ 𝔠 := by
  simpa only [two_power_aleph0] using cardinal_le_two_power_of_bounds le_rfl
    (localCharacter_le_aleph0 (X := X))
    (IsLindelof.hasCoverBound (isLindelof_univ : IsLindelof (univ : Set X)))

end TopologyByExample.CardinalFunctions
