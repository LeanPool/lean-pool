/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.PathlessCone

/-!
# Complete regularity of the pathless cone

A cylinder separator is combined with a height cutoff which is constantly one
near bottom. The resulting function extends continuously over the apex.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter Topology
namespace TopologyByExample.PathlessCone

variable {X : Type*} [TopologicalSpace X]

/-- Extend an interval-valued cylinder function by the value one at the apex. -/
def extendOne (f : X × PathlessConeHeight → unitInterval) : PathlessCone X → unitInterval
  | none => 1
  | some p => f p

/-- A cylinder function constantly one on an initial strip extends continuously. -/
theorem continuous_extendOne {f : X × PathlessConeHeight → unitInterval} (hf : Continuous f)
    {ε : LexicographicHilbertCube} (hε : ⊥ < ε)
    (he : ∀ p, p.2.val < ε → f p = 1) : Continuous (extendOne f) := by
  rw [continuous_def]
  intro U hU
  apply (isOpen_iff _).mpr
  refine ⟨hU.preimage hf, fun ha ↦ ⟨ε, hε, fun p hp ↦ ?_⟩⟩
  change f p ∈ U
  rw [he p hp]
  exact ha

instance [CompletelyRegularSpace X] : CompletelyRegularSpace (PathlessCone X) := by
  rw [completelyRegularSpace_iff_isOpen]
  intro z U hU hz
  cases z with
  | none =>
    obtain ⟨ε, hε, hεU⟩ := exists_strip_subset (hU.mem_nhds hz)
    obtain ⟨g, hg, hg0, hg1⟩ := CompletelyRegularSpace.completely_regular
      (⊥ : LexicographicHilbertCube) (Ici ε) isClosed_Ici (not_le.mpr hε)
    refine ⟨g ∘ height, hg.comp continuous_height, hg0, ?_⟩
    intro z hzu
    apply hg1
    change ε ≤ height z
    exact le_of_not_gt fun h ↦ hzu (hεU h)
  | some p =>
    obtain ⟨f, hf, hf0, hf1⟩ := CompletelyRegularSpace.completely_regular_isOpen
      p (of ⁻¹' U) ((isOpen_iff U).mp hU).1 hz
    obtain ⟨a, ha, hap⟩ := exists_between (show ⊥ < p.2.val from p.2.property)
    obtain ⟨g, hg, hg0, hg1⟩ := CompletelyRegularSpace.completely_regular
      p.2.val (Iic a) isClosed_Iic (not_le.mpr hap)
    let F : X × PathlessConeHeight → unitInterval := fun q ↦ max (f q) (g q.2.val)
    have hF : Continuous F := hf.max (hg.comp (continuous_subtype_val.comp continuous_snd))
    have hF1 (q : X × PathlessConeHeight) (hq : q.2.val < a) : F q = 1 := by
      change max (f q) (g q.2.val) = 1
      rw [hg1 hq.le]
      exact max_eq_right (unitInterval.le_one _)
    refine ⟨extendOne F, continuous_extendOne hF ha hF1, ?_, ?_⟩
    · change max (f p) (g p.2.val) = 0
      rw [hf0, hg0, max_self]
    · intro z hzU
      cases z with
      | none => rfl
      | some q =>
        change max (f q) (g q.2.val) = 1
        rw [hf1 hzU]
        exact max_eq_left (unitInterval.le_one _)

end TopologyByExample.PathlessCone
