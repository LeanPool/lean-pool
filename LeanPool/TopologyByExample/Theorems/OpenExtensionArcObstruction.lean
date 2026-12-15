/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.UnitInterval
public import LeanPool.TopologyByExample.Operators.OpenExtension
public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.Disconnectedness

/-!
# Arc-connectedness obstruction for the open extension

If `X` is totally path disconnected, then its open extension `OpenExtension X` is not arc
connected. Indeed, if `γ : I → OpenExtension X` is an injective path, then `γ ⁻¹' (range some)` is
an open subset of `I` whose complement contains at most one point, so it contains a nondegenerate
closed subinterval on which `γ` factors continuously into `X`, forcing `γ` to be constant there.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology unitInterval

namespace TopologyByExample

namespace OpenExtension

/-- The open extension of a totally path-disconnected space is not arc connected. -/
theorem not_arcConnectedSpace_of_totallyPathDisconnectedSpace {X : Type*} [TopologicalSpace X]
    [Nonempty X] [TotallyPathDisconnectedSpace X] :
    ¬ArcConnectedSpace (OpenExtension X) := by
  intro hac
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hne : (OpenExtension.point : OpenExtension X) ≠ OpenExtension.some x₀ := by
    intro h
    cases h
  obtain ⟨γ, hγ_inj⟩ := hac.exists_injective_path _ _ hne
  have hγ_cont : Continuous γ := γ.continuous
  have hval_ne : (γ 0 : OpenExtension X) = OpenExtension.point := γ.source
  have hmem_range : ∀ t : I, t ≠ 0 → γ t ∈ range (OpenExtension.some : X → OpenExtension X) := by
    intro t ht0
    cases h : γ t with
    | point => exact False.elim (ht0 (hγ_inj (h.trans hval_ne.symm)))
    | coe x => exact ⟨x, rfl⟩
  have hsub_range : ∀ t : I, (1 : ℝ) / 2 ≤ t.val →
      γ t ∈ range (OpenExtension.some : X → OpenExtension X) := by
    intro t ht
    apply hmem_range t
    intro ht0
    have : (t : ℝ) = 0 := congrArg Subtype.val ht0
    linarith
  let seg : I → I := fun s ↦ ⟨((1 : ℝ) + s.val) / 2, by
    constructor <;> linarith [s.property.1, s.property.2]⟩
  have hseg_cont : Continuous seg :=
    Continuous.subtype_mk ((continuous_const.add continuous_subtype_val).div_const 2) _
  have hseg_ge : ∀ s : I, (1 : ℝ) / 2 ≤ (seg s).val := fun s ↦ by
    change (1 : ℝ) / 2 ≤ (1 + s.val) / 2
    linarith [s.property.1]
  let g : I → X := fun s ↦ (hsub_range (seg s) (hseg_ge s)).choose
  have hsome_g : ∀ s : I, OpenExtension.some (g s) = γ (seg s) :=
    fun s ↦ (hsub_range (seg s) (hseg_ge s)).choose_spec
  have hg_cont : Continuous g := by
    rw [OpenExtension.isOpenEmbedding_some.isInducing.continuous_iff]
    have heq : (OpenExtension.some ∘ g) = (γ ∘ seg) := funext hsome_g
    rw [heq]
    exact hγ_cont.comp hseg_cont
  have hg_const : g 0 = g 1 := by
    have hp : Joined (g 0) (g 1) := ⟨⟨⟨g, hg_cont⟩, rfl, rfl⟩⟩
    exact TotallyPathDisconnectedSpace.eq_of_joined _ _ hp
  have hγ_eq : γ (seg 0) = γ (seg 1) := by
    rw [← hsome_g 0, ← hsome_g 1, hg_const]
  have hseg_eq : seg 0 = seg 1 := hγ_inj hγ_eq
  have hval_eq : ((seg 0 : I) : ℝ) = ((seg 1 : I) : ℝ) := congrArg Subtype.val hseg_eq
  change ((1 : ℝ) + 0) / 2 = ((1 : ℝ) + 1) / 2 at hval_eq
  norm_num at hval_eq

end OpenExtension

end TopologyByExample
