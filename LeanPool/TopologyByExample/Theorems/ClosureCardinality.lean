/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.LocalCharacter
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Closure cardinality from local character

A local base of size at most kappa represents every closure point as the
limit of a net indexed by finite subsets of kappa. Hausdorff uniqueness then
bounds the number of closure points by the number of these nets. The same
construction supplies a small subset witnessing each closure point.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology Cardinal Function

namespace TopologyByExample.CardinalFunctions

universe u
variable {X : Type u} [TopologicalSpace X] {x : X} {S : Set X} {κ : Cardinal.{u}}

/-- A character bound gives a local base indexed by a representative of the cardinal. -/
theorem exists_indexed_localBase (h : localCharacter x ≤ κ) :
    ∃ U : κ.out → Set X, (∀ i, U i ∈ 𝓝 x) ∧
      ∀ V ∈ 𝓝 x, ∃ i, U i ⊆ V := by
  classical
  obtain ⟨B, hB, hcard⟩ := localCharacter_le_iff.mp h
  have : Nonempty B := hB.nonempty.to_subtype
  obtain ⟨e⟩ : Nonempty (B ↪ κ.out) := by
    apply (Cardinal.le_def B κ.out).mp
    simpa only [mk_out] using hcard
  let b : κ.out → B := invFun e
  have hb : Surjective b := invFun_surjective e.injective
  refine ⟨fun i => (b i).val, fun i => hB.mem_nhds _ (b i).property, ?_⟩
  intro V hV
  obtain ⟨W, hW, hWV⟩ := hB.cofinal V hV
  obtain ⟨i, hi⟩ := hb ⟨W, hW⟩
  exact ⟨i, by simpa only [hi] using hWV⟩

/-- The indexed local base can be chosen to consist of open neighbourhoods. -/
theorem exists_open_indexed_localBase (h : localCharacter x ≤ κ) :
    ∃ U : κ.out → Set X, (∀ i, IsOpen (U i) ∧ x ∈ U i) ∧
      ∀ V ∈ 𝓝 x, ∃ i, U i ⊆ V := by
  classical
  obtain ⟨U, hU, hbase⟩ := exists_indexed_localBase h
  choose V hVU hVo hxV using fun i => mem_nhds_iff.mp (hU i)
  refine ⟨V, fun i => ⟨hVo i, hxV i⟩, fun W hW => ?_⟩
  obtain ⟨i, hi⟩ := hbase W hW
  exact ⟨i, (hVU i).trans hi⟩

/-- Every closure point with small character is the limit of a net of points of the set. -/
theorem exists_closure_net (hx : x ∈ closure S) (hχ : localCharacter x ≤ κ) :
    ∃ f : Finset κ.out → S, Tendsto (fun a => (f a).val) atTop (𝓝 x) := by
  classical
  obtain ⟨U, hU, hbase⟩ := exists_indexed_localBase hχ
  have hmeet (a : Finset κ.out) : ∃ y : S, y.val ∈ ⋂ i ∈ a, U i := by
    apply mem_closure_iff_nhds'.mp hx
    exact (biInter_mem a.finite_toSet).mpr fun i _ => hU i
  choose f hf using hmeet
  refine ⟨f, tendsto_def.mpr ?_⟩
  intro V hV
  obtain ⟨i, hi⟩ := hbase V hV
  filter_upwards [eventually_finset_mem_atTop i] with a ha
  exact hi (mem_iInter₂.mp (hf a) i ha)

/-- In a Hausdorff space the closure embeds into the set of nets of the prescribed size. -/
theorem cardinal_closure_le_power [T2Space X] (hκ : ℵ₀ ≤ κ)
    (hχ : ∀ x ∈ closure S, localCharacter x ≤ κ) : # (closure S) ≤ #S ^ κ := by
  classical
  have : Infinite κ.out := infinite_iff.mpr (by simpa only [mk_out] using hκ)
  choose f hf using fun x : closure S => exists_closure_net x.property (hχ x x.property)
  have hinj : Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply tendsto_nhds_unique (hf x)
    simpa only [hxy] using hf y
  calc
    #(closure S) ≤ #(Finset κ.out → S) := mk_le_of_injective hinj
    _ = #S ^ κ := by simp only [mk_arrow, lift_id, mk_finset_of_infinite, mk_out]

/-- For infinite kappa, closure preserves the bound two to kappa under a character bound. -/
theorem cardinal_closure_le_two_power [T2Space X] (hκ : ℵ₀ ≤ κ)
    (hχ : ∀ x : X, localCharacter x ≤ κ) (hS : #S ≤ 2 ^ κ) :
    #(closure S) ≤ 2 ^ κ := by
  calc
    #(closure S) ≤ #S ^ κ := cardinal_closure_le_power hκ (fun x _ => hχ x)
    _ ≤ (2 ^ κ) ^ κ := power_le_power_right hS
    _ = 2 ^ κ := by rw [← power_mul, mul_eq_self hκ]

/-- Each closure point is already a closure point of a subset of size at most kappa. -/
theorem exists_small_closure_witness (hκ : ℵ₀ ≤ κ) (hx : x ∈ closure S)
    (hχ : localCharacter x ≤ κ) : ∃ A ⊆ S, #A ≤ κ ∧ x ∈ closure A := by
  classical
  have : Infinite κ.out := infinite_iff.mpr (by simpa only [mk_out] using hκ)
  obtain ⟨f, hf⟩ := exists_closure_net hx hχ
  let g : Finset κ.out → X := fun a => (f a).val
  refine ⟨range g, ?_, ?_, ?_⟩
  · rintro y ⟨a, rfl⟩
    exact (f a).property
  · exact mk_range_le.trans_eq (by simp only [mk_finset_of_infinite, mk_out])
  · exact mem_closure_of_tendsto hf (Eventually.of_forall fun a => mem_range_self a)

end TopologyByExample.CardinalFunctions
