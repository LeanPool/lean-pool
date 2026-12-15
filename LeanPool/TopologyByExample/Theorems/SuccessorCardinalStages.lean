/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Small families of stages below a successor cardinal

The initial ordinal of kappa-plus has initial segments of size at most kappa.
The union of kappa many such segments still has size at most kappa, so every
kappa-sized family of stages has a strict upper bound. This is the precise
boundedness fact needed by the closing-off argument.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Cardinal Ordinal Order

namespace TopologyByExample.CardinalFunctions.SuccessorStages

universe u

/-- A small-universe representative of the initial ordinal of kappa-plus. -/
abbrev Stage (κ : Cardinal.{u}) := (succ κ).ord.ToType

/-- The stage type has exactly successor cardinality. -/
theorem cardinal_stage (κ : Cardinal.{u}) : #(Stage κ) = succ κ :=
  mk_ord_toType _

/-- The order on stages has the initial ordinal of its cardinality as order type. -/
theorem initial_order (κ : Cardinal.{u}) : (Cardinal.ord #(Stage κ)) = typeLT (Stage κ) := by
  rw [cardinal_stage, type_toType]

/-- Every proper initial segment has at most kappa elements. -/
theorem cardinal_Iio_le {κ : Cardinal.{u}} (a : Stage κ) : #(Iio a) ≤ κ := by
  have h := mk_Iio_lt a (initial_order κ)
  rw [cardinal_stage] at h
  exact le_of_lt_succ h

/-- For infinite kappa, a closed initial segment also has at most kappa elements. -/
theorem cardinal_Iic_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (a : Stage κ) :
    #(Iic a) ≤ κ := by
  have h := mk_Iic_lt a (initial_order κ)
    (by simpa only [cardinal_stage] using hκ.trans (le_succ κ))
  rw [cardinal_stage] at h
  exact le_of_lt_succ h

/-- A family of at most kappa stages has a strict upper bound below kappa-plus. -/
theorem exists_strict_upper_bound {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {ι : Type u} (hι : #ι ≤ κ) (f : ι → Stage κ) : ∃ a, ∀ i, f i < a := by
  classical
  let S : Set (Stage κ) := ⋃ i, Iic (f i)
  have hS : #S ≤ κ := by
    calc
      #S ≤ #ι * ⨆ i, #(Iic (f i)) := mk_iUnion_le _
      _ ≤ κ * κ := mul_le_mul' hι (ciSup_le' fun i => cardinal_Iic_le hκ (f i))
      _ = κ := mul_eq_self hκ
  have hne : S ≠ Set.univ := by
    intro he
    have hle : succ κ ≤ κ := by simpa only [he, mk_univ, cardinal_stage] using hS
    exact (lt_succ κ).not_ge hle
  obtain ⟨a, ha⟩ := not_forall.mp (fun hh => hne (eq_univ_of_forall hh))
  refine ⟨a, fun i => lt_of_not_ge ?_⟩
  intro hai
  exact ha (mem_iUnion.mpr ⟨i, hai⟩)

/-- There is at least one stage for every infinite cardinal. -/
theorem nonempty_stage {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : Nonempty (Stage κ) := by
  obtain ⟨a, _⟩ := exists_strict_upper_bound hκ
    (show #(PEmpty.{u + 1}) ≤ κ by simp) PEmpty.elim
  exact ⟨a⟩

/-- Every stage has a strictly later stage. -/
theorem exists_later {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (a : Stage κ) :
    ∃ b, a < b := by
  obtain ⟨b, hb⟩ := exists_strict_upper_bound hκ
    (show #(PUnit.{u + 1}) ≤ κ by simpa using one_le_aleph0.trans hκ) (fun _ => a)
  exact ⟨b, hb PUnit.unit⟩

end TopologyByExample.CardinalFunctions.SuccessorStages
