/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.NodupEquivFin
public import Batteries.Data.List.Pairwise

/-! # Global Sort -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf

open scoped Classical in
theorem globalSortedEnum {V O : Type} [LinearOrder O] (S : Finset V) (score : V → O) :
    ∃ e : Fin S.card ≃ ↥S, Monotone (fun i => score (e i).val) := by
  let r : ↥S → ↥S → Prop := fun a b => score a.val ≤ score b.val
  let : IsTrans ↥S r := ⟨fun _ _ _ h k => le_trans h k⟩
  let : Std.Total r := ⟨fun a b => le_total (score a.val) (score b.val)⟩
  let l0 : List ↥S := (univ : Finset ↥S).toList
  let l : List ↥S := l0.mergeSort (r · ·)
  have hperm : l.Perm l0 := List.mergeSort_perm _ _
  have hnd : l.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hmem : ∀ a : ↥S, a ∈ l := fun a => hperm.mem_iff.mpr (by simp [l0])
  have hlen : S.card = l.length := by
    simpa [l0] using hperm.length_eq.symm
  have hsort : l.Pairwise r := List.pairwise_mergeSort' r l0
  let e := (finCongr hlen).trans (List.Nodup.getEquivOfForallMemList l hnd hmem)
  refine ⟨e, ?_⟩
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hh
  · exact le_rfl
  · exact (List.pairwise_iff_get.mp hsort) (Fin.cast hlen i) (Fin.cast hlen j) hh

open scoped Classical in
theorem globalSortedEnumAnti {V O : Type} [LinearOrder O] (S : Finset V) (score : V → O) :
    ∃ e : Fin S.card ≃ ↥S, Antitone (fun i => score (e i).val) :=
  globalSortedEnum S (fun a => OrderDual.toDual (score a))

end Fdf
