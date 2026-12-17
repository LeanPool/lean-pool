/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.TicketRankPattern
public import Mathlib.Data.List.OfFn

/-! # Ticket Basis Selection -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section
variable {F V I T : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Choose a basis from the original indexed columns, preserving duplicate-column
indices as distinct tickets but never choosing two copies of the same vector. -/
theorem exists_basis_tickets [Finite I] (v : I → V) :
    ∃ b : Finset I,
      LinearIndependent F (fun i : ↥b => v i.val) ∧
        b.card = Module.finrank F (Submodule.span F (Set.range v)) :=
  by
  classical
  have he : LinearIndepOn F v (∅ : Set I) := linearIndependent_empty_type
  let B := he.extend (Set.empty_subset (Set.univ : Set I))
  have hB : B.Finite := Set.toFinite _
  let b := hB.toFinset
  have hb : (b : Set I) = B := hB.coe_toFinset
  have hli' := he.linearIndepOn_extend (Set.empty_subset (Set.univ : Set I))
  have hli : LinearIndependent F (fun i : ↥b => v i.val) :=
    by
    change LinearIndepOn F v (b : Set I)
    rwa [hb]
  refine ⟨b, hli, ?_⟩
  have hr := (finrank_span_eq_card hli).symm
  rw [Fintype.card_coe] at hr
  have hs : Set.range (fun i : ↥b => v i.val) = v '' B :=
    by
    rw [← hb]
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  rw [hr, hs, he.span_image_extend_eq_span_image (Set.empty_subset (Set.univ : Set I)),
    Set.image_univ]

/-- Relate the chronological and finite-vector representations of the same low span. -/
theorem ticketSpan_ofFn (v : T → V) {k : ℕ} (x : Fin k → T) :
    ticketSpan (F := F) v (List.ofFn x) = Submodule.span F (Set.range (fun i => v (x i))) :=
  by
  unfold ticketSpan
  congr 1
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨x i, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩

/-- A solution of the high equation forces the target into the actual unmarked low span. -/
theorem target_mem_ticketSpan_ofFn (v : T → V) {k : ℕ} (x : Fin k → T) (s : Fin k → F) (h : V)
    (hs : (∑ i, s i • v (x i)) = h) : h ∈ ticketSpan (F := F) v (List.ofFn x) :=
  by
  rw [← hs, ticketSpan_ofFn]
  exact
    Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.mem_span_of_mem (Set.mem_range_self i))

end
end U1.Chi
