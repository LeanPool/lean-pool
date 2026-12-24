/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.LowTicketPattern
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Ticket Rank Pattern -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

variable {F V T : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The span of the low directions in an exact chronological ticket prefix. -/
def ticketSpan (v : T → V) (pre : List T) : Submodule F V :=
  Submodule.span F (v '' {t | t ∈ pre})

theorem ticketSpan_append (v : T → V) (pre q : List T) :
    ticketSpan (F := F) v (pre ++ q) = ticketSpan (F := F) v pre ⊔ ticketSpan (F := F) v q :=
  by
  unfold ticketSpan
  rw [← Submodule.span_union, ← Set.image_union]
  congr 2
  ext x
  exact List.mem_append

@[simp]
theorem ticketSpan_nil (v : T → V) : ticketSpan (F := F) v [] = ⊥ := by simp [ticketSpan]

theorem ticketSpan_singleton (v : T → V) (t : T) :
    ticketSpan (F := F) v [t] = Submodule.span F {v t} := by simp [ticketSpan]

instance ticketSpan_finite (v : T → V) (pre : List T) :
    Module.Finite F (ticketSpan (F := F) v pre) :=
  Module.Finite.span_of_finite F ((List.finite_toSet pre).image v)

theorem ticketSpan_finrank_le (v : T → V) (pre : List T) :
    Module.finrank F (ticketSpan (F := F) v pre) ≤ pre.length := by
  classical
  have hset : v '' {t | t ∈ pre} = ((pre.toFinset.image v : Finset V) : Set V) :=
    by
    ext x
    simp
  rw [ticketSpan, hset]
  exact
    (finrank_span_finset_le_card _).trans ((card_image_le).trans (List.toFinset_card_le pre))

/-- One extra direction increases a finite span's rank precisely when it was not
already in the span. This does not require finite rank of the ambient field. -/
theorem span_point_finrank (W : Submodule F V) [Module.Finite F W] (w : V) :
    Module.finrank F (W ⊔ Submodule.span F { w } : Submodule F V) =
      Module.finrank F W + if w ∈ W then 0 else 1 :=
  by
  classical
  by_cases hw : w ∈ W
  · have hs : Submodule.span F { w } ≤ W := (Submodule.span_singleton_le_iff_mem _ _).mpr hw
    simp only [ite_eq_left hw, Nat.add_zero]
    exact congrArg (fun U : Submodule F V => Module.finrank F U) (sup_eq_left.mpr hs)
  · have hs := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span F { w })
    have hn : w ≠ 0 := by intro e; apply hw; rw [e]; exact W.zero_mem
    rw [(Submodule.disjoint_span_singleton_of_notMem hw).eq_bot, finrank_bot, add_zero,
      finrank_span_singleton hn] at hs
    simpa [hw] using hs

/-- The current low span includes the target singleton, creating the extra dependent
position when the target is nonzero and the high equation is feasible. -/
def markedTicketSpan (v : T → V) (h : V) (pre : List T) : Submodule F V :=
  Submodule.span F { h } ⊔ ticketSpan (F := F) v pre

instance markedTicketSpan_finite (v : T → V) (h : V) (pre : List T) :
    Module.Finite F (markedTicketSpan (F := F) v h pre) :=
  inferInstanceAs
    (Module.Finite F (Submodule.span F { h } ⊔ ticketSpan (F := F) v pre : Submodule F V))

theorem markedTicketSpan_append_singleton (v : T → V) (h : V) (pre : List T) (t : T) :
    markedTicketSpan (F := F) v h (pre ++ [t]) =
      markedTicketSpan (F := F) v h pre ⊔ Submodule.span F {v t} :=
  by simp [markedTicketSpan, ticketSpan_append, ticketSpan_singleton, sup_assoc]

theorem markedTicketSpan_finrank_le (v : T → V) (h : V) (pre : List T) :
    Module.finrank F (markedTicketSpan (F := F) v h pre) ≤ 1 + pre.length := by
  exact
    (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add (finrank_span_le_card ({ h } : Set V))
        (ticketSpan_finrank_le (F := F) v pre))

/-- A next low direction is a dependent trial precisely when it is in the current span. -/
def dependentTicket (v : T → V) (h : V) (pre : List T) (t : T) : Bool := by
  classical exact decide (v t ∈ markedTicketSpan (F := F) v h pre)

theorem dependentTicket_eq_true (v : T → V) (h : V) (pre : List T) (t : T) :
    dependentTicket (F := F) v h pre t = true ↔ v t ∈ markedTicketSpan (F := F) v h pre := by
  classical simp [dependentTicket]

variable [Fintype T] [DecidableEq T]

/-- Rank telescope along a prescribed pattern of dependent and independent low directions. -/
theorem ticketPattern_rank (v : T → V) (h : V) (pre q : List T) (bits : List Bool)
    (hq : q ∈ dependentSuffixes (dependentTicket (F := F) v h) pre bits) :
    Module.finrank F (markedTicketSpan (F := F) v h (pre ++ q)) + bits.count true =
      Module.finrank F (markedTicketSpan (F := F) v h pre) + bits.length :=
  by
  classical
    induction bits generalizing pre q with
  | nil =>
    rw [(mem_dependentSuffixes_nil _ _ _).mp hq]
    simp only [List.count_nil, List.length_nil, Nat.add_zero]
    exact
      congrArg (fun q => Module.finrank F (markedTicketSpan (F := F) v h q))
        (List.append_nil pre)
  | cons b bs
    ih =>
    obtain ⟨t, tail, ht, htail, rfl⟩ := (mem_dependentSuffixes_cons _ _ _ _ _).mp hq
    have hr := ih (pre ++ [t]) tail htail
    rw [markedTicketSpan_append_singleton, span_point_finrank] at hr
    rw [show pre ++ t :: tail = (pre ++ [t]) ++ tail by simp]
    have he :
      dependentTicket (F := F) v h pre t = true ↔ v t ∈ markedTicketSpan (F := F) v h pre :=
      dependentTicket_eq_true v h pre t
    cases b with
    |
      false =>
      have hn : v t ∉ markedTicketSpan (F := F) v h pre :=
        by
        intro hm
        have hv := he.mpr hm
        rw [ht] at hv
        contradiction
      rw [ite_eq_right hn] at hr
      simp only [List.count_cons, List.length_cons, show (false == true) = false from rfl,
        Bool.false_eq_true, ite_false]
      omega
    | true =>
      rw [ite_eq_left (he.mp ht)] at hr
      simp only [List.count_cons, List.length_cons, beq_self_eq_true, ite_true]
      omega

/-- A viable equation's unmarked low rank determines the exact number of dependent
trials, including one extra trial for a nonzero target. -/
theorem viableTicketPattern_rank (v : T → V) (h : V) (q : List T) (bits : List Bool)
    (hq : q ∈ dependentSuffixes (dependentTicket (F := F) v h) [] bits)
    (hh : h ∈ ticketSpan (F := F) v q) :
    Module.finrank F (ticketSpan (F := F) v q) + bits.count true =
      q.length + if h = 0 then 0 else 1 :=
  by
  classical
  have hq' := ticketPattern_rank (F := F) v h [] q bits hq
  have hlen := dependentSuffixes_all_length _ _ _ _ hq
  have hle : Submodule.span F { h } ≤ ticketSpan v q :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hh
  rw [List.nil_append, markedTicketSpan, sup_eq_right.mpr hle, markedTicketSpan,
    ticketSpan_nil, sup_bot_eq] at hq'
  by_cases he : h = 0
  · rw [he, Submodule.span_zero_singleton, finrank_bot] at hq'
    simp [he]
    omega
  · rw [finrank_span_singleton he] at hq'
    simp [he]
    omega

end
end U1.Chi
