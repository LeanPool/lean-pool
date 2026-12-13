/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! The finite greedy selection from Section 6. The input list is the list of
prescribed signed edge types, with repetitions allowed. -/

public section

namespace IrregularRegular

open Finset

/-- If each candidate pool is larger than the number which could be blocked by
all previously chosen objects, a list of types can be realized without conflicts. -/
theorem exists_pairwise_candidates {E T : Type*}
    (pool : T → Finset E) (block : E → Finset E) (b : ℕ)
    (hblock : ∀ e, (block e).card ≤ b) (hself : ∀ e, e ∈ block e)
    (requests : List T) (hpool : ∀ t ∈ requests, b * requests.length < (pool t).card) :
    ∃ es : List E, List.Forall₂ (fun t e => e ∈ pool t) requests es ∧
      es.Pairwise (fun e f => e ∉ block f) ∧ es.Nodup := by
  classical
  induction requests with
  | nil => exact ⟨[], .nil, List.Pairwise.nil, List.nodup_nil⟩
  | cons t ts ih =>
    have htail : ∀ u ∈ ts, b * ts.length < (pool u).card := by
      intro u hu
      exact (Nat.mul_le_mul_left _ (by simp)).trans_lt (hpool u (List.mem_cons_of_mem t hu))
    obtain ⟨es, hm, hp, hn⟩ := ih htail
    have hlen : ts.length = es.length := hm.length_eq
    let used := es.toFinset.biUnion block
    have hused : used.card ≤ b * es.length := by
      unfold used
      calc
        _ ≤ es.toFinset.card * b := card_biUnion_le_card_mul _ _ _ (fun e _ => hblock e)
        _ = b * es.length := by rw [List.toFinset_card_of_nodup hn, Nat.mul_comm]
    have hlt : used.card < (pool t).card := by
      apply hused.trans_lt
      rw [← hlen]
      exact (Nat.mul_le_mul_left _ (by simp)).trans_lt (hpool t (by simp))
    have hnon : ((pool t) \ used).Nonempty := by
      rw [← card_pos]
      have hh := le_card_sdiff used (pool t)
      omega
    obtain ⟨e, he⟩ := hnon
    obtain ⟨hemem, hefresh⟩ := mem_sdiff.mp he
    have hdis : ∀ f ∈ es, e ∉ block f := by
      intro f hf hef
      exact hefresh (mem_biUnion.mpr ⟨f, List.mem_toFinset.mpr hf, hef⟩)
    refine ⟨e :: es, .cons hemem hm, List.pairwise_cons.mpr ⟨hdis, hp⟩, ?_⟩
    exact List.nodup_cons.mpr ⟨fun h => hdis e h (hself e), hn⟩

end IrregularRegular
