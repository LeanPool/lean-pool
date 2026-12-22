/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Option
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.FinRange
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-! # Cyclic reordering of finite sums -/

@[expose] public section

namespace Halving.Chains.Chain

open Finset

theorem sum_range_mod_shift (φ : ℕ → ℕ) {D : ℕ} (hD : 0 < D) (j : ℕ) :
    ∑ c ∈ range D, φ ((j + c) % D) = ∑ a ∈ range D, φ a := by
  induction j with
  | zero =>
    apply sum_congr rfl; intro c hc; rw [zero_add, Nat.mod_eq_of_lt (mem_range.1 hc)]
  | succ j ih =>
    rw [← ih]
    obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
    rw [sum_range_succ, sum_range_succ' (fun c => φ ((j + c) % (n + 1)))]
    have h1 : (j + 1 + n) % (n + 1) = (j + 0) % (n + 1) := by
      rw [show j + 1 + n = j + 0 + (n + 1) by omega, Nat.add_mod_right]
    rw [h1]
    congr 1
    apply sum_congr rfl; intro c _; congr 2; omega

theorem sum_range_mul_mod (φ : ℕ → ℕ) {D : ℕ} (hD : 0 < D) (j q : ℕ) :
    ∑ c ∈ range (D * q), φ ((j + c) % D) = q * ∑ a ∈ range D, φ a := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [mul_add_one, sum_range_add, ih, add_one_mul]
    congr 1
    rw [← sum_range_mod_shift φ hD j]
    apply sum_congr rfl; intro c _
    rw [show j + (D * q + c) = (j + c) + D * q by ring, Nat.add_mul_mod_self_left]

theorem sum_range_getD {V : Type*} (f : V → ℕ) (x : V) : ∀ l : List V,
    ∑ a ∈ range l.length, f (l[a]?.getD x) = (l.map f).sum
  | [] => by simp
  | b :: t => by
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    rw [sum_range_getD f x t, add_comm]

variable {V : Type*} [DecidableEq V]

/-- The shift given by `(G.toList[(L.toList.idxOf l + c) % G.card]?).getD l`. -/
noncomputable def shift (L G : Finset V) (c : ℕ) (l : V) : V :=
  (G.toList[(L.toList.idxOf l + c) % G.card]?).getD l

theorem idx_lt {L : Finset V} {l : V} (hl : l ∈ L) : L.toList.idxOf l < L.card := by
  have := List.idxOf_lt_length_of_mem (mem_toList.2 hl)
  rwa [length_toList] at this
theorem shift_eq {L G : Finset V} (hc : L.card = G.card) {l : V} (hl : l ∈ L) (c : ℕ) :
    ∃ h : (L.toList.idxOf l + c) % G.card < G.toList.length,
      shift L G c l = G.toList[(L.toList.idxOf l + c) % G.card] := by
  have hpos : 0 < G.card := hc ▸ card_pos.2 ⟨l, hl⟩
  have h : (L.toList.idxOf l + c) % G.card < G.toList.length := by
    rw [length_toList]; exact Nat.mod_lt _ hpos
  refine ⟨h, ?_⟩
  simp only [shift, List.getElem?_eq_getElem h, Option.getD_some]

theorem shift_mem {L G : Finset V} (hc : L.card = G.card) {l : V} (hl : l ∈ L) (c : ℕ) :
    shift L G c l ∈ G := by
  obtain ⟨h, he⟩ := shift_eq hc hl c
  rw [he, ← mem_toList]; exact List.getElem_mem h

theorem shift_inj {L G : Finset V} (hc : L.card = G.card) (c : ℕ) {l₁ l₂ : V} (h₁ : l₁ ∈ L)
    (h₂ : l₂ ∈ L) (he : shift L G c l₁ = shift L G c l₂) : l₁ = l₂ := by
  obtain ⟨g₁, e₁⟩ := shift_eq hc h₁ c
  obtain ⟨g₂, e₂⟩ := shift_eq hc h₂ c
  rw [e₁, e₂, (nodup_toList G).getElem_inj_iff] at he
  have hm : L.toList.idxOf l₁ ≡ L.toList.idxOf l₂ [MOD G.card] := Nat.ModEq.add_right_cancel' c he
  have i₁ := idx_lt h₁; have i₂ := idx_lt h₂
  rw [hc] at i₁ i₂
  have hidx : L.toList.idxOf l₁ = L.toList.idxOf l₂ := by
    unfold Nat.ModEq at hm; rwa [Nat.mod_eq_of_lt i₁, Nat.mod_eq_of_lt i₂] at hm
  have a₁ := List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_toList.2 h₁))
  have a₂ := List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_toList.2 h₂))
  rw [← a₁, ← a₂]
  congr 1

theorem sum_shift {L G : Finset V} (hc : L.card = G.card) {l : V} (hl : l ∈ L) (q : ℕ)
    (f : V → ℕ) : ∑ c ∈ range (G.card * q), f (shift L G c l) = q * ∑ g ∈ G, f g := by
  have hpos : 0 < G.card := hc ▸ card_pos.2 ⟨l, hl⟩
  have := sum_range_mul_mod (fun a => f (G.toList[a]?.getD l)) hpos (L.toList.idxOf l) q
  rw [show ∑ c ∈ range (G.card * q), f (shift L G c l) =
      ∑ c ∈ range (G.card * q), f (G.toList[(L.toList.idxOf l + c) % G.card]?.getD l) from rfl,
    this]
  congr 1
  have h2 := sum_range_getD f l G.toList
  rw [length_toList] at h2
  rw [h2, sum_map_toList]

theorem sum_card_shift {L G : Finset V} (hc : L.card = G.card) (q : ℕ) (P : V → V → Prop)
    [∀ a b, Decidable (P a b)] :
    ∑ c ∈ range (G.card * q), (L.filter fun l => P l (shift L G c l)).card =
      q * ((L ×ˢ G).filter fun p => P p.1 p.2).card := by
  simp only [card_filter]
  rw [sum_comm, sum_product, mul_sum]
  apply sum_congr rfl
  intro l hl
  exact sum_shift hc hl q (fun g => if P l g then 1 else 0)

end Halving.Chains.Chain
