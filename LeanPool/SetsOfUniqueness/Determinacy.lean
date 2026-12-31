/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.BorelDeterminacy

/-!
# Borel determinacy: the interface to the ported library (PROOF.md, 10)

`borel_determinacy_interface` is Martin's theorem in the only form that is used: for functions
`List α → α` instead of the strategies of the library. The proof translates Sven Manthe's
`GaleStewartGame.borel_determinacy` (folder `BorelDet`). Nothing else in `Uniq` refers to the ported
library, and the import is not public, so that its global `simp` lemmas stay here.
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- The initial segment of length `n` of an infinite run. -/
def seg {α : Type*} (x : ℕ → α) (n : ℕ) : List α := (List.range n).map x

open Descriptive Descriptive.Tree GaleStewartGame Stream'.Discrete in
/-- An initial segment is what `Stream'.take` takes. -/
private theorem seg_eq_take {α : Type*} (x : Stream' α) (n : ℕ) :
    seg (fun i => x.get i) n = x.take n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Stream'.take_succ', ← ih]
    simp only [seg, List.range_succ, List.map_append, List.map_cons, List.map_nil]

open Classical Descriptive Descriptive.Tree GaleStewartGame Stream'.Discrete in
/-- A strategy of the library gives a function on all lists: legal at the positions of the player,
and every run in the tree that follows it is a branch of the subtree of the strategy. -/
private theorem exists_strategy_fun {α : Type} [Inhabited α] (T : tree α) (p : Player)
    (S : Strategy T p) :
    ∃ σ : List α → α, (∀ l ∈ T, l.length % 2 = p.toNat → l ++ [σ l] ∈ T) ∧
      ∀ x : Stream' α, (∀ n, seg (fun i => x.get i) n ∈ T) →
        (∀ n, n % 2 = p.toNat → x.get n = σ (seg (fun i => x.get i) n)) →
          x ∈ body S.pre.subtree := by
  let σ : List α → α := fun l =>
    if h : l ∈ T ∧ l.length % 2 = p.toNat then (S ⟨l, h.1⟩ h.2).val else default
  have hσ : ∀ (l : List α) (h1 : l ∈ T) (h2 : l.length % 2 = p.toNat), σ l = (S ⟨l, h1⟩ h2).val :=
    fun l h1 h2 => dite_eq_left ⟨h1, h2⟩
  refine ⟨σ, fun l h1 h2 => ?_, fun x hx hf l hl => ?_⟩
  · rw [hσ l h1 h2]; exact (S ⟨l, h1⟩ h2).property
  · have hl : x.take l.length = l := ((principalOpen_iff_restrict _ _).mp hl).symm
    have hlT : l ∈ T := by rw [← hl, ← seg_eq_take]; exact hx _
    refine ⟨hlT, fun {y a} hpr hpo => ?_⟩
    have hlen : y.length < l.length := by have := hpr.length_le; simp at this; omega
    have hy1 : y ++ [a] = seg (fun i => x.get i) (y.length + 1) := by
      have h1 := hpr
      rw [← hl, ← seg_eq_take, List.prefix_iff_eq_take] at h1
      rw [h1]
      refine List.ext_getElem (by simp [seg]; omega) fun i h1 h2 => ?_
      simp [seg]
    have hy2 : seg (fun i => x.get i) (y.length + 1) =
        seg (fun i => x.get i) y.length ++ [x.get y.length] := by
      simp [seg, List.range_succ]
    obtain ⟨h3, h4⟩ := List.append_inj' (hy1.trans hy2) rfl
    have h4 : a = x.get y.length := by simpa using h4
    have hyT : y ∈ T := mem_of_append (mem_of_prefix hpr hlT)
    have h5 : a = (S ⟨y, hyT⟩ hpo).val := by
      rw [h4, hf y.length hpo, ← h3, hσ y hyT hpo]
    exact Subtype.ext h5

open Descriptive Descriptive.Tree GaleStewartGame Stream'.Discrete in
/-- Borel determinacy (Martin), in the only form that is used. `W` is Borel for the product of the
discrete topologies; player 0 moves at the positions of even length and wants the run in `W`. -/
theorem borel_determinacy_interface {α : Type} (T : Set (List α)) (hnil : [] ∈ T)
    (hpre : ∀ (l : List α) (a : α), l ++ [a] ∈ T → l ∈ T) (hext : ∀ l ∈ T, ∃ a, l ++ [a] ∈ T)
    (W : Set (ℕ → α))
    (hW : MeasurableSet[@borel _ (@Pi.topologicalSpace ℕ (fun _ => α) fun _ => ⊥)] W) :
    (∃ σ : List α → α, (∀ l ∈ T, Even l.length → l ++ [σ l] ∈ T) ∧
      ∀ x : ℕ → α, (∀ n, seg x n ∈ T) → (∀ n, Even n → x n = σ (seg x n)) → x ∈ W) ∨
    (∃ τ : List α → α, (∀ l ∈ T, Odd l.length → l ++ [τ l] ∈ T) ∧
      ∀ x : ℕ → α, (∀ n, seg x n ∈ T) → (∀ n, Odd n → x n = τ (seg x n)) → x ∉ W) := by
  obtain ⟨a₀, -⟩ := hext [] hnil
  have : Inhabited α := ⟨a₀⟩
  let T' : tree α := ⟨T, fun l a h => hpre l a h⟩
  let G : Game α := ⟨T', {x | (x.val : ℕ → α) ∈ W}⟩
  have hB : MeasurableSet[borel _] G.payoff := by
    let m1 : MeasurableSpace (Stream' α) := borel _
    have : BorelSpace (Stream' α) := ⟨rfl⟩
    let m2 : MeasurableSpace (body T') := borel _
    have : BorelSpace (body T') := ⟨rfl⟩
    have hc : Continuous (Subtype.val : body T' → Stream' α) := continuous_subtypeVal
    exact hc.measurable hW
  have hP : IsPruned G.tree := fun x => by
    obtain ⟨a, ha⟩ := hext x.val x.property; exact ⟨⟨a, ha⟩⟩
  obtain ⟨p, S, hS⟩ := borel_determinacy hB hP
  obtain ⟨σ, h1, h2⟩ := exists_strategy_fun T' p S
  cases p with
  | zero =>
    refine Or.inl ⟨σ, fun l hl he => h1 l hl (Nat.even_iff.mp he), fun x hx hf => ?_⟩
    obtain ⟨y, hy, hyx⟩ := hS (h2 (show Stream' α from x) hx fun n hn => hf n (Nat.even_iff.mpr hn))
    have hy : (y.val : ℕ → α) ∈ W := hy
    rw [hyx] at hy; exact hy
  | one =>
    refine Or.inr ⟨σ, fun l hl he => h1 l hl (Nat.odd_iff.mp he), fun x hx hf => ?_⟩
    obtain ⟨y, hy, hyx⟩ := hS (h2 (show Stream' α from x) hx fun n hn => hf n (Nat.odd_iff.mpr hn))
    have hy : (y.val : ℕ → α) ∉ W := hy
    rw [hyx] at hy; exact hy

end Uniq
