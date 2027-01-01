/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Pairing.Pattern
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Loops and double edges in a general configuration model

A stub system is a finite set of stubs `α` with a vertex map `f : α → V`. A pairing of `α`
creates a loop when it pairs two stubs of the same vertex, and a multiple edge when two of
its pairs join the same two vertices.

We index the potential bad structures by labels:
* a *loop label* is `p = (x, y)` with `x < y` and `f x = f y`; it requires the pair `{x, y}`;
* a *double label* is `(p, q, c)` with `p, q` loop labels with `f p.1 < f q.1` and a Boolean
  `c` choosing one of the two ways to pair the stubs of `p` with those of `q`.

`badCount f σ` counts the bad labels present in `σ`. We prove the binomial moment identity
`∑_σ C(Z(σ), k) = ∑_{T ⊆ B, |T| = k} #{σ ⊇ ⋃ T}`.
-/

@[expose] public section

namespace SharpSingularity

open Finset

/-! ### An abstract binomial-moment identity -/

/-- `∑_{x ∈ S} C(#{b ∈ B | P x b}, k) = ∑_{T ⊆ B, |T| = k} #{x ∈ S | ∀ b ∈ T, P x b}`. -/
theorem sum_choose_card_filter {X L : Type*} (S : Finset X) (B : Finset L)
    (P : X → L → Prop) [∀ x, DecidablePred (P x)] [∀ T : Finset L, DecidablePred
      fun x => ∀ b ∈ T, P x b] (k : ℕ) :
    ∑ x ∈ S, (B.filter (P x)).card.choose k =
      ∑ T ∈ B.powersetCard k, (S.filter fun x => ∀ b ∈ T, P x b).card := by
  classical
  have h1 : ∀ x, (B.filter (P x)).card.choose k =
      ((B.powersetCard k).filter fun T => ∀ b ∈ T, P x b).card := by
    intro x
    rw [← card_powersetCard]
    congr 1
    ext T
    simp only [mem_powersetCard, mem_filter, subset_iff]
    constructor
    · rintro ⟨hT, hk⟩
      exact ⟨⟨fun b hb => (hT hb).1, hk⟩, fun b hb => (hT hb).2⟩
    · rintro ⟨⟨hT, hk⟩, hP⟩
      exact ⟨fun b hb => ⟨hT hb, hP b hb⟩, hk⟩
  simp_rw [h1, card_filter]
  exact sum_comm

variable {α V : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
  [Fintype V] [DecidableEq V] [LinearOrder V] (f : α → V)

/-! ### Labels of bad structures -/

/-- Loop labels: ordered stub pairs `x < y` at the same vertex. -/
noncomputable def loopLabels : Finset (α × α) :=
  univ.filter fun p => p.1 < p.2 ∧ f p.1 = f p.2

/-- Labels of bad structures. -/
abbrev BadLabel (α : Type*) := (α × α) ⊕ ((α × α) × (α × α) × Bool)

/-- Double labels: two loop labels at vertices `f p.1 < f q.1` and a matching choice. -/
noncomputable def doubleLabels : Finset ((α × α) × (α × α) × Bool) :=
  (loopLabels f ×ˢ loopLabels f ×ˢ univ).filter fun t => f t.1.1 < f t.2.1.1

/-- All bad labels. -/
noncomputable def badLabels : Finset (BadLabel α) :=
  (loopLabels f).map Function.Embedding.inl ∪ (doubleLabels f).map Function.Embedding.inr

/-- The stub pairs required by a label. -/
def req : BadLabel α → Finset (Sym2 α)
  | Sum.inl p => {s(p.1, p.2)}
  | Sum.inr (p, q, false) => {s(p.1, q.1), s(p.2, q.2)}
  | Sum.inr (p, q, true) => {s(p.1, q.2), s(p.2, q.1)}

/-- The number of bad structures (loops and double edges) present in a pairing. -/
noncomputable def badCount (σ : Equiv.Perm α) : ℕ := by
  classical
  exact ((badLabels f).filter fun b => ContainsPairs σ (req b)).card

omit [Fintype α] [LinearOrder α] in
theorem containsPairs_biUnion {σ : Equiv.Perm α} {T : Finset (BadLabel α)} :
    ContainsPairs σ (T.biUnion req) ↔ ∀ b ∈ T, ContainsPairs σ (req b) := by
  simp only [ContainsPairs, mem_biUnion]
  constructor
  · intro h b hb e he; exact h e ⟨b, hb, he⟩
  · rintro h e ⟨b, hb, he⟩; exact h b hb e he

open Classical in
omit [Fintype V] in
/-- **Binomial moments of the bad count.** -/
theorem sum_choose_badCount (k : ℕ) :
    ∑ σ ∈ allPairings α, (badCount f σ).choose k =
      ∑ T ∈ (badLabels f).powersetCard k,
        ((allPairings α).filter fun σ => ContainsPairs σ (T.biUnion req)).card := by
  classical
  unfold badCount
  rw [sum_choose_card_filter]
  refine sum_congr rfl fun T _ => ?_
  congr 1
  exact filter_congr fun σ _ => containsPairs_biUnion.symm

/-- The number of loop labels `L = ∑_v C(deg v, 2)`. -/
noncomputable def numLoops : ℕ := (loopLabels f).card

/-- The number of double labels. -/
noncomputable def numDoubles : ℕ := (doubleLabels f).card

omit [Fintype V] in
theorem card_badLabels_split : ∀ k,
    ((badLabels f).powersetCard k).card =
      ∑ a ∈ range (k + 1), (numLoops f).choose a * (numDoubles f).choose (k - a) := by
  intro k
  rw [card_powersetCard, badLabels, card_union_of_disjoint]
  · simp only [card_map]
    rw [Nat.add_choose_eq]
    rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      (numLoops f).choose a * (numDoubles f).choose b)]
    rfl
  · rw [disjoint_left]
    intro b h1 h2
    simp only [mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, h⟩ := h2
    exact Sum.inr_ne_inl h

end SharpSingularity
