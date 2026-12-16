/-
Copyright (c) 2026 Jason Cantarella and Seth Nelson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Cantarella and Seth Nelson
-/

/-
Modified from designbynumbers/samc-lean for Lean Pool.
The original MIT copyright and permission notice follows.

MIT License

Copyright (c) 2026 Jason Cantarella and Seth Nelson

Permission is hereby granted, free of charge, to any person obtaining a copy of this
software and associated documentation files (the "Software"), to deal in the Software
without restriction, including without limitation the rights to use, copy, modify, merge,
publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons
to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED,
INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR
PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE
FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR
OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
DEALINGS IN THE SOFTWARE.
-/

module

public import LeanPool.Samc.SwapBasics

/-!
Deleting the leaf cycle in Lemma 2.9 and adding it back.  The two vertex
parts are encoded by complementary subtypes.  Intermediate swaps on the
complement need not remain in the reference factor.
-/

@[expose] public section
noncomputable section

namespace Samc
namespace GapStates

open SimpleGraph

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- Put two graphs on complementary vertex sets back into the original host.
For Lemma 2.9, `S` is the leaf cycle and `A` is its fixed state. -/
def joinParts (S : Set V) (A : SimpleGraph S) (B : SimpleGraph ↥(Sᶜ)) : SimpleGraph V where
  Adj v w :=
    (∃ hv : v ∈ S, ∃ hw : w ∈ S, A.Adj ⟨v, hv⟩ ⟨w, hw⟩) ∨
    (∃ hv : v ∉ S, ∃ hw : w ∉ S, B.Adj ⟨v, hv⟩ ⟨w, hw⟩)
  symm := ⟨by
    rintro v w (⟨hv, hw, h⟩ | ⟨hv, hw, h⟩)
    · exact Or.inl ⟨hw, hv, h.symm⟩
    · exact Or.inr ⟨hw, hv, h.symm⟩⟩
  loopless := ⟨by
    rintro v (⟨hv, hw, h⟩ | ⟨hv, hw, h⟩) <;> exact h.ne rfl⟩

omit [Fintype V] in
lemma joinParts_adj (S : Set V) (A : SimpleGraph S) (B : SimpleGraph ↥(Sᶜ))
    (v w : V) :
    (joinParts S A B).Adj v w ↔
      (∃ hv : v ∈ S, ∃ hw : w ∈ S, A.Adj ⟨v, hv⟩ ⟨w, hw⟩) ∨
      (∃ hv : v ∉ S, ∃ hw : w ∉ S, B.Adj ⟨v, hv⟩ ⟨w, hw⟩) := Iff.rfl

omit [Fintype V] in
@[simp] lemma joinParts_adj_left (S : Set V) (A : SimpleGraph S)
    (B : SimpleGraph ↥(Sᶜ)) (v w : S) :
    (joinParts S A B).Adj v w ↔ A.Adj v w := by
  simp [joinParts_adj, v.property, w.property]

omit [Fintype V] in
@[simp] lemma joinParts_adj_right (S : Set V) (A : SimpleGraph S)
    (B : SimpleGraph ↥(Sᶜ)) (v w : ↥(Sᶜ)) :
    (joinParts S A B).Adj v w ↔ B.Adj v w := by
  simp [joinParts_adj, show (v : V) ∉ S from v.property,
    show (w : V) ∉ S from w.property]

omit [Fintype V] in
lemma joinParts_neighbor_left (S : Set V) (A : SimpleGraph S)
    (B : SimpleGraph ↥(Sᶜ)) (v : S) :
    (joinParts S A B).neighborSet v = Subtype.val '' A.neighborSet v := by
  ext w
  simp [SimpleGraph.mem_neighborSet, joinParts_adj, v.property, Set.mem_image,
    Subtype.exists]

omit [Fintype V] in
lemma joinParts_neighbor_right (S : Set V) (A : SimpleGraph S)
    (B : SimpleGraph ↥(Sᶜ)) (v : ↥(Sᶜ)) :
    (joinParts S A B).neighborSet v = Subtype.val '' B.neighborSet v := by
  ext w
  simp [SimpleGraph.mem_neighborSet, joinParts_adj, show (v : V) ∉ S from v.property, Set.mem_image,
    Subtype.exists]

@[simp] lemma joinParts_degree_left (S : Set V) (A : SimpleGraph S)
    (B : SimpleGraph ↥(Sᶜ)) (v : S) :
    (joinParts S A B).degree v = A.degree v := by
  rw [← SimpleGraph.ncard_neighborSet, joinParts_neighbor_left,
    Set.ncard_image_of_injective _ Subtype.val_injective, SimpleGraph.ncard_neighborSet]

@[simp] lemma joinParts_degree_right (S : Set V) (A : SimpleGraph S)
    (B : SimpleGraph ↥(Sᶜ)) (v : ↥(Sᶜ)) :
    (joinParts S A B).degree v = B.degree v := by
  rw [← SimpleGraph.ncard_neighborSet, joinParts_neighbor_right,
    Set.ncard_image_of_injective _ Subtype.val_injective, SimpleGraph.ncard_neighborSet]

/-- Endpoint counts add when the deleted cycle is restored. -/
lemma joinParts_endpoint_count (S : Set V) (A : SimpleGraph S)
    (B : SimpleGraph ↥(Sᶜ)) :
    (Finset.univ.filter (Endpoint (joinParts S A B))).card =
      (Finset.univ.filter (Endpoint A)).card +
      (Finset.univ.filter (Endpoint B)).card := by
  have hleft : (Finset.univ.filter (Endpoint A)).card =
      ((Finset.univ.filter (Endpoint (joinParts S A B))).filter (· ∈ S)).card := by
    apply Finset.card_bij (fun (v : S) _ => (v : V))
    · intro v hv
      simpa [Endpoint] using hv
    · intro v hv w hw h
      exact Subtype.ext h
    · intro v hv
      have hs : v ∈ S := (Finset.mem_filter.mp hv).2
      refine ⟨⟨v, hs⟩, ?_, rfl⟩
      have he := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
      change (joinParts S A B).degree v = 1 at he
      rw [joinParts_degree_left S A B ⟨v, hs⟩] at he
      simpa [Endpoint] using he
  have hright : (Finset.univ.filter (Endpoint B)).card =
      ((Finset.univ.filter (Endpoint (joinParts S A B))).filter (· ∉ S)).card := by
    apply Finset.card_bij (fun (v : ↥(Sᶜ)) _ => (v : V))
    · intro v hv
      simpa [Endpoint, show (v : V) ∉ S from v.property] using hv
    · intro v hv w hw h
      exact Subtype.ext h
    · intro v hv
      have hs : v ∉ S := (Finset.mem_filter.mp hv).2
      refine ⟨⟨v, hs⟩, ?_, rfl⟩
      have he := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
      change (joinParts S A B).degree v = 1 at he
      rw [joinParts_degree_right S A B ⟨v, hs⟩] at he
      simpa [Endpoint] using he
  rw [hleft, hright, Finset.card_filter_add_card_filter_not]

lemma joinParts_isState {G : SimpleGraph V} {S : Set V}
    {A : SimpleGraph S} {B : SimpleGraph ↥(Sᶜ)} {m l : ℕ}
    (hA : IsState (G.induce S) m A) (hB : IsState (G.induce Sᶜ) l B) :
    IsState G (m + l) (joinParts S A B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v w h
    rcases (joinParts_adj S A B v w).mp h with ⟨hv, hw, h⟩ | ⟨hv, hw, h⟩
    · exact hA.1 h
    · exact hB.1 h
  · intro v
    by_cases hv : v ∈ S
    · have h := hA.2.1 ⟨v, hv⟩
      rwa [← joinParts_degree_left S A B ⟨v, hv⟩] at h
    · have h := hB.2.1 ⟨v, hv⟩
      rwa [← joinParts_degree_right S A B ⟨v, hv⟩] at h
  · rw [joinParts_endpoint_count, hA.2.2, hB.2.2, Nat.mul_add]

omit [Fintype V] in
/-- An exchange on the complement commutes with restoring the fixed part. -/
lemma joinParts_exchange (S : Set V) (A : SimpleGraph S)
    (B : SimpleGraph ↥(Sᶜ)) (x y z : ↥(Sᶜ)) (hxy : x ≠ y) :
    joinParts S A (exchange B x y z) =
      exchange (joinParts S A B) (x : V) (y : V) (z : V) := by
  have hxy' : (x : V) ≠ y := fun h => hxy (Subtype.ext h)
  have hx : (x : V) ∉ S := x.property
  have hy : (y : V) ∉ S := y.property
  have hz : (z : V) ∉ S := z.property
  ext v w
  by_cases hv : v ∈ S <;> by_cases hw : w ∈ S
  all_goals
    simp only [exchange_adj _ hxy', joinParts_adj]
    simp [hv, hw, exchange_adj _ hxy, Subtype.ext_iff]
  all_goals aesop

/-- A swap in the graph with the cycle deleted lifts to the same swap in G. -/
lemma lift_swapAt {G : SimpleGraph V} {S : Set V}
    {A : SimpleGraph S} {B B' : SimpleGraph ↥(Sᶜ)} {m l : ℕ}
    (hA : IsState (G.induce S) m A) {x y z : ↥(Sᶜ)}
    (h : SwapAt (G.induce Sᶜ) l B B' x y z) :
    SwapAt G (m + l) (joinParts S A B) (joinParts S A B') x y z := by
  refine ⟨joinParts_isState hA h.1, joinParts_isState hA h.2.1,
    ?_, h.2.2.2.1, ?_, ?_, ?_⟩
  · simpa [Endpoint] using h.2.2.1
  · simpa using h.2.2.2.2.1
  · simpa using h.2.2.2.2.2.1
  · rw [h.eq_exchange, joinParts_exchange S A B x y z h.2.2.2.1.ne]
    exact exchange_edgeSet _ (fun he => h.2.2.2.1.ne (Subtype.ext he))

/-- Every intermediate lifted move changes only edges outside the fixed part. -/
lemma lift_bySwaps {G : SimpleGraph V} {S : Set V}
    {A : SimpleGraph S} {B B' : SimpleGraph ↥(Sᶜ)} {m l : ℕ}
    (hA : IsState (G.induce S) m A)
    (h : BySwaps (G.induce Sᶜ) l B B') :
    BySwaps G (m + l) (joinParts S A B) (joinParts S A B') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨x, y, z, hs⟩ := hs
    exact ih.tail ⟨x, y, z, lift_swapAt hA hs⟩

omit [Fintype V] in
/-- Splitting and restoring a graph with no edges across the partition
recovers it exactly. -/
lemma joinParts_induce (S : Set V) (Γ : SimpleGraph V)
    (hclosed : ∀ ⦃v w⦄, Γ.Adj v w → (v ∈ S ↔ w ∈ S)) :
    joinParts S (Γ.induce S) (Γ.induce Sᶜ) = Γ := by
  ext v w
  rw [joinParts_adj]
  constructor
  · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact h
  · intro h
    by_cases hv : v ∈ S
    · exact Or.inl ⟨hv, (hclosed h).mp hv, h⟩
    · exact Or.inr ⟨hv, fun hw => hv ((hclosed h).mpr hw), h⟩

omit [Fintype V] in
/-- In particular, all states lying in T split across any T-cycle. -/
lemma joinParts_cycle (T Γ : SimpleGraph V) (C : T.ConnectedComponent)
    (hΓ : Γ ≤ T) :
    joinParts C.supp (Γ.induce C.supp) (Γ.induce C.suppᶜ) = Γ := by
  apply joinParts_induce
  intro v w h
  exact C.mem_supp_congr_adj (hΓ h)

end GapStates
end Samc
