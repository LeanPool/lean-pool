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

public import LeanPool.Samc.GapStatesCycles
public import LeanPool.Samc.EdgeSwaps
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-! Gap counts and Lemma 2.7 on the graph with the leaf cycle deleted. -/

@[expose] public section
noncomputable section
namespace Samc
namespace GapStates
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

omit [Fintype V] in
/-- Recover the deleted edges of a graph lying in a fixed factor.
Using `Finite` keeps this set independent of subtype enumeration instances. -/
def missingEdges [Finite V] (T Γ : SimpleGraph V) : Finset (Sym2 V) :=
  (Set.toFinite (T.edgeSet \ Γ.edgeSet)).toFinset

omit [Fintype V] in
lemma mem_missingEdges [Finite V] (T Γ : SimpleGraph V) (e : Sym2 V) :
    e ∈ missingEdges T Γ ↔ e ∈ T.edgeSet ∧ e ∉ Γ.edgeSet := by
  simp only [missingEdges, Set.Finite.mem_toFinset, Set.mem_sdiff]

lemma missingEdges_eq (T Γ : SimpleGraph V) :
    missingEdges T Γ = T.edgeFinset \ Γ.edgeFinset := by
  ext e
  simp only [mem_missingEdges, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]

omit [Fintype V] in
lemma remove_missingEdges [Finite V] {T Γ : SimpleGraph V} (hΓ : Γ ≤ T) :
    removeEdges T (missingEdges T Γ) = Γ := by
  ext v w
  simp only [removeEdges, SimpleGraph.deleteEdges_adj, Finset.mem_coe,
    mem_missingEdges, SimpleGraph.mem_edgeSet]
  exact ⟨fun h => by tauto, fun h => ⟨hΓ h, by tauto⟩⟩

/-- Degree counting supplies the exact local chain count after restriction.
No parity or endpoint-count assumption is added to the restricted graph. -/
lemma gapSet_missingEdges {G T Γ : SimpleGraph V} (hT : IsTwoFactor G T)
    (hΓ : Γ ≤ T) (hdeg : ∀ v, Γ.degree v = 1 ∨ Γ.degree v = 2) :
    IsGapSet G T (missingEdges T Γ).card (missingEdges T Γ) := by
  have hsub : Γ.edgeFinset ⊆ T.edgeFinset := by
    intro e he
    exact SimpleGraph.mem_edgeFinset.mpr
      (SimpleGraph.edgeSet_mono hΓ (SimpleGraph.mem_edgeFinset.mp he))
  have hlocal : ∀ v, Γ.degree v + (if Endpoint Γ v then 1 else 0) = 2 := by
    intro v
    rcases hdeg v with h | h <;> simp [Endpoint, h]
  have hsum : (∑ v, Γ.degree v) + (Finset.univ.filter (Endpoint Γ)).card =
      2 * Fintype.card V := by
    calc
      _ = ∑ v, (Γ.degree v + if Endpoint Γ v then 1 else 0) := by
        simp [Finset.sum_add_distrib]
      _ = ∑ _v : V, 2 := Finset.sum_congr rfl (fun v _ => hlocal v)
      _ = _ := by simp [Nat.mul_comm]
  have hfactor_count : 2 * T.edgeFinset.card = 2 * Fintype.card V := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    simp [hT.2, Nat.mul_comm]
  have hmissing : (missingEdges T Γ).card + Γ.edgeFinset.card = T.edgeFinset.card := by
    rw [missingEdges_eq]
    exact Finset.card_sdiff_add_card_eq_card hsub
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
  refine ⟨?_, rfl, ?_⟩
  · intro e he
    exact ((mem_missingEdges T Γ e).mp he).1
  · rw [remove_missingEdges hΓ]
    exact ⟨hΓ.trans hT.1, hdeg, by omega⟩

lemma gapSet_of_state {G T Γ : SimpleGraph V} {k : ℕ}
    (hT : IsTwoFactor G T) (hΓ : Γ ≤ T) (hs : IsState G k Γ) :
    IsGapSet G T k (missingEdges T Γ) := by
  have hg := gapSet_missingEdges hT hΓ hs.2.1
  have hn := hg.2.2
  rw [remove_missingEdges hΓ] at hn
  have hc : (missingEdges T Γ).card = k := by
    have h1 := hn.2.2
    have h2 := hs.2.2
    omega
  rwa [hc] at hg

/-- Restoring the fixed part does not depend on which host edges are
available between the two parts. -/
lemma factor_induce {G T : SimpleGraph V} (hT : IsTwoFactor G T) (S : Set V)
    (hclosed : ∀ ⦃v w⦄, T.Adj v w → (v ∈ S ↔ w ∈ S)) :
    IsTwoFactor (G.induce S) (T.induce S) := by
  refine ⟨fun _ _ h => hT.1 h, ?_⟩
  intro v
  have hn : T.neighborSet v ⊆ S := fun w hw => (hclosed hw).mp v.property
  exact (SimpleGraph.degree_induce_of_neighborSet_subset hn).trans (hT.2 v)

/-- Restricting an admissible state to a union of factor components yields
an admissible local gap set, with its own local chain count. -/
lemma gapSet_induce {G T : SimpleGraph V} {k : ℕ} (hT : IsTwoFactor G T)
    (D : Finset (Sym2 V)) (hD : IsGapSet G T k D) (S : Set V)
    (hclosed : ∀ ⦃v w⦄, T.Adj v w → (v ∈ S ↔ w ∈ S)) :
    IsGapSet (G.induce S) (T.induce S)
      (missingEdges (T.induce S) ((removeEdges T D).induce S)).card
      (missingEdges (T.induce S) ((removeEdges T D).induce S)) := by
  apply gapSet_missingEdges (factor_induce hT S hclosed)
  · exact fun _ _ h => h.1
  · intro v
    have hn : (removeEdges T D).neighborSet v ⊆ S :=
      fun w hw => (hclosed hw.1).mp v.property
    have hd := SimpleGraph.degree_induce_of_neighborSet_subset hn
    simp only [← SimpleGraph.ncard_neighborSet] at hd ⊢
    rw [hd]
    simpa only [← SimpleGraph.ncard_neighborSet] using hD.2.2.2.1 v

/-- The local missing-edge set is exactly the original D on that vertex
subtype, rather than a freshly chosen gap configuration. -/
lemma mem_missingEdges_induce {G T : SimpleGraph V} {k : ℕ}
    {D : Finset (Sym2 V)} (hD : IsGapSet G T k D) (S : Set V) (e : Sym2 S) :
    e ∈ missingEdges (T.induce S) ((removeEdges T D).induce S) ↔
      e.map Subtype.val ∈ D := by
  rw [mem_missingEdges]
  induction e using Sym2.ind with
  | _ v w =>
    have hsub : s((v : V), (w : V)) ∈ D → T.Adj v w := fun h => hD.1 h
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj, removeEdges,
      SimpleGraph.deleteEdges_adj, Finset.mem_coe, Sym2.map_mk]
    tauto

/-- The local chain counts add to the original k. This also proves that
fewer than k gaps on C leaves a positive number on its complement. -/
lemma gap_count_partition {G T : SimpleGraph V} {k : ℕ} (hT : IsTwoFactor G T)
    (D : Finset (Sym2 V)) (hD : IsGapSet G T k D) (S : Set V)
    (hclosed : ∀ ⦃v w⦄, T.Adj v w → (v ∈ S ↔ w ∈ S)) :
    (missingEdges (T.induce S) ((removeEdges T D).induce S)).card +
      (missingEdges (T.induce Sᶜ) ((removeEdges T D).induce Sᶜ)).card = k := by
  have hA := (gapSet_induce hT D hD S hclosed).2.2
  have hB := (gapSet_induce hT D hD Sᶜ (fun {_ _} h => not_congr (hclosed h))).2.2
  rw [remove_missingEdges (T := T.induce S)
    (Γ := (removeEdges T D).induce S) (fun _ _ h => h.1)] at hA
  rw [remove_missingEdges (T := T.induce Sᶜ)
    (Γ := (removeEdges T D).induce Sᶜ) (fun _ _ h => h.1)] at hB
  have hB' : IsState (G.induce Sᶜ)
      (missingEdges (T.induce Sᶜ) ((removeEdges T D).induce Sᶜ)).card
      ((removeEdges T D).induce Sᶜ) := by
    convert hB using 1
  have hjoin := joinParts_isState hA hB'
  rw [joinParts_induce S (removeEdges T D) (fun {_ _} h => hclosed h.1)] at hjoin
  have hn := hjoin.2.2
  have hk := hD.2.2.2.2
  omega

/-- Lemma 2.7 applied on a vertex complement, followed by the proved lift.
The fixed part A is unchanged even while the local sequence temporarily
uses edges outside its factor. -/
lemma edge_swaps_outside {G : SimpleGraph V} {S : Set V}
    (F : SimpleGraph ↥(Sᶜ)) (A : SimpleGraph S) (m l : ℕ)
    (hA : IsState (G.induce S) m A)
    (hl : 1 ≤ l) (hconn : (G.induce Sᶜ).Connected)
    (hbip : (G.induce Sᶜ).IsBipartite) (hF : IsTwoFactor (G.induce Sᶜ) F)
    (hroom : 2 * l < Fintype.card ↥(Sᶜ))
    (D : Finset (Sym2 ↥(Sᶜ))) (hD : IsGapSet (G.induce Sᶜ) F l D)
    (f : Sym2 ↥(Sᶜ)) (hf : Occupied (removeEdges F D) f) :
    ∃ D', IsGapSet (G.induce Sᶜ) F l D' ∧ f ∈ D' ∧
      BySwaps G (m + l) (joinParts S A (removeEdges F D))
        (joinParts S A (removeEdges F D')) := by
  obtain ⟨D', hD', hf', hpath⟩ := lem_edge_swaps (G.induce Sᶜ) F l hl hconn hbip hF
    hroom D hD (removeEdges F D) rfl f hf
  exact ⟨D', hD', hf', lift_bySwaps hA hpath⟩

-- Keep subtype enumeration classical here: the computable component-membership
-- instance otherwise makes comparison of finite enumerations unfold reachability.
attribute [-instance] SimpleGraph.instDecidableMemSupp in
/-- The complete delete/apply-2.7/restore step of Lemma 2.9, including the
smaller chain count and the invariance of the entire leaf-cycle state. -/
lemma move_gap_outside_cycle {G T : SimpleGraph V} {k : ℕ}
    (hsetup : StandingHypotheses G T k)
    (D : Finset (Sym2 V)) (hD : IsGapSet G T k D)
    (C : T.ConnectedComponent) (hconn : (G.induce C.suppᶜ).Connected)
    (hl : 0 < (missingEdges (T.induce C.suppᶜ)
      ((removeEdges T D).induce C.suppᶜ)).card)
    (y w : ↥(C.suppᶜ)) (hf : (removeEdges T D).Adj y w) :
    ∃ D', IsGapSet G T k D' ∧ s((y : V), (w : V)) ∈ D' ∧
      BySwaps G k (removeEdges T D) (removeEdges T D') ∧
      (removeEdges T D').induce C.supp = (removeEdges T D).induce C.supp := by
  let S := C.supp
  let Γ := removeEdges T D
  let A := Γ.induce S
  let B := Γ.induce Sᶜ
  let F := T.induce Sᶜ
  let DA := missingEdges (T.induce S) A
  let DB := missingEdges F B
  have hclosed : ∀ ⦃v w⦄, T.Adj v w → (v ∈ S ↔ w ∈ S) :=
    fun {_ _} h => C.mem_supp_congr_adj h
  have hDA : IsGapSet (G.induce S) (T.induce S) DA.card DA := by
    convert gapSet_induce hsetup.factor D hD S hclosed using 1
  have hDB : IsGapSet (G.induce Sᶜ) F DB.card DB := by
    convert gapSet_induce hsetup.factor D hD Sᶜ
      (fun {_ _} h => not_congr (hclosed h)) using 1
  have hA : IsState (G.induce S) DA.card A := by
    have h := hDA.2.2
    rw [show removeEdges (T.induce S) DA = A from
      remove_missingEdges (show A ≤ T.induce S from fun _ _ h => h.1)] at h
    exact h
  have hB : removeEdges F DB = B := remove_missingEdges (fun _ _ h => h.1)
  have hcount : DA.card + DB.card = k := gap_count_partition hsetup.factor D hD S hclosed
  have hroom : 2 * DB.card < Fintype.card ↥(Sᶜ) := by
    have h := room_outside_cycle (k := k) (l := DB.card) (by omega)
      hsetup.long_cycles C hconn.nonempty
    simpa only [← Nat.card_eq_fintype_card] using h
  have hbip : (G.induce Sᶜ).IsBipartite :=
    ⟨hsetup.bipartite.some.comp (SimpleGraph.Embedding.induce Sᶜ).toHom⟩
  have hf' : Occupied (removeEdges F DB) s(y, w) := by
    rw [hB]
    exact hf
  obtain ⟨DB', hDB', hfDB', hpath⟩ := edge_swaps_outside F A DA.card DB.card hA hl hconn
    hbip (factor_outside_cycle hsetup.factor C) hroom DB hDB s(y, w) hf'
  let Γ' := joinParts S A (removeEdges F DB')
  have hΓ' : Γ' ≤ T := by
    intro v w h
    rcases (joinParts_adj S A (removeEdges F DB') v w).mp h with
      ⟨hv, hw, h⟩ | ⟨hv, hw, h⟩ <;> exact h.1
  have hstate : IsState G k Γ' := by
    rw [← hcount]
    exact joinParts_isState hA hDB'.2.2
  have hnew := gapSet_of_state hsetup.factor hΓ' hstate
  have hrestore : removeEdges T (missingEdges T Γ') = Γ' := remove_missingEdges hΓ'
  refine ⟨missingEdges T Γ', hnew, ?_, ?_, ?_⟩
  · rw [mem_missingEdges]
    refine ⟨hf.1, ?_⟩
    change ¬ Γ'.Adj y w
    rw [joinParts_adj_right S A (removeEdges F DB') y w]
    simp [removeEdges, hfDB']
  · rw [hrestore, ← hcount]
    rw [hB] at hpath
    change BySwaps G (DA.card + DB.card) Γ Γ'
    have hjoin : joinParts S A B = Γ := joinParts_cycle T Γ C (fun _ _ h => h.1)
    rwa [hjoin] at hpath
  · rw [hrestore]
    ext v w
    exact joinParts_adj_left S A (removeEdges F DB') v w

end GapStates
end Samc
