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

public import LeanPool.Samc.EdgeSwapsBasics
public import LeanPool.Samc.GapStatesLifting
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! The graph H of T-cycles and the leaf-cycle choice in Lemma 2.9. -/

@[expose] public section
noncomputable section
namespace Samc
namespace GapStates
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

omit [Fintype V] in
lemma cycleGraph_reachable {G T : SimpleGraph V} {v w : V}
    (h : G.Reachable v w) :
    (cycleGraph G T).Reachable (T.connectedComponentMk v) (T.connectedComponentMk w) := by
  obtain ⟨walk⟩ := h
  exact Samc.cycleGraph_reachable_of_walk walk

omit [Fintype V] in
/-- The connected host gives the connected graph H used by the paper. -/
lemma cycleGraph_connected {G T : SimpleGraph V} (hG : G.Connected) :
    (cycleGraph G T).Connected := by
  exact Samc.cycleGraph_connected hG

omit [Fintype V] in
/-- With more than one cycle, choose a leaf of a spanning tree of H.
The complement is connected in that tree and hence also in H; no assumption
that H itself is a tree is needed. -/
lemma exists_leaf_cycle {G T : SimpleGraph V} (hG : G.Connected)
    [Fintype T.ConnectedComponent] [Nontrivial T.ConnectedComponent] :
    ∃ (H₀ : SimpleGraph T.ConnectedComponent) (C : T.ConnectedComponent),
      H₀ ≤ cycleGraph G T ∧ H₀.IsTree ∧ H₀.degree C = 1 ∧
      ((cycleGraph G T).induce {C}ᶜ).Connected := by
  obtain ⟨H₀, hsub, htree⟩ := (cycleGraph_connected (T := T) hG).exists_isTree_le
  obtain ⟨C, hC⟩ := htree.exists_vert_degree_one_of_nontrivial
  refine ⟨H₀, C, hsub, htree, hC, ?_⟩
  exact (htree.connected.induce_compl_singleton_of_degree_eq_one hC).mono
    (fun _ _ h => hsub h)

/-- The restriction of a 2-factor to the complement of one of its cycles
still has degree two everywhere. -/
lemma factor_outside_cycle {G T : SimpleGraph V} (hT : IsTwoFactor G T)
    (C : T.ConnectedComponent) :
    IsTwoFactor (G.induce C.suppᶜ) (T.induce C.suppᶜ) := by
  refine ⟨fun _ _ h => hT.1 h, ?_⟩
  intro v
  have hout : T.neighborSet v ⊆ C.suppᶜ := by
    intro w hw
    exact fun hwC => v.property ((C.mem_supp_congr_adj hw).mpr hwC)
  exact (SimpleGraph.degree_induce_of_neighborSet_subset hout).trans (hT.2 v)

omit [Fintype V] in
/-- Paths within a remaining T-cycle stay in the graph with C deleted. -/
lemma reachable_outside_same_cycle {G T : SimpleGraph V} (hT : T ≤ G)
    (C C' : T.ConnectedComponent) (hne : C' ≠ C)
    {v w : V} (hv : v ∈ C'.supp) (hw : w ∈ C'.supp) :
    ∃ (hvout : v ∉ C.supp) (hwout : w ∉ C.supp),
      (G.induce C.suppᶜ).Reachable ⟨v, hvout⟩ ⟨w, hwout⟩ := by
  have hout : ∀ x ∈ C'.supp, x ∉ C.supp := fun x hx hxc =>
    hne (ConnectedComponent.eq_of_common_vertex hx hxc)
  let f : C'.toSimpleGraph →g G.induce C.suppᶜ :=
    { toFun := fun x => ⟨x, hout x x.property⟩
      map_rel' := fun h => hT h }
  exact ⟨hout v hv, hout w hw, (C'.reachable_toSimpleGraph hv hw).map f⟩

omit [Fintype V] in
/-- Lift a walk of remaining cycles to a walk in the remaining host. -/
lemma reachable_outside_of_cycleWalk {G T : SimpleGraph V} (hT : T ≤ G)
    (C : T.ConnectedComponent)
    {X Y : ↥({C}ᶜ : Set T.ConnectedComponent)}
    (p : ((cycleGraph G T).induce {C}ᶜ).Walk X Y) :
    ∀ v ∈ X.val.supp, ∀ w ∈ Y.val.supp,
      ∃ (hv : v ∉ C.supp) (hw : w ∉ C.supp),
        (G.induce C.suppᶜ).Reachable ⟨v, hv⟩ ⟨w, hw⟩ := by
  induction p with
  | @nil X =>
    intro v hv w hw
    exact reachable_outside_same_cycle hT C X.val X.property hv hw
  | @cons X Y Z h p ih =>
    intro v hv w hw
    obtain ⟨_, a, ha, b, hb, hab⟩ := h
    obtain ⟨hvout, haout, hva⟩ :=
      reachable_outside_same_cycle hT C X.val X.property hv ha
    obtain ⟨hbout, hwout, hbw⟩ := ih b hb w hw
    have hab' : (G.induce C.suppᶜ).Adj ⟨a, haout⟩ ⟨b, hbout⟩ := hab
    exact ⟨hvout, hwout, hva.trans (hab'.reachable.trans hbw)⟩

omit [Fintype V] in
/-- Deleting the leaf cycle preserves host connectivity, by the spanning
tree argument at the level of cycles. -/
lemma connected_outside_cycle {G T : SimpleGraph V} (hT : T ≤ G)
    (C : T.ConnectedComponent)
    (hH : ((cycleGraph G T).induce {C}ᶜ).Connected) :
    (G.induce C.suppᶜ).Connected := by
  have : Nonempty ↥(C.suppᶜ) := by
    obtain ⟨X⟩ := hH.nonempty
    obtain ⟨v, hv⟩ := X.val.nonempty_supp
    refine ⟨⟨v, ?_⟩⟩
    intro hvC
    exact X.property (ConnectedComponent.eq_of_common_vertex hv hvC)
  refine ⟨?_⟩
  intro v w
  let X : ↥({C}ᶜ : Set T.ConnectedComponent) := ⟨T.connectedComponentMk v, v.property⟩
  let Y : ↥({C}ᶜ : Set T.ConnectedComponent) := ⟨T.connectedComponentMk w, w.property⟩
  obtain ⟨p⟩ := hH X Y
  obtain ⟨_, _, hp⟩ := reachable_outside_of_cycleWalk hT C p v rfl w rfl
  exact hp

omit [Fintype V] in
/-- The leaf construction supplies an actual transfer edge into C and a
connected host after C is deleted. -/
lemma exists_leaf_with_transfer [Finite V] {G T : SimpleGraph V} (hG : G.Connected)
    (hT : T ≤ G) [Nontrivial T.ConnectedComponent] :
    ∃ (C : T.ConnectedComponent) (x y : V),
      x ∈ C.supp ∧ y ∉ C.supp ∧ G.Adj x y ∧ (G.induce C.suppᶜ).Connected := by
  let : Fintype T.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨H₀, C, hsub, _, hleaf, hconn⟩ := exists_leaf_cycle (T := T) hG
  obtain ⟨C', hadj⟩ := (H₀.degree_pos_iff_exists_adj C).mp (by omega)
  obtain ⟨hne, x, hx, y, hy, hxy⟩ := hsub hadj
  exact ⟨C, x, y, hx,
    fun hyC => hne (ConnectedComponent.eq_of_common_vertex hyC hy), hxy,
    connected_outside_cycle hT C hconn⟩

/-- A remaining long cycle supplies the strict vertex bound needed to
apply Lemma 2.7 with the smaller chain count. -/
lemma room_outside_cycle {T : SimpleGraph V} {k l : ℕ} (hl : l ≤ k)
    (hlong : LongCycles T k) (C : T.ConnectedComponent)
    (hne : Nonempty ↥(C.suppᶜ)) : 2 * l < Fintype.card ↥(C.suppᶜ) := by
  obtain ⟨v⟩ := hne
  let C' := T.connectedComponentMk v
  have hout : ∀ x ∈ C'.supp, x ∉ C.supp := by
    intro x hx hxC
    have he : C' = C := ConnectedComponent.eq_of_common_vertex hx hxC
    exact v.property he
  let f : C'.supp → ↥(C.suppᶜ) := fun x => ⟨x, hout x x.property⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (congrArg (fun q : ↥(C.suppᶜ) => (q : V)) h)
  have hcard := Nat.card_le_card_of_injective f hf
  have hlong' := hlong C'
  simp only [Nat.card_eq_fintype_card] at hcard hlong'
  omega

end GapStates
end Samc
