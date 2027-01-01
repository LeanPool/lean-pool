/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReducedFlags
public import LeanPool.ErdosNesetril.Certificate.AdjacencyPartition
public import LeanPool.ErdosNesetril.Certificate.GraphSearch
public import LeanPool.ErdosNesetril.Certificate.Structures

/-! Decode a flag key with proofs of its prescribed type, active mark, and
admissibility. The connectivity criterion uses finite cuts. -/

@[expose] public section

namespace EN.Certificate

theorem connected_iff_cut {V : Type*} [Fintype V]
    (H : SimpleGraph V) :
    H.Connected ↔ (Finset.univ : Finset V).Nonempty ∧
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
        ∃ i ∈ S, ∃ j : V, j ∉ S ∧ H.Adj i j := by
  constructor
  · intro h
    exact ⟨Finset.univ_nonempty_iff.mpr h.nonempty, cut_of_connected H h⟩
  · rintro ⟨hV, hcut⟩
    let : Nonempty V := Finset.univ_nonempty_iff.mp hV
    refine ⟨fun u v => ?_⟩
    classical
    let S := Finset.univ.filter (H.Reachable u)
    have hs (w : V) : w ∈ S ↔ H.Reachable u w := by simp [S]
    by_contra huv
    have hp : S ≠ Finset.univ := fun h => huv ((hs v).mp (h ▸ Finset.mem_univ v))
    obtain ⟨i, hi, j, hj, hij⟩ := hcut S ⟨u, (hs u).mpr SimpleGraph.Reachable.rfl⟩ hp
    exact hj ((hs j).mpr (((hs i).mp hi).trans hij.reachable))

/-- The graph of a bit mask on k positions. -/
def graphFromMask (k mask : Nat) : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ mask.testBit (LabelledPattern.pairIndex i j) = true
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa only [pairIndex_comm (i := j) (j := i)] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (k mask : Nat) : DecidableRel (graphFromMask k mask).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ mask.testBit (LabelledPattern.pairIndex i j) =
    true))

theorem maskGraph_connected {n : Fin 6} (m : ActiveMask n) :
    (graphFromMask (n.val + 2) m.val).Connected ↔ Stability.ConnectedAdj (maskAdj m) := by
  have hAdj (a b : Fin (n.val + 2)) :
      (graphFromMask (n.val + 2) m.val).Adj a b ↔ maskAdj m a b = true := by
    simp [graphFromMask, maskAdj, LabelledPattern.adjacent, bne_iff_ne]
  rw [connected_iff_cut]
  simp only [Finset.univ_nonempty_iff, Fin.pos_iff_nonempty.mp (by omega : 0 < n.val + 2), true_and,
    Stability.ConnectedAdj, hAdj]

/-- Decode the type's adjacency and active status. -/
def TypeKey.graph (t : TypeKey) : SimpleGraph (Fin t.size) := graphFromMask t.size t.mask

instance (t : TypeKey) : DecidableRel t.graph.Adj :=
  inferInstanceAs (DecidableRel (graphFromMask t.size t.mask).Adj)

/-- Read the active status of a root position from the type key. -/
def TypeKey.status (t : TypeKey) (v : Fin t.size) : Bool :=
  t.active.testBit v.val

/-- Decode the finite graph on the root and extension positions of a flag. -/
def graphOfFlag (t : TypeKey) (f : FlagKey) : SimpleGraph (Fin t.size ⊕ Fin f.extensionSize) :=
  (graphFromMask (t.size + f.extensionSize) f.mask).comap finSumFinEquiv

instance (t : TypeKey) (f : FlagKey) : DecidableRel (graphOfFlag t f).Adj :=
  inferInstanceAs (DecidableRel ((graphFromMask (t.size + f.extensionSize) f.mask).comap
    (finSumFinEquiv : Fin t.size ⊕ Fin f.extensionSize ≃ Fin (t.size + f.extensionSize))).Adj)

/-- Read the active bit at the specified extension position. -/
def flagStatus (t : TypeKey) (f : FlagKey) (v : Fin f.extensionSize) : Bool :=
  f.active.testBit (t.size + v.val)

/-- Recover an original position from the disjoint union of the active root and extension. -/
def activePosition {R X : Type*} (r : R → Bool) (a : X → Bool) :
    R ⊕ X → Option (ActivePositions r ⊕ ActivePositions a)
  | .inl v => if h : r v = true then some (.inl ⟨v, h⟩) else none
  | .inr v => if h : a v = true then some (.inr ⟨v, h⟩) else none

/-- Decode the distinguished edge of a flag into its active positions. -/
def markOfFlag (t : TypeKey) (f : FlagKey) :
    Option ((ActivePositions t.status ⊕ ActivePositions (flagStatus t f)) ×
      (ActivePositions t.status ⊕ ActivePositions (flagStatus t f))) := do
  let (x, y) ← (pairs (t.size + f.extensionSize))[f.mark]?
  if hx : x < t.size + f.extensionSize then
    if hy : y < t.size + f.extensionSize then
      let a ← activePosition t.status (flagStatus t f) (finSumFinEquiv.symm ⟨x, hx⟩)
      let b ← activePosition t.status (flagStatus t f) (finSumFinEquiv.symm ⟨y, hy⟩)
      return (a, b)
    else none
  else none

instance decidablePeripheralAdj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (status : V → Bool) : DecidableRel (peripheral G status).Adj :=
  fun i j => inferInstanceAs (Decidable (G.Adj i j ∧ ¬ (status i = true ∧ status j = true)))

instance decidableFiniteConnected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Decidable G.Connected :=
  decidable_of_iff _ (connected_iff_until G).symm

instance decidableStatusForestTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (status : V → Bool) :
    Decidable (statusForest G status).IsTree :=
  decidable_of_iff ((statusForest G status).Connected ∧
    Fintype.card (statusForest G status).edgeSet + 1 = Fintype.card (Option V)) (by
    rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card])

instance decidableFlagAdmissible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (status : V → Bool) :
    Decidable (flagAdmissible G status) := by
  let P :=
    (G.induce {u | status u = true}).Connected ∧ G.Connected ∧
      Fintype.card (peripheral G status).edgeSet + Fintype.card (ActivePositions status) =
        Fintype.card V
  have h : P ↔ flagAdmissible G status := by
    unfold P flagAdmissible
    apply and_congr_right
    intro hA
    simpa only [Nat.card_eq_fintype_card] using (statusForest_isTree_iff G status hA).symm
  exact decidable_of_iff P h

/-- Validate a serialized flag against a supplied type and return its
proof-carrying representation. -/
def decodeFlag (t : TypeKey) (f : FlagKey) :
    Option (RootedFlag t.graph t.status (Fin f.extensionSize)) := do
  let mark ← markOfFlag t f
  let G := graphOfFlag t f
  let a := flagStatus t f
  if htype : ∀ i j : Fin t.size, G.Adj (.inl i) (.inl j) ↔ t.graph.Adj i j then
    if hmark : G.Adj (Sum.map Subtype.val Subtype.val mark.1) (Sum.map Subtype.val Subtype.val
      mark.2) then
      if hadm : flagAdmissible G (Sum.elim t.status a) then
        some ⟨G, inferInstance, a, SimpleGraph.ext (funext fun i => funext fun j => propext
          (htype i j)), mark, hmark, hadm⟩
      else none
    else none
  else none

end EN.Certificate
