/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.Canonical
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! A reduced structure may be described using any finite active position
type. Passing to the fixed Pattern representation preserves its density. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

theorem cut_of_connected {A : Type*} [Fintype A] (G : SimpleGraph A)
    (conn : G.Connected) (S : Finset A) (hn : S.Nonempty) (hproper : S ≠ Finset.univ) :
    ∃ i ∈ S, ∃ j, j ∉ S ∧ G.Adj i j := by
  classical
  obtain ⟨u, hu⟩ := hn
  obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
    by_contra! h
    exact hproper (Finset.eq_univ_of_forall h)
  by_contra! hcross
  have stays {x y : A} (path : G.Walk x y) : x ∈ S → y ∈ S := by
    induction path with
    | nil => exact id
    | cons edge _ ih =>
      intro h
      apply ih
      by_contra hout
      exact hcross _ h _ hout edge
  obtain ⟨path⟩ := conn u v
  exact hv (stays path hu)

/-- Reindex a reduced structure with two marked active edges and at most
seven positions, then take its canonical representative. -/
theorem reduced_density_exists {A V : Type*} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (G : SimpleGraph A) [DecidableRel G.Adj] (conn : G.Connected)
    (p q : A × A) (hp : G.Adj p.1 p.2) (hq : G.Adj q.1 q.2)
    (leaves : A → Nat) (hs : Fintype.card A + ∑ i, leaves i ≤ 7) :
    ∃ K : Pattern, tK K H w D = density H w D (fun x y => decide (G.Adj x y)) p q leaves := by
  let : Nontrivial A := ⟨⟨p.1, p.2, hp.ne⟩⟩
  have hcard : 2 ≤ Fintype.card A := Fintype.one_lt_card
  let n : Fin 6 := ⟨Fintype.card A - 2, by omega⟩
  have hn : Fintype.card A = n.val + 2 := (Nat.sub_add_cancel hcard).symm
  let e : A ≃ Fin (n.val + 2) := (Fintype.equivFin A).trans (finCongr hn)
  let adj (i j : Fin (n.val + 2)) : Bool := decide (G.Adj (e.symm i) (e.symm j))
  have hadjSymm (i j : Fin (n.val + 2)) : adj i j = adj j i :=
    Bool.eq_iff_iff.mpr (by simp [adj, G.adj_comm (u := e.symm i) (v := e.symm j)])
  have hadjLoop (i : Fin (n.val + 2)) : adj i i = false := by simp [adj]
  have hb (i : A) : leaves i < 6 := by
    have hle : leaves i ≤ ∑ j, leaves j :=
      Finset.single_le_sum (f := leaves) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let T : LabelledPattern (n.val + 2) :=
    ⟨Stability.encodeMask adj, Prod.map e e p, Prod.map e e q, fun i => ⟨leaves (e.symm i), hb _⟩⟩
  have hadj (i j : Fin (n.val + 2)) : T.adjacent i j = adj i j :=
    Stability.encodeMask_correct adj hadjSymm hadjLoop i j
  have hconn : T.activeConnected := by
    intro S hS hProper
    let Aset := S.map e.symm.toEmbedding
    have hProper' : Aset ≠ Finset.univ := by
      intro he
      have := congrArg (Finset.map e.toEmbedding) he
      exact hProper (by simpa [Aset, Finset.map_map] using this)
    obtain ⟨i, hi, j, hj, hij⟩ := cut_of_connected G conn Aset hS.map hProper'
    have hmem (i : A) : i ∈ Aset ↔ e i ∈ S := by simp [Aset]
    exact ⟨e i, (hmem i).mp hi, e j, fun h => hj ((hmem j).mpr h), by
      simp [hadj, adj, hij]⟩
  have hs' : n.val + 2 + ∑ i, (T.leaves i).val ≤ 7 := by
    change n.val + 2 + ∑ i, leaves (e.symm i) ≤ 7
    rw [e.symm.sum_comp leaves, ← hn]
    exact hs
  have hp' : T.adjacent T.firstMark.1 T.firstMark.2 = true := by
    change T.adjacent (e p.1) (e p.2) = true
    simp [hadj, adj, hp]
  have hq' : T.adjacent T.secondMark.1 T.secondMark.2 = true := by
    change T.adjacent (e q.1) (e q.2) = true
    simp [hadj, adj, hq]
  refine ⟨canonicalPattern T hs' hconn hp' hq', ?_⟩
  rw [density_canonical]
  symm
  apply density_relabel H w D e _ _ _ _ _ _ _ _
  · intro i j
    simp [hadj, adj]
  · intro i
    change leaves i = leaves (e.symm (e i))
    rw [e.symm_apply_apply]
  · exact Or.inl rfl
  · exact Or.inl rfl

end EN.Certificate
