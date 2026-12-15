/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorMove.Geometry
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Regularity
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! A changed edge on a minimizing route is paid for by a local contact at its tail. -/

@[expose] public section

open MeasureTheory Set Filter SimpleGraph
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem cor_move_label_true {k N : ℤ} {S T : Finset ℤ} {G H : ℤ → ℝ}
    {c : ℝ} {ω : Config 1} {e : Edge 1}
    (h : ∀ x ∈ (e : Sym2 (Vertex 1)),
      corArrival k N (↑S) G 0 ω x < corArrival k N (↑T) H c ω x) :
    corFirstFamilyEdge k N S T G H c ω e = true := by
  classical
  unfold corFirstFamilyEdge
  apply decide_eq_true
  let D := corArrivalMin k N (↑S) (↑T) G H c ω
  have hm : ∃ x ∈ (e : Sym2 (Vertex 1)), ∀ y ∈ (e : Sym2 (Vertex 1)), D x ≤ D y := by
    induction (e : Sym2 (Vertex 1)) using Sym2.inductionOn with
    | _ u v =>
      rcases le_total (D u) (D v) with huv | hvu
      · exact ⟨u, Sym2.mem_mk_left _ _, fun y hy =>
          (Sym2.mem_iff.mp hy).elim (fun h => h ▸ le_rfl) (fun h => h ▸ huv)⟩
      · exact ⟨v, Sym2.mem_mk_right _ _, fun y hy =>
          (Sym2.mem_iff.mp hy).elim (fun h => h ▸ hvu) (fun h => h ▸ le_rfl)⟩
  obtain ⟨x, hx, hm⟩ := hm
  exact ⟨x, hx, h x hx, hm⟩

theorem cor_move_label_of_endpoints {k N : ℤ} {S T : Finset ℤ} {G H : ℤ → ℝ}
    {c : ℝ} {ω : Config 1} {e : Edge 1} (a : Bool)
    (h : ∀ x ∈ (e : Sym2 (Vertex 1)),
      if a then corArrival k N (↑S) G 0 ω x < corArrival k N (↑T) H c ω x
      else corArrival k N (↑T) H c ω x < corArrival k N (↑S) G 0 ω x) :
    corFirstFamilyEdge k N S T G H c ω e = a := by
  classical
  cases a
  · unfold corFirstFamilyEdge
    apply decide_eq_false
    rintro ⟨x, hx, hlt, _⟩
    exact (h x hx).not_gt hlt
  · exact cor_move_label_true h

private theorem cor_move_label_witness {k N : ℤ} {S T : Finset ℤ} {G H : ℤ → ℝ}
    {c : ℝ} {ω : Config 1} {e : Edge 1} (he : e ∈ corStripEdges k 0 N)
    (htie : ∀ x : Vertex 1, corInStrip k 0 N x →
      corArrival k N (↑S) G 0 ω x ≠ corArrival k N (↑T) H c ω x) :
    ∃ x ∈ (e : Sym2 (Vertex 1)), if corFirstFamilyEdge k N S T G H c ω e
      then corArrival k N (↑S) G 0 ω x < corArrival k N (↑T) H c ω x
      else corArrival k N (↑T) H c ω x < corArrival k N (↑S) G 0 ω x := by
  classical
  cases hl : corFirstFamilyEdge k N S T G H c ω e with
  | false =>
    by_contra! h
    have ht := cor_move_label_true (fun x hx =>
      (le_of_not_gt (fun hlt => h x hx (by simpa only [Bool.false_eq_true, ite_false] using
        hlt))).lt_of_ne
        (htie x (he.1 x hx)))
    rw [hl] at ht
    contradiction
  | true =>
    unfold corFirstFamilyEdge at hl
    obtain ⟨x, hx, hlt, _⟩ := of_decide_eq_true hl
    exact ⟨x, hx, hlt⟩

private def corMoveLocalEdges (k N : ℤ) (p : Vertex 1) : Set (Edge 1) :=
  corStripEdges k 0 N ∩ corInternalEdges (corBox k p 10)

private theorem cor_move_localEdges_finite (k N : ℤ) (p : Vertex 1) :
    (corMoveLocalEdges k N p).Finite :=
  (corInternalEdges_finite (corBox_finite k p 10)).subset inter_subset_right

private theorem cor_move_localWeight_eq (k N : ℤ) (ω : Config 1) (p : Vertex 1) :
    corLocalWeight k N ω p = 1 + ∑ e ∈ (cor_move_localEdges_finite k N p).toFinset, ω e := by
  classical
  let : Fintype {e // e ∈ corStripEdges k 0 N ∩ corInternalEdges (corBox k p 10)} :=
    (cor_move_localEdges_finite k N p).fintype
  unfold corLocalWeight
  rw [tsum_fintype]
  congr 1
  apply Finset.sum_bij (fun e _ => e.val)
  · intro e _
    exact (Set.Finite.mem_toFinset _).mpr e.property
  · intro a _ b _ hab
    exact Subtype.val_injective hab
  · intro e he
    exact ⟨⟨e, (Set.Finite.mem_toFinset _).mp he⟩, Finset.mem_univ _, rfl⟩
  · intros
    rfl

private theorem cor_move_walkCost_le_sum (ω : Config 1) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : p.IsPath) (E : Finset (Edge 1))
    (hE : ∀ d ∈ p.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ E) :
    walkCost ω p ≤ ∑ e ∈ E, ω e := by
  classical
  induction p generalizing E with
  | nil => exact zero_le
  | @cons u v w h p ih =>
    let e : Edge 1 := ⟨s(u, v), h⟩
    have he : e ∈ E := hE ⟨(u, v), h⟩ (by simp)
    have hnodup := (Walk.isPath_def _).mp hp
    rw [Walk.support_cons, List.nodup_cons] at hnodup
    have hp' := (Walk.isPath_def _).mpr hnodup.2
    have htail (d : (latticeGraph 1).Dart) (hd : d ∈ p.darts) :
        (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ E.erase e := by
      refine Finset.mem_erase.mpr ⟨fun hde => hnodup.1 ?_, hE d (by simp [hd])⟩
      have hh : d.edge = s(u, v) := congrArg Subtype.val hde
      have hEdge : s(u, v) ∈ p.edges := by
        rw [← hh, Walk.edges_eq_map_darts]
        exact List.mem_map_of_mem hd
      exact p.mem_support_of_mem_edges hEdge (Sym2.mem_mk_left _ _)
    change ω e + walkCost ω p ≤ _
    exact (add_le_add_right (ih hp' (E.erase e) htail) _).trans_eq
      (Finset.add_sum_erase E ω he)

private theorem cor_move_local_time_le {k N : ℤ} (hk : |k| ≤ 1) (hN : 2 ≤ N)
    (ω : Config 1) {p x : Vertex 1} (hp : corInStrip k 0 N p)
    (hx : corInStrip k 0 N x) (hbox : x ∈ corBox k p 10) :
    (corTime k 0 N ω p x : EReal) ≤ ((corLocalWeight k N ω p : ℝ) : EReal) := by
  have hpbox : p ∈ corBox k p 10 := (mem_corBox_iff k p p 10).mpr (by omega)
  obtain ⟨q, hq, hqin, _⟩ := exists_corWalkIn_box_isPath hk (by simpa using hN)
    (by decide : 1 ≤ (10 : ℕ)) hp hpbox hbox hp hx
  rw [← EReal.coe_nnreal_eq_coe_real]
  apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
  refine (corTimeIn_le_walkCost ω (hqin.mono inter_subset_left)).trans (ENNReal.coe_le_coe.mpr ?_)
  rw [cor_move_localWeight_eq]
  exact (cor_move_walkCost_le_sum ω q hq _ (fun d hd =>
    (Set.Finite.mem_toFinset _).mpr (hqin d hd))).trans (le_add_of_nonneg_left zero_le)

/-- The local weight charged at `p` when it satisfies the corresponding contact test. -/
noncomputable def corMoveVertexCharge (k N : ℤ) (S T : Finset ℤ) (G H f : ℤ → ℝ)
    (c : ℝ) (ω : Config 1) (p : Vertex 1) : ℝ≥0∞ := by
  classical
  exact if corContact k N S T G H f (corLocalWeight k N ω p : ℝ) c ω p then
    (corLocalWeight k N ω p : ℝ≥0∞) else 0

theorem cor_move_donor_charge {k N σ : ℤ} (hk : |k| ≤ 1) (hN : 2 ≤ N) (hσ : |σ| = 1)
    (S T : Finset ℤ) (G H f : ℤ → ℝ) (c : ℝ) (ω : Config 1)
    (htie : ∀ x : Vertex 1, corInStrip k 0 N x →
      corArrival k N (↑S) G 0 ω x ≠ corArrival k N (↑T) H c ω x)
    (d : (latticeGraph 1).Dart) (a : Bool) (hs : corInStrip k 0 N d.fst)
    (hmin : corArrivalMin k N (↑S) (↑T) G H c ω d.fst + corExit k N f ω d.fst =
      corBest k N (↑S) (↑T) G H f c ω)
    (hside : if a
      then corArrival k N (↑S) G 0 ω d.fst < corArrival k N (↑T) H c ω d.fst
      else corArrival k N (↑T) H c ω d.fst < corArrival k N (↑S) G 0 ω d.fst)
    {e' : Edge 1} (he' : e' ∈ corStripEdges k 0 N)
    (heq : corShiftDest k σ (corFirstFamilyEdge k N S T G H c ω e') e' =
      corShiftDest k σ a ⟨d.edge, d.edge_mem⟩) :
    (ω e' : ℝ≥0∞) ≤ (ω ⟨d.edge, d.edge_mem⟩ : ℝ≥0∞) +
      corMoveVertexCharge k N S T G H f c ω d.fst := by
  classical
  let b := corFirstFamilyEdge k N S T G H c ω e'
  change corShiftDest k σ b e' = _ at heq
  by_cases hab : b = a
  · have he : e' = (⟨d.edge, d.edge_mem⟩ : Edge 1) :=
      cor_move_dest_injective k σ a (hab ▸ heq)
    rw [he]
    exact le_add_right le_rfl
  · have hbox := cor_move_donor_in_box hk hσ d a b hab heq
    obtain ⟨x, hx, hlabel⟩ := cor_move_label_witness he' htie
    have hxs := he'.1 x hx
    have htime := cor_move_local_time_le hk hN ω hs hxs (hbox x hx)
    have hself := cor_move_local_time_le hk hN ω hs hs
      ((mem_corBox_iff k d.fst d.fst 10).mpr (by omega))
    have hc : corContact k N S T G H f (corLocalWeight k N ω d.fst : ℝ) c ω d.fst := by
      refine ⟨hs, ?_, ?_⟩
      · rw [hmin]
        exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr (NNReal.coe_nonneg _))
      · change (if b then _ else _) at hlabel
        cases a
        · cases hb : b
          · exact (hab hb).elim
          · rw [hb] at hlabel
            exact ⟨x, d.fst, hxs, hs, htime, hself, hlabel, hside⟩
        · cases hb : b
          · rw [hb] at hlabel
            exact ⟨d.fst, x, hs, hxs, hself, htime, hside, hlabel⟩
          · exact (hab hb).elim
    have hw : ω e' ≤ corLocalWeight k N ω d.fst := by
      rw [cor_move_localWeight_eq]
      have hm : e' ∈ (cor_move_localEdges_finite k N d.fst).toFinset :=
        (Set.Finite.mem_toFinset _).mpr ⟨he', hbox⟩
      exact (Finset.single_le_sum (fun _ _ => zero_le) hm).trans
        (le_add_of_nonneg_left zero_le)
    simp only [corMoveVertexCharge, hc, ite_true]
    exact (ENNReal.coe_le_coe.mpr hw).trans (le_add_left le_rfl)

end FPPLattice
