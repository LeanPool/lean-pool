/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorMove.Defs
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates

/-! Transverse translation preserves the strip, and colliding edges lie in the local box. -/

public section

open MeasureTheory Set Filter SimpleGraph
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP CurvatureVariance.Infra.Percolation

theorem cor_move_column_add_shift (k σ : ℤ) (x : Vertex 1) :
    corColumn k (x + corVtx k 0 σ) = corColumn k x := by
  simp only [corColumn, Prod.fst_add, Prod.snd_add, Pi.add_apply, corVtx_fst, corVtx_height]
  ring

theorem cor_move_height_add_shift (k σ : ℤ) (x : Vertex 1) :
    (x + corVtx k 0 σ).2 0 = x.2 0 + σ := rfl

theorem cor_move_vtx_add_shift (k l j σ : ℤ) :
    corVtx k l j + corVtx k 0 σ = corVtx k l (j + σ) := by
  apply corVertex_ext
  · simp only [Prod.fst_add, corVtx_fst]
    ring
  · exact cor_move_height_add_shift k σ (corVtx k l j)

theorem cor_move_shift_mem_strip {k N σ : ℤ} {e : Edge 1}
    (he : e ∈ corStripEdges k 0 N) :
    (latticeShift (corVtx k 0 σ)).mapEdgeSet e ∈ corStripEdges k 0 N := by
  refine ⟨fun x hx => ?_, fun ⟨l, hl, hflat⟩ => he.2 ⟨l, hl, fun x hx => ?_⟩⟩
  · rw [coe_latticeShift_mapEdgeSet, Sym2.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa only [corInStrip, cor_move_column_add_shift] using he.1 y hy
  · have hm : x + corVtx k 0 σ ∈
        ((latticeShift (corVtx k 0 σ)).mapEdgeSet e : Sym2 (Vertex 1)) := by
      rw [coe_latticeShift_mapEdgeSet, Sym2.mem_map]
      exact ⟨x, hx, rfl⟩
    simpa only [cor_move_column_add_shift] using hflat _ hm

theorem cor_move_dest_injective (k σ : ℤ) (a : Bool) :
    Function.Injective (corShiftDest k σ a) := by
  cases a
  · exact fun _ _ h => h
  · exact (latticeShift (corVtx k 0 σ)).mapEdgeSet.injective

theorem cor_move_donor_in_box {k σ : ℤ} (hk : |k| ≤ 1) (hσ : |σ| = 1)
    (d : (latticeGraph 1).Dart) (a b : Bool) {e' : Edge 1} (hab : b ≠ a)
    (he : corShiftDest k σ b e' = corShiftDest k σ a ⟨d.edge, d.edge_mem⟩) :
    e' ∈ corInternalEdges (corBox k d.fst 10) := by
  have hr := corRadius_eq_one_of_adj hk d.adj
  have hbox : d.snd ∈ corBox k d.fst 1 := by
    change corRadius k (d.snd - d.fst) ≤ 1
    rw [hr]
  have hnear (y : Vertex 1) (hy : y ∈ d.edge) :
      corColumn k d.fst - 1 ≤ corColumn k y ∧ corColumn k y ≤ corColumn k d.fst + 1 ∧
        d.fst.2 0 - 1 ≤ y.2 0 ∧ y.2 0 ≤ d.fst.2 0 + 1 := by
    rcases Sym2.mem_iff.mp hy with rfl | rfl
    · omega
    · simpa only [Nat.cast_one] using (mem_corBox_iff k d.fst d.snd 1).mp hbox
  intro x hx
  apply (mem_corBox_iff k d.fst x 10).mpr
  simp only [Nat.cast_ofNat]
  have hσ' := abs_le.mp hσ.le
  cases a <;> cases b
  · exact (hab rfl).elim
  · have he' : Sym2.map (· + corVtx k 0 σ) (e' : Sym2 (Vertex 1)) = d.edge :=
      congrArg Subtype.val he
    have hm : x + corVtx k 0 σ ∈ d.edge := he' ▸ Sym2.mem_map.mpr ⟨x, hx, rfl⟩
    have hn := hnear _ hm
    rw [cor_move_column_add_shift, cor_move_height_add_shift] at hn
    omega
  · have he' : (e' : Sym2 (Vertex 1)) = Sym2.map (· + corVtx k 0 σ) d.edge :=
      congrArg Subtype.val he
    rw [he', Sym2.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hn := hnear y hy
    rw [cor_move_column_add_shift, cor_move_height_add_shift]
    omega
  · exact (hab rfl).elim

end FPPLattice
