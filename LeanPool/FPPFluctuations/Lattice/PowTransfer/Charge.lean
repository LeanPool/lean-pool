/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
import LeanPool.FPPFluctuations.Lattice.Exploration.Balls
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationRestricted
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! The movement charge pays for a donor weight and a prescribed connection to
one of its endpoints (power.tex, lines 381–387). -/

public section

open scoped NNReal ENNReal
open Set SimpleGraph

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem powTransfer_mem_box_of_coords {x y : Vertex 1} {r : ℕ}
    (h₁ : |y.1 - x.1| ≤ r) (h₂ : |y.2 0 - x.2 0| ≤ r) : y ∈ stripCompareBox x r := by
  obtain ⟨hl, hu⟩ := abs_le.mp h₁
  obtain ⟨hl', hu'⟩ := abs_le.mp h₂
  apply Finset.mem_image.mpr
  refine ⟨(y.1, y.2 0), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
    ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
  exact Prod.ext rfl (funext fun j => congrArg y.2 (Subsingleton.elim 0 j))

private theorem powTransfer_charge_summable (n m : ℕ) (x : Vertex 1) (ω : Config 1) :
    open scoped Classical in
    Summable fun e : Edge 1 =>
      if e ∈ stripEdgeSet 0 n ∧
        ∃ u v : Vertex 1, |u.1 - x.1| ≤ 3 ∧ |u.2 0 - x.2 0| ≤ (m : ℤ) + 3 ∧
          e.val = Sym2.mk u v then (ω e : ℝ) else 0 := by
  classical
  let B : Set (Vertex 1) := ↑(stripCompareBox x (m + 3))
  let C := exploration_finite_incident_edges (V := B) (Finset.finite_toSet _)
  apply summable_of_ne_finset_zero (s := C.toFinset)
  intro e he
  apply ite_eq_right
  rintro ⟨_, u, v, hu, hv, hpair⟩
  apply he
  apply C.mem_toFinset.mpr
  refine ⟨u, powTransfer_mem_box_of_coords (h₁ := hu.trans ?_) ?_, ?_⟩
  · omega
  · simpa only [Nat.cast_add, Nat.cast_ofNat] using hv
  · rw [hpair]
    exact Sym2.mem_mk_left _ _

theorem powTransfer_ten_le_charge (n m : ℕ) (x : Vertex 1) (ω : Config 1) :
    10 ≤ powMoveCharge n m x ω := by
  classical
  exact le_add_of_nonneg_right (tsum_nonneg fun _ => ite_nonneg (NNReal.coe_nonneg _) le_rfl)

private theorem powTransfer_sum_weights_le_charge (n m : ℕ) (x : Vertex 1)
    (ω : Config 1) (E : Finset (Edge 1))
    (hE : ∀ e ∈ E, e ∈ stripEdgeSet 0 n ∧
      ∃ u v : Vertex 1, |u.1 - x.1| ≤ 3 ∧ |u.2 0 - x.2 0| ≤ (m : ℤ) + 3 ∧
        e.val = Sym2.mk u v) :
    ∑ e ∈ E, (ω e : ℝ) ≤ powMoveCharge n m x ω := by
  classical
  unfold powMoveCharge
  refine le_trans ?_ (le_add_of_nonneg_left (by norm_num))
  refine le_trans ?_ ((powTransfer_charge_summable n m x ω).sum_le_tsum E
    (fun e _ => ite_nonneg (NNReal.coe_nonneg (ω e)) le_rfl))
  exact Finset.sum_le_sum fun e he => (ite_eq_left (hE e he)).ge

theorem powTransfer_weight_le_charge {n m : ℕ} {x u v : Vertex 1} (ω : Config 1)
    {e : Edge 1} (he : e ∈ stripEdgeSet 0 n) (hp : e.val = Sym2.mk u v)
    (h₁ : |u.1 - x.1| ≤ 3) (h₂ : |u.2 0 - x.2 0| ≤ (m : ℤ) + 3) :
    (ω e : ℝ) ≤ powMoveCharge n m x ω := by
  simpa only [Finset.sum_singleton] using powTransfer_sum_weights_le_charge n m x ω {e}
    (fun d hd => (Finset.mem_singleton.mp hd).symm ▸ ⟨he, u, v, h₁, h₂, hp⟩)

theorem powTransfer_stripTime_le_charge {n m : ℕ} (hn : 2 ≤ n) (ω : Config 1)
    {x z : Vertex 1} (hx : InStrip 0 n x) (hz : InStrip 0 n z)
    (h₁ : |z.1 - x.1| ≤ 1) (h₂ : |z.2 0 - x.2 0| ≤ (m : ℤ) + 1) :
    stripTime 0 n ω x z ≤ ENNReal.ofReal (powMoveCharge n m x ω) := by
  classical
  let a := max 0 (x.1 - 2)
  let b := min (n : ℤ) (x.1 + 2)
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain ⟨hz₁, hz₂⟩ := hz
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp h₁
  have ha : 0 ≤ a := le_max_left _ _
  have hb : b ≤ n := min_le_left _ _
  have hab : a + 2 ≤ b := by dsimp [a, b]; omega
  have hxa : InStrip a b x := ⟨max_le hx₁ (by omega), le_min hx₂ (by omega)⟩
  have hza : InStrip a b z := ⟨max_le hz₁ (by omega), le_min hz₂ (by omega)⟩
  obtain ⟨p, hp, hpath, hlen⟩ := exists_isStripWalk_isPath_length_le hab hxa hza
  have hp' : IsStripWalk 0 n p := fun d hd => stripEdgeSet_mono ha hb (hp d hd)
  have hl : (p.length : ℤ) ≤ (m : ℤ) + 4 := by
    have hh := Int.ofNat_le.mpr hlen
    rw [Nat.cast_add] at hh
    simp only [l1Norm, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Nat.cast_add,
      Int.natCast_natAbs, Fin.sum_univ_one, Nat.cast_ofNat] at hh
    omega
  have hcost : (walkCost ω p : ℝ) ≤ powMoveCharge n m x ω := by
    rw [walkCost_eq_sum_walkEdgeFinset ω p hpath]
    refine powTransfer_sum_weights_le_charge n m x ω _ ?_
    intro e he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    obtain ⟨j, hj, hjd⟩ := List.mem_iff_getElem.mp hd
    have hjlen : j < p.length := by simpa only [Walk.length_darts] using hj
    have hdstrip : InStrip a b d.fst := (hp d hd).1 d.fst (Sym2.mem_mk_left _ _)
    have hdx : |d.fst.1 - x.1| ≤ 3 := by
      obtain ⟨hda, hdb⟩ := hdstrip
      change a ≤ d.fst.1 at hda
      change d.fst.1 ≤ b at hdb
      have hlo : x.1 - 2 ≤ d.fst.1 := (le_max_right _ _).trans hda
      have hhi : d.fst.1 ≤ x.1 + 2 := hdb.trans (min_le_right _ _)
      exact abs_le.mpr ⟨by omega, by omega⟩
    have hdj : d.fst = p.getVert j := by
      rw [← hjd, Walk.darts_getElem_eq_getVert]
    have hnrm := norm_point_sub_le_length (p.take j)
    have hdy := (stripCompare_abs_snd_le_norm (point x - point (p.getVert j))).trans hnrm
    change |(x.2 0 : ℝ) - ((p.getVert j).2 0 : ℝ)| ≤ ((p.take j).length : ℝ) at hdy
    rw [Walk.take_length] at hdy
    have hv : |d.fst.2 0 - x.2 0| ≤ (m : ℤ) + 3 := by
      rw [hdj, abs_sub_comm]
      have hcast : |x.2 0 - (p.getVert j).2 0| ≤ ((min j p.length : ℕ) : ℤ) := by
        exact_mod_cast hdy
      omega
    exact ⟨hp' d hd, d.fst, d.snd, hdx, hv, rfl⟩
  refine (stripTime_le_walkCost 0 n ω p hp').trans ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hcost

end FPPLattice
