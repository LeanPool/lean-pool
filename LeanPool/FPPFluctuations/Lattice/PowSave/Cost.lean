/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Copy
import LeanPool.FPPFluctuations.Lattice.PowPatch.Arrival
import LeanPool.FPPFluctuations.Lattice.Contact.Bounds
import LeanPool.FPPFluctuations.Lattice.Contact.Prefixes
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! Passage-cost comparisons for a walk and its translate, including budgets
that may take the value infinity. -/

public section

open MeasureTheory SimpleGraph Set
open scoped NNReal ENNReal BigOperators

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.Percolation (latticeShift)

/-- A vertical translation preserves membership of a walk in the strip. -/
theorem powSave_strip_shift (b : ℤ) {a c : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsStripWalk a c p) :
    IsStripWalk a c (p.map (latticeShift (vtx 0 b)).toHom) := by
  intro d hd
  rw [Walk.darts_map, List.mem_map] at hd
  obtain ⟨d', hd', rfl⟩ := hd
  have hh := hp d' hd'
  have he (v : Vertex 1) : (latticeShift (vtx 0 b) v).1 = v.1 := by
    change v.1 + 0 = v.1
    exact add_zero _
  have hl : (((latticeShift (vtx 0 b)).toHom.mapDart d').fst).1 = d'.fst.1 := he d'.fst
  have hr : (((latticeShift (vtx 0 b)).toHom.mapDart d').snd).1 = d'.snd.1 := he d'.snd
  refine ⟨?_, ?_⟩
  · intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · simpa only [hl, hr] using hh.1 d'.fst (Sym2.mem_mk_left _ _)
    · simpa only [hl, hr] using hh.1 d'.snd (Sym2.mem_mk_right _ _)
  · rintro ⟨k, hk, h⟩
    apply hh.2
    refine ⟨k, hk, fun z hz => ?_⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · simpa only [hl, hr] using h _ (Sym2.mem_mk_left _ _)
    · simpa only [hl, hr] using h _ (Sym2.mem_mk_right _ _)

/-- A candidate route bounds the moved family minimum with the same original offer and
terminal cost, using the pullback of the new weights. -/
theorem powSave_shifted_min_le_route {n m : ℕ} (ω : Config 1)
    {I J : Finset ℤ} {g₁ g₂ f : ℤ → ℝ} (lag : ℝ) (move : Bool)
    {i y : ℤ} (p : (latticeGraph 1).Walk (vtx 0 i) (vtx n y))
    (hi : i ∈ (if move then I else J)) (hp : IsStripWalk 0 n p) :
    let ρ := if move then translate (vtx 0 (-(m : ℤ))) ω else ω
    powShiftedTwoMin n m ω I J g₁ g₂ f lag ≤
      (((if move then g₁ i else g₂ i + lag) + (walkCost ρ p : ℝ) + f y : ℝ) : EReal) := by
  have test (D : Finset ℤ) (g f : ℤ → ℝ) {k l : ℤ} (hk : k ∈ D)
      (q : (latticeGraph 1).Walk (vtx 0 k) (vtx n l)) (hq : IsStripWalk 0 n q) :
      famMin n ω D g f ≤ ((g k + (walkCost ω q : ℝ) + f l : ℝ) : EReal) := by
    refine (iInf₂_le k hk : famMin n ω D g f ≤ _).trans ((iInf_le _ l).trans ?_)
    rw [EReal.coe_add, EReal.coe_add, ← EReal.coe_nnreal_eq_coe_real]
    exact add_le_add_left (add_le_add_right
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (stripTime_le_walkCost 0 n ω q hq)) _) _
  cases move
  · dsimp only [Bool.false_eq_true, ite_false] at hi ⊢
    refine (min_le_right _ _).trans ?_
    rw [← famMin_add_lag]
    exact test J (fun j => g₂ j + lag) f hi p hp
  · dsimp only [ite_true] at hi ⊢
    refine (min_le_left _ _).trans ?_
    let a := vtx 0 (-(m : ℤ))
    let q := p.map (latticeShift a).toHom
    have hs (b j : ℤ) : latticeShift a (vtx b j) = vtx b (j - (m : ℤ)) := by
      change vtx b j + vtx 0 (-(m : ℤ)) = _
      change vtx (b + 0) (j + -(m : ℤ)) = _
      rw [add_zero, ← sub_eq_add_neg]
    let q' := q.copy (hs 0 i) (hs n y)
    have hq' : IsStripWalk 0 n q' := by
      intro d hd
      rw [Walk.darts_copy] at hd
      exact powSave_strip_shift (-(m : ℤ)) hp d hd
    have hi' := Finset.mem_image_of_mem (fun j : ℤ => j - (m : ℤ)) hi
    have h := test _ (fun j => g₁ (j + m)) (fun k => f (k + m)) hi' q' hq'
    rw [sub_add_cancel, sub_add_cancel, CurvatureVariance.Infra.Geodesics.walkCost_copy,
      walkCost_map_latticeShift] at h
    exact h

/-- A real route-cost increase is bounded by the sum of its positive edge increases. -/
theorem powSave_cost_le_edgeExcess {m : ℕ} {u v : Vertex 1}
    (move : Bool) (ω ρ : Config 1) (p : (latticeGraph 1).Walk u v)
    {L : ℝ≥0∞}
    (hL : (∑ j ∈ Finset.range p.length, powEdgeExcess move m ω ρ
      (p.getVert j) (p.getVert (j + 1))) ≤ L) :
    let ρ' := if move then translate (vtx 0 (-(m : ℤ))) ρ else ρ
    ((walkCost ρ' p : ℝ) : EReal) ≤ ((walkCost ω p : ℝ) : EReal) + (L : EReal) := by
  classical
  dsimp only
  let ρ' := if move then translate (vtx 0 (-(m : ℤ))) ρ else ρ
  let w (j : ℕ) := powEdgeExcess move m ω ρ (p.getVert j) (p.getVert (j + 1))
  have hEdge (i : Fin p.darts.length) :
      w i = ENNReal.ofReal ((ρ' (dartEdge p i) : ℝ) - ω (dartEdge p i)) := by
    have he : (dartEdge p i).val = Sym2.mk (p.getVert i) (p.getVert (i + 1)) := by
      change p.darts[i.val].edge = _
      rw [Walk.darts_getElem_eq_getVert]
      rfl
    dsimp only [w]
    rw [powTransfer_edgeExcess_eq move m ω ρ he]
    cases move <;> rfl
  have hsum : (∑ i : Fin p.darts.length, w i) ≤ L := by
    rw [Finset.sum_fin_eq_sum_range, Walk.length_darts]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) hL
    rw [dite_eq_left (Finset.mem_range.mp hi)]
  by_cases htop : L = ⊤
  · rw [htop, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  · have hsne : (∑ i : Fin p.darts.length, w i) ≠ ⊤ := ne_top_of_le_ne_top htop hsum
    have hsum' := ENNReal.toReal_mono htop hsum
    rw [ENNReal.toReal_sum (fun i _ => by rw [hEdge]; exact ENNReal.ofReal_ne_top)] at hsum'
    rw [← EReal.coe_ennreal_toReal htop, ← EReal.coe_add]
    apply EReal.coe_le_coe_iff.mpr
    change (walkCost ρ' p : ℝ) ≤ (walkCost ω p : ℝ) + L.toReal
    rw [coe_walkCost_eq_sum, coe_walkCost_eq_sum, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun i _ => ?_).trans hsum'
    rw [hEdge, ENNReal.toReal_ofReal']
    exact le_max_left _ _

end FPPLattice
