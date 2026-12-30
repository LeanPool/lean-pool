/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.PowSave.Cost
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Copy
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic

/-! The finite box length bound and strip-cost replacement estimate at a switch
(pl:1527–1529). The transfer-cost calculation adapts `Lattice/PowSave/Detour.lean`. -/

public section

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped NNReal ENNReal BigOperators

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice

/-- The extra cost of a walk is bounded by the cost in the nonnegative difference field. -/
private theorem planarSave_walk_diff_le {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (ω ρ : Config 1) :
    walkCost ρ p ≤ walkCost ω p + walkCost (fun e => ρ e - ω e) p := by
  induction p with
  | nil => change (0 : ℝ≥0) ≤ 0 + 0; simp only [add_zero, le_rfl]
  | cons h p ih =>
    simp only [walkCost_cons]
    rw [add_add_add_comm]
    exact add_le_add (le_add_tsub) ih

private theorem planarSave_diff_le_expense {m : ℕ} {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (ω ρ : Config 1) :
    (walkCost (fun e => translate (vtx 0 (-(m : ℤ))) ρ e - ω e) p : ℝ≥0∞) =
      ∑ j ∈ Finset.range p.length, powEdgeExcess true m ω ρ (p.getVert j) (p.getVert (j + 1)) := by
  let ρ' := translate (vtx 0 (-(m : ℤ))) ρ
  apply ENNReal.toReal_eq_toReal_iff' ENNReal.coe_ne_top ?_ |>.mp
  · rw [ENNReal.coe_toReal, coe_walkCost_eq_sum]
    have hterm (i : Fin p.darts.length) :
        powEdgeExcess true m ω ρ (p.getVert i) (p.getVert (i + 1)) =
          (((ρ' (dartEdge p i) - ω (dartEdge p i)) : ℝ≥0) : ℝ≥0∞) := by
      have he : (dartEdge p i).val = Sym2.mk (p.getVert i) (p.getVert (i + 1)) := by
        change p.darts[i.val].edge = _
        rw [Walk.darts_getElem_eq_getVert]
        rfl
      rw [powTransfer_edgeExcess_eq true m ω ρ he]
      change ENNReal.ofReal ((ρ' (dartEdge p i) : ℝ) - ω (dartEdge p i)) = _
      rcases le_total (ω (dartEdge p i)) (ρ' (dartEdge p i)) with h | h
      · rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub h]
      · rw [tsub_eq_zero_of_le h, ENNReal.coe_zero, ENNReal.ofReal_eq_zero.mpr
          (sub_nonpos.mpr (NNReal.coe_le_coe.mpr h))]
    have hsum : (∑ j ∈ Finset.range p.length, powEdgeExcess true m ω ρ (p.getVert j) (p.getVert (j
      + 1))) =
        ∑ i : Fin p.darts.length, powEdgeExcess true m ω ρ (p.getVert i) (p.getVert (i + 1)) := by
      rw [Finset.sum_fin_eq_sum_range, Walk.length_darts]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [dite_eq_left (Finset.mem_range.mp hj)]
    rw [hsum]
    simp_rw [hterm, ← ENNReal.ofNNReal_finsetSum, ENNReal.coe_toReal, NNReal.coe_sum]
    rfl
  · apply ENNReal.sum_ne_top.mpr
    intro j hj
    have hj' := Finset.mem_range.mp hj
    let e : Edge 1 := ⟨Sym2.mk (p.getVert j) (p.getVert (j + 1)), p.adj_getVert_succ hj'⟩
    rw [powTransfer_edgeExcess_eq true m ω ρ (e := e) rfl]
    exact ENNReal.ofReal_ne_top

/-- The saving from replacing a segment is added to the transfer charge of the original walk. -/
theorem planarSave_replacement_le {n m k l : ℕ} {i y : ℤ}
    {I J : Finset ℤ} {g₁ g₂ f : ℤ → ℝ} (lag : ℝ) (ω ρ : Config 1)
    (p : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)) (hp : IsStripWalk 0 n p)
    (hi : i ∈ I) (hkl : k ≤ l) (r : (latticeGraph 1).Walk (p.getVert k) (p.getVert l))
    (hr : IsStripWalk 0 n r)
    (hs : (walkCost (translate (vtx 0 (-(m : ℤ))) ρ) r : ℝ) + 5 ≤
      (stripTime 0 n ω (p.getVert k) (p.getVert l)).toReal)
    (hnear : ((g₁ i + (walkCost ω p : ℝ) + f y : ℝ) : EReal) ≤
      (powCompetition n I J g₁ g₂ f).U ω lag + 3)
    {L : ℝ≥0∞} (hL : (∑ j ∈ Finset.range p.length, powEdgeExcess true m ω ρ
      (p.getVert j) (p.getVert (j + 1))) ≤ L) :
    powShiftedTwoMin n m ρ I J g₁ g₂ f lag + 2 ≤
      (powCompetition n I J g₁ g₂ f).U ω lag + (L : EReal) := by
  classical
  let U := (powCompetition n I J g₁ g₂ f).U ω lag
  let a := vtx 0 (-(m : ℤ))
  let ρ' := translate a ρ
  let δ : Config 1 := fun e => ρ' e - ω e
  let pre := p.take k
  let tail := p.drop k
  let mid := tail.take (l - k)
  let post := tail.drop (l - k)
  have he : tail.getVert (l - k) = p.getVert l := by rw [Walk.drop_getVert, Nat.add_sub_of_le hkl]
  let r' := r.copy rfl he.symm
  let q := pre.append (r'.append post)
  have hpre : IsStripWalk 0 n pre := by
    intro d hd
    apply hp d
    rw [← p.append_take_drop_eq k, Walk.darts_append]
    exact List.mem_append_left _ hd
  have htail : IsStripWalk 0 n tail := by
    intro d hd
    apply hp d
    rw [← p.append_take_drop_eq k, Walk.darts_append]
    exact List.mem_append_right _ hd
  have hpost : IsStripWalk 0 n post := by
    intro d hd
    exact htail d (by rw [← tail.append_take_drop_eq (l - k), Walk.darts_append]; exact
      List.mem_append_right _ hd)
  have hr' : IsStripWalk 0 n r' := fun d hd => hr d (by simpa only [r', Walk.darts_copy] using hd)
  have hq : IsStripWalk 0 n q := hpre.append (hr'.append hpost)
  have hmid : (stripTime 0 n ω (p.getVert k) (p.getVert l)).toReal ≤ (walkCost ω mid : ℝ) := by
    rw [← he]
    have hm : IsStripWalk 0 n mid := by
      intro d hd
      exact htail d (by
        rw [← tail.append_take_drop_eq (l - k), Walk.darts_append]
        exact List.mem_append_left _ hd)
    exact ENNReal.toReal_mono ENNReal.coe_ne_top (stripTime_le_walkCost 0 n ω mid hm)
  have hpc (π : Config 1) : (walkCost π p : ℝ) =
      (walkCost π pre : ℝ) + ((walkCost π mid : ℝ) + (walkCost π post : ℝ)) := by
    rw [← NNReal.coe_add, ← NNReal.coe_add, ← walkCost_append, tail.append_take_drop_eq,
      ← walkCost_append, p.append_take_drop_eq]
  have hr'cost : walkCost ρ' r' = walkCost ρ' r := CurvatureVariance.Infra.Geodesics.walkCost_copy
    _ _ _ _
  have hcomp : (walkCost ρ' q : ℝ) + 5 ≤ (walkCost ω p : ℝ) + (walkCost δ p : ℝ) := by
    dsimp only [q]
    rw [walkCost_append, walkCost_append, NNReal.coe_add, NNReal.coe_add, hr'cost, hpc ω, hpc δ]
    have h₁ := NNReal.coe_le_coe.mpr (planarSave_walk_diff_le pre ω ρ')
    have h₂ := NNReal.coe_le_coe.mpr (planarSave_walk_diff_le post ω ρ')
    rw [NNReal.coe_add] at h₁ h₂
    change _ ≤ (walkCost ω pre : ℝ) + walkCost δ pre at h₁
    change _ ≤ (walkCost ω post : ℝ) + walkCost δ post at h₂
    linarith only [h₁, h₂, hs, hmid, NNReal.coe_nonneg (walkCost δ mid)]
  have hV := powSave_shifted_min_le_route (m := m) (J := J) (g₁ := g₁) (g₂ := g₂) (f := f)
    ρ lag true q hi hq
  have hD : ((walkCost δ p : ℝ≥0∞) : EReal) ≤ (L : EReal) := by
    apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    rwa [planarSave_diff_le_expense (m := m) p ω ρ]
  calc
    _ ≤ ((g₁ i + (walkCost ρ' q : ℝ) + f y : ℝ) : EReal) + 2 := add_le_add_left hV _
    _ ≤ ((g₁ i + (walkCost ω p : ℝ) + f y : ℝ) : EReal) + ((walkCost δ p : ℝ) : EReal) + ((-3 : ℝ)
      : EReal) := by
      rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_add, ← EReal.coe_add,
        ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (by linarith only [hcomp])
    _ ≤ (U + 3) + ((walkCost δ p : ℝ) : EReal) + ((-3 : ℝ) : EReal) :=
      add_le_add_left (add_le_add_left hnear _) _
    _ = U + ((walkCost δ p : ℝ≥0∞) : EReal) := by
      rw [← EReal.coe_nnreal_eq_coe_real]
      have hsum : ((-3 : ℝ) : EReal) + (3 : EReal) = 0 := by
        rw [show (3 : EReal) = ((3 : ℝ) : EReal) from rfl, ← EReal.coe_add]
        norm_num
      ac_nf
      rw [hsum, add_zero]
    _ ≤ _ := add_le_add_right hD _

/-- An injective walk inside a planar box has length at most the box cardinality. -/
theorem planarSave_length_le_box {u v z : Vertex 1} {R : ℕ}
    (p : (latticeGraph 1).Walk u v) (hp : p.IsPath)
    (hbox : ∀ x ∈ p.support, ‖point x - point z‖ ≤ (R : ℝ)) :
    p.length ≤ (2 * R + 1) ^ 2 := by
  classical
  have hcard : p.support.toFinset.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
  have hsub : p.support.toFinset ⊆ stripCompareBox z R := fun x hx =>
    stripCompare_mem_box (hbox x (List.mem_toFinset.mp hx))
  have h := (Finset.card_le_card hsub).trans (stripCompare_card_box_le z R)
  omega

end FPPCurvature
