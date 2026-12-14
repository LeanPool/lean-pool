/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Fields
import LeanPool.FPPFluctuations.Curvature.Exchange.Outside.Field
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! The completed option's costs on the portions that avoid the four row boxes. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

/-- A visit must occur in a layer containing one of the box's changeable edges. -/
theorem restore_noVisitsBox_of_layer_disjoint {L : ℕ} {a b c d : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L a b p) (box : Set (Vertex 1))
    (hbox : edgesWithin L box ⊆ layerBand L c d) (hsep : b ≤ c ∨ d ≤ a) :
    ¬ VisitsBox L box p := by
  rintro ⟨x, hx, e, he, _, hl, _⟩
  have hp := (hp.1 x hx).2
  have he := (hbox he).2
  omega

/-- Absence of visits descends to a segment with darts contained in the larger walk. -/
theorem restore_noVisitsBox_of_dart_subset {L : ℕ} {box : Set (Vertex 1)} {u v x y : Vertex 1}
    {p : (latticeGraph 1).Walk u v} {q : (latticeGraph 1).Walk x y}
    (hsub : q.darts ⊆ p.darts) (hp : ¬ VisitsBox L box p) : ¬ VisitsBox L box q := by
  rintro ⟨d, hd, he⟩
  exact hp ⟨d, hsub hd, he⟩

/-- Layers in the prefix before a nonempty row segment cannot come after that segment. -/
theorem restore_before_row_layered {L : ℕ} {a b c d : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L a b p)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length)
    (hseg : IsLayeredWalk L c d ((p.drop i).take (j - i))) :
    IsLayeredWalk L a d (p.take i) := by
  have hi : i < p.darts.length := by rw [Walk.length_darts]; omega
  let e := getElem p.darts i hi
  have he : e ∈ (p.drop i).darts := by
    rw [Walk.darts_drop]
    have hn : 0 < (p.darts.drop i).length := by simp only [List.length_drop]; omega
    simpa only [e, List.getElem_drop, Nat.add_zero] using
      List.getElem_mem (l := p.darts.drop i) hn
  have hes : e ∈ ((p.drop i).take (j - i)).darts := by
    rw [Walk.darts_take, Walk.darts_drop]
    have hn : 0 < ((p.darts.drop i).take (j - i)).length := by
      simp only [List.length_take, List.length_drop]
      omega
    simpa only [e, List.getElem_take, List.getElem_drop, Nat.add_zero] using
      List.getElem_mem (l := (p.darts.drop i).take (j - i)) hn
  refine ⟨?_, ?_⟩
  · intro x hx
    have hh := outside_take_layer_le hp he hx
    have hx' : x ∈ p.darts := by
      rw [Walk.darts_take] at hx
      exact List.mem_of_mem_take hx
    exact ⟨(hp.1 x hx').1, (hp.1 x hx').2.1, hh.trans_lt (hseg.1 e hes).2.2⟩
  · rw [Walk.darts_take]
    exact hp.2.sublist ((List.take_sublist i p.darts).map _)

/-- Layers in the suffix after a nonempty row segment cannot come before that segment. -/
theorem restore_after_row_layered {L : ℕ} {a b c d : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L a b p)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length)
    (hseg : IsLayeredWalk L c d ((p.drop i).take (j - i))) :
    IsLayeredWalk L c b (p.drop j) := by
  have hj' : j - 1 < p.darts.length := by rw [Walk.length_darts]; omega
  let e := getElem p.darts (j - 1) hj'
  have he : e ∈ (p.take j).darts := by
    rw [Walk.darts_take]
    have hn : j - 1 < (p.darts.take j).length := by simp only [List.length_take]; omega
    simpa only [e, List.getElem_take] using List.getElem_mem (l := p.darts.take j) hn
  have hes : e ∈ ((p.drop i).take (j - i)).darts := by
    rw [Walk.darts_take, Walk.darts_drop]
    have hn : j - 1 - i < ((p.darts.drop i).take (j - i)).length := by
      simp only [List.length_take, List.length_drop]
      omega
    have hi : i ≤ j - 1 := by omega
    simpa only [e, List.getElem_take, List.getElem_drop, Nat.add_sub_of_le hi] using
      List.getElem_mem (l := (p.darts.drop i).take (j - i)) hn
  refine ⟨?_, ?_⟩
  · intro x hx
    have hh := outside_le_layer_drop hp he hx
    have hx' : x ∈ p.darts := by
      rw [Walk.darts_drop] at hx
      exact List.mem_of_mem_drop hx
    exact ⟨(hp.1 x hx').1, (hseg.1 e hes).2.1.trans hh, (hp.1 x hx').2.2⟩
  · rw [Walk.darts_drop]
    exact hp.2.sublist ((List.drop_sublist j p.darts).map _)

private theorem restore_kernelCost_eq_of_darts {μ : PtNorm 1} {t : ℝ} {ω τ : Config 1}
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (h : ∀ x ∈ p.darts, ω ⟨x.edge, x.edge_mem⟩ = τ ⟨x.edge, x.edge_mem⟩) :
    kernelCost μ t ω p = kernelCost μ t τ p := by
  unfold kernelCost walkCost
  congr 2
  exact congrArg List.sum (List.map_congr_left h)

/-- Away from the central option layer, the pasted field for the joined shell tests gives the
same cost as the assignment on a piece that avoids the changed boxes. -/
theorem restore_ordinary_cost_eq_paste
    {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ} {pr : LayerProblem}
    {c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ}
    {S : Fin 4 → ℝ} {Hs εv : ℝ} {box : Fin 4 → Set (Vertex 1)} {r : ℕ} {o ō : Site}
    {πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m}
    {z z' ζ : PairSample} {e f : Bool}
    (hF : MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv
      box r o ō πw z z' ζ e f) (hL : 1 ≤ k ^ 19) (hh : h ≤ 1) {s : ℤ}
    (hs : h * r = (s : ℝ) * (k ^ 19 : ℕ)) (κ : OptionKind) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v)
    (hno : ∀ i, ¬ VisitsBox (k ^ 19) (box i) p)
    (haway : ∀ x ∈ p.darts, ¬ IsJoiningVertical (k ^ 19) ⟨x.edge, x.edge_mem⟩ ∧
      layerOf (k ^ 19) ⟨x.edge, x.edge_mem⟩ ≠ (pairSite o ō e).1) :
    let L := k ^ 19
    let d := respShift μ k t
    let oe := pairSite o ō e
    let shift := siteShift L d o ō
    let loc := siteVertex L d o
    let C := scaledBox t r (scaleW μ r t) 1 D loc
    let H := scaledBox t r (scaleW μ r t) h D loc
    let changed := assignment C shift e f (completion H shift z' ζ)
    let old := assignment C shift e f z
    let field : Config 1 := fun x => if layerOf L x = oe.1
      then κ.field L t d oe.1 (primaryField changed) (auxField changed) x
      else if (oe.1 : ℤ) - s ≤ layerOf L x ∧ layerOf L x < oe.1 + s
        then primaryField changed x else primaryField old x
    kernelCost μ t (primaryField changed) p = kernelCost μ t field p := by
  dsimp only
  apply restore_kernelCost_eq_of_darts
  intro x hx
  obtain ⟨hn, hc⟩ := haway x hx
  simp only [hc, ite_false]
  split
  · rfl
  · rename_i hband
    refine (restore_primary_eq_of_no_box hF p hno x hx).trans ?_
    exact restore_assignment_eq_off_hole_layers t r (scaleW μ r t) h D _ _ o ō e f z ζ hL
      (by positivity) hh hs (WeightKind.primary, ⟨x.edge, x.edge_mem⟩) hn hband

end FPPCurvature
