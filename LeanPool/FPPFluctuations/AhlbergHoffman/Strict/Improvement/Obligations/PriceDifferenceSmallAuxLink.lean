/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PriceDifferenceSmallAuxRoads
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostLocalAux

/-!
# Helpers for `priceDifference_small`: the link and the row price as functions of a set of weights

Let `E` be a set of edges that misses the strips of `G` and of the walls `W_j, W_{j+1}`, and let
`w'` agree with `w` off
the weights of `E`. The costs of an admissible crossing in `w'` and `w` differ by the difference of
the walk costs
(`linkCost_agree`). So the link is monotone in the weights of `E` (`link_le_of_walkCost_le`), a
decrease of the weight of
an edge of an admissible crossing lowers its cost (`link_saving`), and the link does not change if
no admissible
crossing uses an edge of `E` (`link_eq_of_disjoint`). The row prices `gRow` are the link plus a
constant not depending on
the weights of `E` (`gRow_decomp`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.PriceDifferenceSmallAux

open CrossingCostLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

theorem walkExcess_copy (ω : Config) {x y x' y' : ℤ × ℤ} (γ : grid.Walk x y) (hx : x =
  x') (hy : y = y') :
    walkExcess f.h n ω (γ.copy hx hy) = walkExcess f.h n ω γ := by
  subst hx; subst hy; rfl

theorem walkCost_copy (ω : Config) {x y x' y' : ℤ × ℤ} (γ : grid.Walk x y) (hx : x = x') (hy : y =
  y') :
    walkCost ω (γ.copy hx hy) = walkCost ω γ := by
  subst hx; subst hy; rfl

theorem isAdmissible_copy {φ : ℝ} {j k : ℤ} {x y x' y' : ℤ × ℤ} (γ : grid.Walk x y) (hx : x =
  x') (hy : y = y') :
    IsAdmissibleCrossing g n φ j k (γ.copy hx hy) ↔ IsAdmissibleCrossing g n φ j k γ := by
  subst hx; subst hy; exact Iff.rfl

theorem vertex_eq (π : RoadPair P g n) {Λ : Type} (c : RoadCopy Λ) {E : Set Edge} (hc : StripDisj g
  n E c)
    {w' w : World π.U Λ} (h : AgreeOff E w' w) (a : ℤ) :
    (copyWalk π c w).val.1 a = (copyWalk π c w').val.1 a := by
  rw [copyWalk_agree π c hc h]

section Link

variable (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) {E : Set Edge} {w' w : World π.U (Bool × ℤ)}
  (hA : RoadOK π E (gridRoad g n φ (true, j)) w) (hB : RoadOK π E (gridRoad g n φ (true, j + 1)) w)
  (h : AgreeOff E w' w)
include hA hB h

theorem linkCost_agree (a a' : ℤ)
    (γ : grid.Walk ((copyWalk π (gridRoad g n φ (true, j)) w).val.1 a)
      ((copyWalk π (gridRoad g n φ (true, j + 1)) w).val.1 a')) :
    linkCost π φ j k w' a a'
        (γ.copy (vertex_eq π _ hA.disj h a) (vertex_eq π _ hB.disj h a')) =
      linkCost π φ j k w a a' γ + ((walkCost w'.1 γ : ℝ) - (walkCost w.1 γ : ℝ)) := by
  unfold linkCost
  rw [walkExcess_copy, correctedCost_agree π _ hA h, correctedCost_agree π _ hB h,
    gaugeAt_agree π _ hA h, gaugeAt_agree π _ hB h, wallCenter_agree π φ j k hA.disj h,
    wallCenter_agree π φ (j + 1) k hB.disj h]
  unfold walkExcess
  ring

/-- If every admissible crossing is no more expensive in `w'` than in `w`, then the link of `w'` is
at most that of
`w`. -/
theorem link_le_of_walkCost_le
    (hcost : ∀ (a a' : ℤ)
      (γ : grid.Walk ((copyWalk π (gridRoad g n φ (true, j)) w).val.1 a)
        ((copyWalk π (gridRoad g n φ (true, j + 1)) w).val.1 a')),
      IsAdmissibleCrossing g n φ j k γ → walkCost w'.1 γ ≤ walkCost w.1 γ) :
    link π φ j k w' ≤ link π φ j k w := by
  refine le_iInf fun a => le_iInf fun a' => le_iInf fun γ => le_iInf fun hγ => ?_
  have hadm := (isAdmissible_copy (g := g) (n := n) (φ := φ) (j := j) (k := k) γ
    (vertex_eq π _ hA.disj h a) (vertex_eq π _ hB.disj h a')).mpr hγ
  refine (link_le_linkCost π φ j k w' a a' _ hadm).trans ?_
  rw [linkCost_agree π φ j k hA hB h]
  refine EReal.coe_le_coe_iff.mpr ?_
  have := hcost a a' γ hγ
  have h2 : (walkCost w'.1 γ : ℝ) ≤ (walkCost w.1 γ : ℝ) := by exact_mod_cast this
  linarith

/-- Lowering the weight of an edge of an admissible crossing lowers its cost, and so the link. -/
theorem link_saving (hle : ∀ e, w'.1 e ≤ w.1 e) (e₀ : Edge) (δ : ℝ≥0) (hδ : w'.1 e₀ + δ ≤ w.1 e₀)
    (a a' : ℤ)
    (γ : grid.Walk ((copyWalk π (gridRoad g n φ (true, j)) w).val.1 a)
      ((copyWalk π (gridRoad g n φ (true, j + 1)) w).val.1 a'))
    (hγ : IsAdmissibleCrossing g n φ j k γ) (he : e₀.val ∈ γ.edges) :
    link π φ j k w' ≤ ((linkCost π φ j k w a a' γ - (δ : ℝ) : ℝ) : EReal) := by
  have hadm := (isAdmissible_copy (g := g) (n := n) (φ := φ) (j := j) (k := k) γ
    (vertex_eq π _ hA.disj h a) (vertex_eq π _ hB.disj h a')).mpr hγ
  refine (link_le_linkCost π φ j k w' a a' _ hadm).trans ?_
  rw [linkCost_agree π φ j k hA hB h]
  refine EReal.coe_le_coe_iff.mpr ?_
  have := walkCost_saving hle γ he δ hδ
  have h2 : (walkCost w'.1 γ : ℝ) + (δ : ℝ) ≤ (walkCost w.1 γ : ℝ) := by exact_mod_cast this
  linarith

/-- If no admissible crossing uses an edge of `E`, the link does not depend on the weights of `E`.
-/
theorem link_eq_of_disjoint
    (hup : ∀ {u v : ℤ × ℤ} (γ : grid.Walk u v), IsAdmissibleCrossing g n φ j k γ →
      ∀ e ∈ E, e.val ∉ γ.edges) :
    link π φ j k w' = link π φ j k w := by
  have hcost : ∀ {u v : ℤ × ℤ} (γ : grid.Walk u v), IsAdmissibleCrossing g n φ j k γ →
      walkCost w'.1 γ = walkCost w.1 γ := by
    intro u v γ hγ
    unfold walkCost
    congr 1
    refine List.map_congr_left fun d hd => ?_
    refine h.2 _ fun hE => hup γ hγ _ hE ?_
    exact SimpleGraph.Walk.edges_eq_map_darts γ ▸ List.mem_map.mpr ⟨d, hd, rfl⟩
  refine le_antisymm ?_ ?_
  · exact link_le_of_walkCost_le π φ j k hA hB h fun a a' γ hγ => (hcost γ hγ).le
  · exact link_le_of_walkCost_le π φ j k (hA.agree h) (hB.agree h) h.symm fun a a' γ hγ =>
      (hcost γ hγ).ge

end Link

/-! ### The row prices -/

section Row

variable (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (upper : Bool) {E : Set Edge}

theorem gNode_agree {w' w : World π.U (Bool × ℤ)} (hG : StripDisj g n E (longRoad g n))
    (hA : StripDisj g n E (gridRoad g n φ (true, j))) (h : AgreeOff E w' w) (j' : ℤ)
    (hj : j' = j ∨ j' = j + 1)
    (hB : StripDisj g n E (gridRoad g n φ (true, j + 1))) :
    gNode π φ j' w' = gNode π φ j' w := by
  rcases hj with rfl | rfl
  · exact crossingVertex_agree π _ _ _ hG hA h
  · exact crossingVertex_agree π _ _ _ hG hB h

/-- With both nodes present, the row price is a constant plus the link, for every world agreeing off
`E`.
-/
theorem gRow_decomp {w : World π.U (Bool × ℤ)} (hG : StripDisj g n E (longRoad g n))
    (hA : RoadOK π E (gridRoad g n φ (true, j)) w) (hB : RoadOK π E (gridRoad g n φ (true, j + 1))
    w)
    {g1 w1 g2 w2 : ℤ} (h1 : gNode π φ j w = some (g1, w1)) (h2 : gNode π φ (j + 1) w = some (g2,
    w2)) :
    ∃ C : ℝ, ∀ w'' : World π.U (Bool × ℤ), AgreeOff E w'' w →
      gRow π φ j upper w'' = (C : EReal) + link π φ j (primaryRow j upper) w'' := by
  refine ⟨correctedCost π (wall g n φ j) w (w1 : ℝ) (wallCenter π φ j (primaryRow j upper) w) +
    correctedCost π (wall g n φ (j + 1)) w (wallCenter π φ (j + 1) (primaryRow j upper) w) (w2 : ℝ),
    fun w'' h => ?_⟩
  have e1 : gNode π φ j w'' = some (g1, w1) := by
    rw [gNode_agree π φ j hG hA.disj h j (Or.inl rfl) hB.disj, h1]
  have e2 : gNode π φ (j + 1) w'' = some (g2, w2) := by
    rw [gNode_agree π φ j hG hA.disj h (j + 1) (Or.inr rfl) hB.disj, h2]
  unfold gRow
  rw [e1, e2]
  simp only
  have c1 := correctedCost_agree π (wall g n φ j) hA h (w1 : ℝ) (wallCenter π φ j (primaryRow j
  upper) w)
  have c2 := correctedCost_agree π (wall g n φ (j + 1)) hB h
    (wallCenter π φ (j + 1) (primaryRow j upper) w) (w2 : ℝ)
  rw [wallCenter_agree π φ j _ hA.disj h, wallCenter_agree π φ (j + 1) _ hB.disj h, c1, c2]
  rw [EReal.coe_add]
  exact add_right_comm _ _ _

/-- With a missing node the row price is `⊤`, for every world agreeing off `E`. -/
theorem gRow_top {w : World π.U (Bool × ℤ)} (hG : StripDisj g n E (longRoad g n))
    (hA : StripDisj g n E (gridRoad g n φ (true, j))) (hB : StripDisj g n E (gridRoad g n φ (true, j
    + 1)))
    (hn : gNode π φ j w = none ∨ gNode π φ (j + 1) w = none) {w'' : World π.U (Bool × ℤ)}
    (h : AgreeOff E w'' w) : gRow π φ j upper w'' = ⊤ := by
  apply gRow_eq_top
  rcases hn with hn | hn
  · left; rw [gNode_agree π φ j hG hA h j (Or.inl rfl) hB, hn]
  · right; rw [gNode_agree π φ j hG hA h (j + 1) (Or.inr rfl) hB, hn]

end Row

end AhlbergHoffman.Strict.Improvement.PriceDifferenceSmallAux
