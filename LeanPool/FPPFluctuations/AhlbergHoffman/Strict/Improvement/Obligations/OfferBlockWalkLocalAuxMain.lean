/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferBlockWalkLocalAuxMerge

/-!
# Helpers for `offerBlockWalk_local`: the deterministic assembly

Source: Part V, Sections 9.3 and 9.5.

`pairEnds_bounds`: the two cuts of the pair `c` of the block `m` lie in `[m b, m b + 12 L]` and `[m
b + 24 L, m b + 36 L]`.

`offer_det`: if the regions read by the alternative of the cut pair lie in `I` (`OfferRegion`), and
the walks of `G` (in the
primary and in the alternative completion), of the walls `W_t, W_{u'}` (in the primary completion)
and of the walls `W_j`,
`t - 1 ≤ j ≤ u' + 1` (in the alternative completion, and for `t + 1 ≤ j ≤ u' - 1` also in its merge)
track their nominal lines,
then the cost `U` and the walk of the alternative of `mergeWorld I x y` are those of `x`.
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.R415.P1
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal
  AhlbergHoffman.Strict.Improvement.LinkLocalityAux

namespace AhlbergHoffman.Strict.Improvement.OfferBlockWalkLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The two cuts of a pair of the block `m` lie in the possible ranges. -/
theorem pairEnds_bounds (L : ℕ) (m : ℤ) (c : Fin 4) :
    m * blockLength L ≤ (pairEnds L m c).1 ∧ (pairEnds L m c).1 ≤ m * blockLength L + 12 * (L : ℤ) ∧
      m * blockLength L + 24 * (L : ℤ) ≤ (pairEnds L m c).2 ∧
      (pairEnds L m c).2 ≤ m * blockLength L + 36 * (L : ℤ) := by
  have hc := c.isLt
  have h1 : (c.val / 2 : ℕ) = 0 ∨ (c.val / 2 : ℕ) = 1 := by omega
  have h2 : (c.val % 2 : ℕ) = 0 ∨ (c.val % 2 : ℕ) = 1 := by omega
  unfold pairEnds blockLength blockShift
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp only [h1, h2] <;> push_cast <;>
    constructor <;>
    (try constructor) <;> (try constructor) <;> nlinarith [Nat.cast_nonneg (α := ℤ) L]

/-- The deterministic locality of the alternative: the cost and the walk of the alternative of the
merged world are those of
the world, when the regions read lie in `I` and the relevant walks track their nominal lines. -/
theorem offer_det (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (c : Fin 4) (I : Set Plane)
    (x y : World π.U BlockLabel) (hL : 41 ≤ L) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1)
    (hn : latticeConstant g ≤ (n : ℝ)) (hKs : 4 * latticeConstant g ≤ (g.s : ℝ) * n) (hr : roundErr
    g n ≤ 1 / 2)
    (hex : ∀ (j : ℤ) (i : Fin 2), ∃ z : ℤ, ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) i
    = z)
    (hut : (((pairEnds L m c).2 : ℤ) : ℝ) - ((pairEnds L m c).1 : ℤ) ≤ 36 * (L : ℝ))
    (htu : (pairEnds L m c).1 + 3 ≤ (pairEnds L m c).2)
    (hReg : OfferRegion g n L φ (pairEnds L m c).1 (pairEnds L m c).2 I)
    (trGP : Tracks π (longRoad g n) (completionWorld π L .primary x))
    (trWP1 : Tracks π (wall g n φ (pairEnds L m c).1) (completionWorld π L .primary x))
    (trWP2 : Tracks π (wall g n φ (pairEnds L m c).2) (completionWorld π L .primary x))
    (trGO : Tracks π (longRoad g n) (completionWorld π L (.offer m c) x))
    (trWO : ∀ j : ℤ, (pairEnds L m c).1 - 1 ≤ j → j ≤ (pairEnds L m c).2 + 1 →
      Tracks π (wall g n φ j) (completionWorld π L (.offer m c) x))
    (trWM : ∀ j : ℤ, (pairEnds L m c).1 + 1 ≤ j → j ≤ (pairEnds L m c).2 - 1 →
      Tracks π (wall g n φ j) (mergeWorld I (completionWorld π L (.offer m c) x)
        (completionWorld π L (.offer m c) y))) :
    offerCost π L φ m c (mergeWorld I x y) = offerCost π L φ m c x ∧
      offerBlockWalk π L φ m c (mergeWorld I x y) = offerBlockWalk π L φ m c x := by
  classical
  have hL1 : 1 ≤ L := by omega
  have hwlo : winLo L ≤ -2 := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    unfold winLo; linarith
  -- the shifts of the walls of the alternative
  obtain ⟨κw, hκw⟩ : ∃ κw : ℤ → ℤ, ∀ j : ℤ, (pairEnds L m c).1 - 1 ≤ j → j ≤ (pairEnds L m c).2 + 1
  →
      WindowAgree (copyWalk π (wall g n φ j) (completionWorld π L (.offer m c) x))
        (copyWalk π (wall g n φ j) (mergeWorld I (completionWorld π L (.offer m c) x)
          (completionWorld π L (.offer m c) y)))
        (completionWorld π L (.offer m c) x).1
        (mergeWorld I (completionWorld π L (.offer m c) x) (completionWorld π L (.offer m c) y)).1
        (winLo L - 1) (2 + 1 + 1) (κw j) := by
    have key : ∀ j : ℤ, ∃ κ : ℤ, ((pairEnds L m c).1 - 1 ≤ j → j ≤ (pairEnds L m c).2 + 1 →
        WindowAgree (copyWalk π (wall g n φ j) (completionWorld π L (.offer m c) x))
          (copyWalk π (wall g n φ j) (mergeWorld I (completionWorld π L (.offer m c) x)
            (completionWorld π L (.offer m c) y)))
          (completionWorld π L (.offer m c) x).1
          (mergeWorld I (completionWorld π L (.offer m c) x) (completionWorld π L (.offer m c) y)).1
          (winLo L - 1) (2 + 1 + 1) κ) := by
      intro j
      by_cases hj : (pairEnds L m c).1 - 1 ≤ j ∧ j ≤ (pairEnds L m c).2 + 1
      · obtain ⟨κ, hκ⟩ := CrossingTripLocal.copyWalk_windowAgree_of_subset hn π (wall g n φ j)
          (A := winLo L - 1) (B := 2 + 1 + 1) (by linarith) I (hReg.tubeW j hj.1 hj.2)
          (completionWorld π L (.offer m c) x) (completionWorld π L (.offer m c) y) (trWO j hj.1
          hj.2)
        exact ⟨κ, fun _ _ => hκ⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
    choose κ hκ using key
    exact ⟨κ, hκ⟩
  -- the shifts at the two ends
  obtain ⟨κGP1, κWP1, κGO1, hE1⟩ := endShift π L φ m c I x y hL hφ0 hφ1 hn hKs
    (e := (pairEnds L m c).1) (Or.inl rfl) hex hReg.tubeG_t (hReg.tubeW _ (by omega) (by omega))
    (hReg.gaugeW _ le_rfl (by omega)) κw (hκw _ (by omega) (by omega)) (hκw _ (by omega) (by omega))
    trGP trWP1 trGO
  obtain ⟨κGP2, κWP2, κGO2, hE2⟩ := endShift π L φ m c I x y hL hφ0 hφ1 hn hKs
    (e := (pairEnds L m c).2) (Or.inr rfl) hex hReg.tubeG_u (hReg.tubeW _ (by omega) (by omega))
    (hReg.gaugeW _ (by omega) le_rfl) κw (hκw _ (by omega) (by omega)) (hκw _ (by omega) (by omega))
    trGP trWP2 trGO
  -- the data on the walls
  have hD : WallData π L φ (pairEnds L m c).1 (pairEnds L m c).2 I (completionWorld π L (.offer m c)
  x)
      (completionWorld π L (.offer m c) y) κw := by
    refine ⟨hr, fun j h1 h2 => hκw j (by omega) (by omega), fun j h1 h2 k hk1 hk2 => ?_,
      fun i h1 h2 => hReg.squareL i h1 h2, fun j h1 h2 => ⟨trWO j (by omega) (by omega), trWM j h1
      h2⟩,
      fun i h1 h2 => ?_⟩
    · exact hReg.gaugeW j (by omega) (by omega) k hk1 hk2
    · have := offer_levels g φ L (pairEnds L m c).1 (pairEnds L m c).2 i hL1 hφ0 hφ1 hut h1 h2
      refine ⟨⟨this.1.1, by linarith [this.1.2]⟩, ⟨this.2.1, by linarith [this.2.2]⟩⟩
  exact ⟨offerCost_merge π L φ m c I x y hL1 hφ0 hφ1 hex hE1 hE2 hD htu,
    offerBlockWalk_merge π L φ m c I x y hL1 hφ0 hφ1 hex hE1 hE2 hD htu⟩

end AhlbergHoffman.Strict.Improvement.OfferBlockWalkLocalAux
