/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferBlockWalkLocalAuxColumn
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferCostLocalAux

/-!
# Helpers for `offerBlockWalk_local`: the occurrence shifts at one end of the alternative in a
merged world

Source: Part V, Sections 9.3 and 9.5. Let `x' = mergeWorld I x y` and let `e` be one of the two cuts
`t, u'` of the cut
pair. The walks of `G` and of the wall `W_e` in the primary completion of `x'`, and the walk of `G`
and the walls
`W_{e ± 1}` in the alternative completion of `x'`, are reindexings (`WindowAgree`) of those of `x`
on the windows of levels about
`e`, since the radius-eleven tubes and the gauge windows lie in `I`. The reindexings carry

* the canonical nodes at `e` (primary) and at `e ± 1` (alternative);
* the gauge of the wall `W_e` at the primary node and the forward excess of `G` in the alternative
between the nodes;
* the shift `longShift` (`longShift x' = longShift x + κGO - κGP`), an integer by `longShift_int`;
* the segments of the walk of `G` in the alternative between the nodes (clocks in the window).

All of this is packaged in `EndShift`.
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.R415.P1
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal
  AhlbergHoffman.Strict.Improvement.LinkLocalityAux
open AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkLocalAux

namespace AhlbergHoffman.Strict.Improvement.OfferBlockWalkLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The occurrence shifts at the end `e` of the merged world (see the module docstring). -/
structure EndShift (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (c : Fin 4) (I : Set Plane)
    (x y : World π.U BlockLabel) (e : ℤ) (κGP κWP κGO : ℤ) (κw : ℤ → ℤ) : Prop where
  /-- The primary node at `e`. -/
  node : primaryNode π L φ e (mergeWorld I x y) =
    (primaryNode π L φ e x).map (fun k => (k.1 + κGP, k.2 + κWP))
  /-- The node of the alternative at `e + 1`. -/
  node_succ : offerNode π L φ m c (e + 1) (mergeWorld I x y) =
    (offerNode π L φ m c (e + 1) x).map (fun k => (k.1 + κGO, k.2 + κw (e + 1)))
  /-- The node of the alternative at `e - 1`. -/
  node_pred : offerNode π L φ m c (e - 1) (mergeWorld I x y) =
    (offerNode π L φ m c (e - 1) x).map (fun k => (k.1 + κGO, k.2 + κw (e - 1)))
  /-- The gauge of the wall at the primary node. -/
  gauge : ∀ gt wt : ℤ, primaryNode π L φ e x = some (gt, wt) →
    gaugeAt π (wall g n φ e) (completionWorld π L .primary (mergeWorld I x y)) ((wt + κWP : ℤ) : ℝ)
      =
      gaugeAt π (wall g n φ e) (completionWorld π L .primary x) (wt : ℝ)
  /-- The shift of the occurrence coordinate of `G`. -/
  shift : longShift π L (.offer m c) e (mergeWorld I x y) = longShift π L (.offer m c) e x + κGO -
    κGP
  /-- The integer part of the shift. -/
  floor_shift : ⌊longShift π L (.offer m c) e (mergeWorld I x y)⌋ =
    ⌊longShift π L (.offer m c) e x⌋ + κGO - κGP
  /-- The forward excess of `G` in the alternative from the primary node to the node at `e + 1`. -/
  fwd_succ : ∀ gt wt gl wl : ℤ, primaryNode π L φ e x = some (gt, wt) →
    offerNode π L φ m c (e + 1) x = some (gl, wl) →
    forwardExcess f.h n (completionWorld π L (.offer m c) (mergeWorld I x y)).1
        (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) (mergeWorld I x y)))
        (((gt + κGP : ℤ) : ℝ) + longShift π L (.offer m c) e (mergeWorld I x y)) ((gl + κGO : ℤ) :
          ℝ) =
      forwardExcess f.h n (completionWorld π L (.offer m c) x).1
        (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x))
        ((gt : ℝ) + longShift π L (.offer m c) e x) (gl : ℝ)
  /-- The forward excess of `G` in the alternative from the node at `e - 1` to the primary node. -/
  fwd_pred : ∀ gt wt gk wk : ℤ, primaryNode π L φ e x = some (gt, wt) →
    offerNode π L φ m c (e - 1) x = some (gk, wk) →
    forwardExcess f.h n (completionWorld π L (.offer m c) (mergeWorld I x y)).1
        (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) (mergeWorld I x y)))
        ((gk + κGO : ℤ) : ℝ) (((gt + κGP : ℤ) : ℝ) + longShift π L (.offer m c) e (mergeWorld I x
          y)) =
      forwardExcess f.h n (completionWorld π L (.offer m c) x).1
        (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x))
        (gk : ℝ) ((gt : ℝ) + longShift π L (.offer m c) e x)
  /-- The clocks of the occurrences of `G` in the alternative at the primary node and the node at `e
  + 1` are in the
  window. -/
  occ_succ : ∀ gt wt gl wl : ℤ, primaryNode π L φ e x = some (gt, wt) →
    offerNode π L φ m c (e + 1) x = some (gl, wl) →
    (e : ℝ) - 2 ≤ (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)).val.2
        ((gt + ⌊longShift π L (.offer m c) e x⌋ : ℤ) : ℝ) ∧
      (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)).val.2 (gl : ℝ) ≤ (e : ℝ) + 3
  /-- The clocks of the occurrences of `G` in the alternative at the node at `e - 1` and the primary
  node are in the
  window. -/
  occ_pred : ∀ gt wt gk wk : ℤ, primaryNode π L φ e x = some (gt, wt) →
    offerNode π L φ m c (e - 1) x = some (gk, wk) →
    (e : ℝ) - 2 ≤ (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)).val.2 (gk : ℝ) ∧
      (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)).val.2
        ((gt + ⌊longShift π L (.offer m c) e x⌋ : ℤ) : ℝ) ≤ (e : ℝ) + 3
  /-- The window agreement of `G` in the alternative. -/
  windowG : WindowAgree (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x))
    (copyWalk π (longRoad g n) (mergeWorld I (completionWorld π L (.offer m c) x)
      (completionWorld π L (.offer m c) y)))
    (completionWorld π L (.offer m c) x).1
    (mergeWorld I (completionWorld π L (.offer m c) x) (completionWorld π L (.offer m c) y)).1
    ((e : ℝ) - 2) ((e : ℝ) + 3) κGO

/-- The shift `longShift` at an end is an integer (the walks of `G` in the two completions agree up
to an integer
reindexing near the end). -/
theorem longShift_int (π : RoadPair P g n) (L : ℕ) (hL : 17 ≤ L) (hK : latticeConstant g ≤ n)
    (hKs : 4 * latticeConstant g ≤ (g.s : ℝ) * n) (m : ℤ) (c : Fin 4) (x : World π.U BlockLabel) {e
    : ℤ}
    (he : e = (pairEnds L m c).1 ∨ e = (pairEnds L m c).2) :
    ∃ κ : ℤ, longShift π L (.offer m c) e x = κ := by
  have hAB : (e : ℝ) - 2 < (e : ℝ) + 2 := by linarith
  obtain ⟨hu, hω⟩ := LongRoadWalkAgreeAux.long_inputs_agree π L hL hKs m c x he
  have hrec := LongRoadWalkAgreeAux.copyWalk_record_eq_of_agree hK π (longRoad g n) hAB.le
    (completionWorld π L .primary x) (completionWorld π L (.offer m c) x) hu hω
  obtain ⟨κ, hκ⟩ := windowAgree_of_record_eq (ω := 0) (ω' := 0) hAB hrec (fun _ _ => rfl)
  refine ⟨κ, ?_⟩
  have h := hκ.cutParameter_eq (t := (e : ℝ) - 1) ⟨by linarith, by linarith⟩
  unfold longShift copyCut
  rw [h]; ring

/-- The occurrence shifts at one end of the merged world exist. -/
theorem endShift (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (c : Fin 4) (I : Set Plane)
    (x y : World π.U BlockLabel) (hL : 41 ≤ L) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1)
    (hn : latticeConstant g ≤ (n : ℝ)) (hKs : 4 * latticeConstant g ≤ (g.s : ℝ) * n)
    {e : ℤ} (he : e = (pairEnds L m c).1 ∨ e = (pairEnds L m c).2)
    (hex : ∀ (j : ℤ) (i : Fin 2), ∃ z : ℤ, ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) i
    = z)
    (hTG : copyTube g n (longRoad g n) ((e : ℝ) - 2) ((e : ℝ) + 3) ⊆ I)
    (hTW : copyTube g n (wall g n φ e) (winLo L - 1) (2 + 1 + 1) ⊆ I)
    (hGW : ∀ k : ℤ, ⌊winLo L⌋ ≤ k → k ≤ ⌊(2 : ℝ)⌋ + 1 → gaugeWindow g n (wall g n φ e) k ⊆ I)
    (κw : ℤ → ℤ)
    (hκs : WindowAgree (copyWalk π (wall g n φ (e + 1)) (completionWorld π L (.offer m c) x))
      (copyWalk π (wall g n φ (e + 1)) (mergeWorld I (completionWorld π L (.offer m c) x)
        (completionWorld π L (.offer m c) y)))
      (completionWorld π L (.offer m c) x).1
      (mergeWorld I (completionWorld π L (.offer m c) x) (completionWorld π L (.offer m c) y)).1
      (winLo L - 1) (2 + 1 + 1) (κw (e + 1)))
    (hκp : WindowAgree (copyWalk π (wall g n φ (e - 1)) (completionWorld π L (.offer m c) x))
      (copyWalk π (wall g n φ (e - 1)) (mergeWorld I (completionWorld π L (.offer m c) x)
        (completionWorld π L (.offer m c) y)))
      (completionWorld π L (.offer m c) x).1
      (mergeWorld I (completionWorld π L (.offer m c) x) (completionWorld π L (.offer m c) y)).1
      (winLo L - 1) (2 + 1 + 1) (κw (e - 1)))
    (htG : Tracks π (longRoad g n) (completionWorld π L .primary x))
    (htW : Tracks π (wall g n φ e) (completionWorld π L .primary x))
    (htO : Tracks π (longRoad g n) (completionWorld π L (.offer m c) x)) :
    ∃ κGP κWP κGO : ℤ, EndShift π L φ m c I x y e κGP κWP κGO κw := by
  classical
  have hL' : (41 : ℝ) ≤ L := by exact_mod_cast hL
  have h6 := CrossingTripLocal.six_mul_le_one g
  have hwlo : winLo L ≤ -2 := by unfold winLo; linarith
  have hmP := CrossingCostLocalAux.completionWorld_mergeWorld π L .primary I x y
  have hmO := CrossingCostLocalAux.completionWorld_mergeWorld π L (.offer m c) I x y
  have hex_e := hex e
  -- the windows of agreement
  obtain ⟨κGP, hPG⟩ := CrossingTripLocal.copyWalk_windowAgree_of_subset hn π (longRoad g n)
    (A := (e : ℝ) - 2) (B := (e : ℝ) + 3) (by linarith) I hTG (completionWorld π L .primary x)
    (completionWorld π L .primary y) htG
  obtain ⟨κWP, hPW⟩ := CrossingTripLocal.copyWalk_windowAgree_of_subset hn π (wall g n φ e)
    (A := winLo L - 1) (B := 2 + 1 + 1) (by linarith) I hTW (completionWorld π L .primary x)
    (completionWorld π L .primary y) htW
  obtain ⟨κGO, hOG⟩ := CrossingTripLocal.copyWalk_windowAgree_of_subset hn π (longRoad g n)
    (A := (e : ℝ) - 2) (B := (e : ℝ) + 3) (by linarith) I hTG (completionWorld π L (.offer m c) x)
    (completionWorld π L (.offer m c) y) htO
  obtain ⟨κls, hκls⟩ := longShift_int π L (by omega) hn hKs m c x he
  -- the primary node
  have hprim : primaryNode π L φ e (mergeWorld I x y) =
      (primaryNode π L φ e x).map (fun k => (k.1 + κGP, k.2 + κWP)) := by
    unfold primaryNode
    rw [hmP]
    refine CrossingCostLocalAux.crossingVertex_shift π (longRoad g n) (wall g n φ e) ((e : ℝ) •
    directionA g)
      hPG hPW ?_ ?_ ?_ ?_
    · rw [PrimaryNodeSpecAux.longRoad_param]; linarith
    · rw [PrimaryNodeSpecAux.longRoad_param]; linarith
    · rw [CrossingCostLocalAux.wall_param φ e hex_e]; linarith
    · rw [CrossingCostLocalAux.wall_param φ e hex_e]; linarith
  -- the nodes of the alternative
  have hoff : ∀ j : ℤ, e - 1 ≤ j → j ≤ e + 1 →
      WindowAgree (copyWalk π (wall g n φ j) (completionWorld π L (.offer m c) x))
        (copyWalk π (wall g n φ j) (mergeWorld I (completionWorld π L (.offer m c) x)
          (completionWorld π L (.offer m c) y)))
        (completionWorld π L (.offer m c) x).1
        (mergeWorld I (completionWorld π L (.offer m c) x) (completionWorld π L (.offer m c) y)).1
        (winLo L - 1) (2 + 1 + 1) (κw j) →
      offerNode π L φ m c j (mergeWorld I x y) =
        (offerNode π L φ m c j x).map (fun k => (k.1 + κGO, k.2 + κw j)) := by
    intro j hj1 hj2 hκ
    have hj1' : (e : ℝ) - 1 ≤ j := by exact_mod_cast hj1
    have hj2' : (j : ℝ) ≤ e + 1 := by exact_mod_cast hj2
    unfold offerNode
    rw [hmO]
    refine CrossingCostLocalAux.crossingVertex_shift π (longRoad g n) (wall g n φ j) ((j : ℝ) •
    directionA g)
      hOG hκ ?_ ?_ ?_ ?_
    · rw [PrimaryNodeSpecAux.longRoad_param]; linarith
    · rw [PrimaryNodeSpecAux.longRoad_param]; linarith
    · rw [CrossingCostLocalAux.wall_param φ j (hex j)]; linarith
    · rw [CrossingCostLocalAux.wall_param φ j (hex j)]; linarith
  have hsucc := hoff (e + 1) (by omega) le_rfl hκs
  have hpred := hoff (e - 1) le_rfl (by omega) hκp
  -- the gauge of the wall at the primary node
  have hgauge : ∀ gt wt : ℤ, primaryNode π L φ e x = some (gt, wt) →
      gaugeAt π (wall g n φ e) (completionWorld π L .primary (mergeWorld I x y)) ((wt + κWP : ℤ) :
      ℝ) =
        gaugeAt π (wall g n φ e) (completionWorld π L .primary x) (wt : ℝ) := by
    intro gt wt h
    obtain ⟨-, hk2⟩ := OfferCostLocalAux.crossingVertex_clocks π _ _ _ h
    rw [CrossingCostLocalAux.wall_param φ e hex_e] at hk2
    have a := abs_le.mp hk2
    have hlo : winLo L ≤ (copyWalk π (wall g n φ e) (completionWorld π L .primary x)).val.2 wt := by
      linarith [a.1]
    have hhi : (copyWalk π (wall g n φ e) (completionWorld π L .primary x)).val.2 wt ≤ 2 := by
      linarith [a.2]
    have := WindowQuantitiesLocal.gaugeAt_eq π (wall g n φ e) hGW (completionWorld π L .primary x)
      (completionWorld π L .primary y) hPW hlo hhi
    rw [hmP]
    push_cast
    exact this
  -- the shift of `G`
  have hshift : longShift π L (.offer m c) e (mergeWorld I x y) = longShift π L (.offer m c) e x +
  κGO - κGP := by
    unfold longShift copyCut
    rw [hmO, hmP]
    rw [hOG.cutParameter_eq (t := (e : ℝ) - 1) ⟨by linarith, by linarith⟩,
      hPG.cutParameter_eq (t := (e : ℝ) - 1) ⟨by linarith, by linarith⟩]
    ring
  have hfloor : ⌊longShift π L (.offer m c) e (mergeWorld I x y)⌋ =
      ⌊longShift π L (.offer m c) e x⌋ + κGO - κGP := by
    rw [hshift, show longShift π L (.offer m c) e x + κGO - κGP =
      longShift π L (.offer m c) e x + ((κGO - κGP : ℤ) : ℝ) by push_cast; ring,
      Int.floor_add_intCast]
    ring
  have hflo : ⌊longShift π L (.offer m c) e x⌋ = κls := by rw [hκls]; exact Int.floor_intCast _
  refine ⟨κGP, κWP, κGO, ⟨hprim, hsucc, hpred, hgauge, hshift, hfloor, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- forward excess from the primary node to the node at `e + 1`
    intro gt wt gl wl h1 h2
    obtain ⟨hk1, -⟩ := OfferCostLocalAux.crossingVertex_clocks π _ _ _ h1
    obtain ⟨hl1, -⟩ := OfferCostLocalAux.crossingVertex_clocks π _ _ _ h2
    rw [PrimaryNodeSpecAux.longRoad_param] at hk1 hl1
    have a1 := abs_le.mp hk1
    have a2 := abs_le.mp hl1
    push_cast at a2
    obtain ⟨hclock, -⟩ := LongRoadWalkAgreeAux.walk_agree π L (by omega) hn hKs m c x he (gt : ℝ)
      (by linarith [a1.1]) (by linarith [a1.2])
    have hA : (e : ℝ) - 2 ≤ (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)).val.2
          ((gt : ℝ) + longShift π L (.offer m c) e x) ∧
        (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)).val.2
          ((gt : ℝ) + longShift π L (.offer m c) e x) < (e : ℝ) + 3 := by
      rw [hclock]; constructor <;> linarith [a1.1, a1.2]
    have hB : (e : ℝ) - 2 ≤ (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)).val.2
        (gl
    : ℝ) ∧
        (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)).val.2 (gl : ℝ) < (e : ℝ) +
            3
        := by
      constructor <;> linarith [a2.1, a2.2]
    have := CrossingCostLocalAux.forwardExcess_shift hOG f.h n hA hB
    have e1 : ((gt + κGP : ℤ) : ℝ) + longShift π L (.offer m c) e (mergeWorld I x y) =
        ((gt : ℝ) + longShift π L (.offer m c) e x) + κGO := by
      rw [hshift]; push_cast; ring
    rw [e1, hmO]
    push_cast
    exact this
  · -- forward excess from the node at `e - 1` to the primary node
    intro gt wt gk wk h1 h2
    obtain ⟨hk1, -⟩ := OfferCostLocalAux.crossingVertex_clocks π _ _ _ h1
    obtain ⟨hl1, -⟩ := OfferCostLocalAux.crossingVertex_clocks π _ _ _ h2
    rw [PrimaryNodeSpecAux.longRoad_param] at hk1 hl1
    have a1 := abs_le.mp hk1
    have a2 := abs_le.mp hl1
    push_cast at a2
    obtain ⟨hclock, -⟩ := LongRoadWalkAgreeAux.walk_agree π L (by omega) hn hKs m c x he (gt : ℝ)
      (by linarith [a1.1]) (by linarith [a1.2])
    have hA : (e : ℝ) - 2 ≤ (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)).val.2
        (gk
    : ℝ) ∧
        (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)).val.2 (gk : ℝ) < (e : ℝ) +
            3
        := by
      constructor <;> linarith [a2.1, a2.2]
    have hB : (e : ℝ) - 2 ≤ (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)).val.2
          ((gt : ℝ) + longShift π L (.offer m c) e x) ∧
        (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)).val.2
          ((gt : ℝ) + longShift π L (.offer m c) e x) < (e : ℝ) + 3 := by
      rw [hclock]; constructor <;> linarith [a1.1, a1.2]
    have := CrossingCostLocalAux.forwardExcess_shift hOG f.h n hA hB
    have e1 : ((gt + κGP : ℤ) : ℝ) + longShift π L (.offer m c) e (mergeWorld I x y) =
        ((gt : ℝ) + longShift π L (.offer m c) e x) + κGO := by
      rw [hshift]; push_cast; ring
    rw [e1, hmO]
    push_cast
    exact this
  · -- the clocks in the window at the primary node and the node at `e + 1`
    intro gt wt gl wl h1 h2
    obtain ⟨hk1, -⟩ := OfferCostLocalAux.crossingVertex_clocks π _ _ _ h1
    obtain ⟨hl1, -⟩ := OfferCostLocalAux.crossingVertex_clocks π _ _ _ h2
    rw [PrimaryNodeSpecAux.longRoad_param] at hk1 hl1
    have a1 := abs_le.mp hk1
    have a2 := abs_le.mp hl1
    push_cast at a2
    obtain ⟨hclock, -⟩ := LongRoadWalkAgreeAux.walk_agree π L (by omega) hn hKs m c x he (gt : ℝ)
      (by linarith [a1.1]) (by linarith [a1.2])
    have hcast : (((gt + ⌊longShift π L (.offer m c) e x⌋ : ℤ)) : ℝ) =
        (gt : ℝ) + longShift π L (.offer m c) e x := by
      rw [hflo]; push_cast; rw [hκls]
    refine ⟨?_, by linarith [a2.2]⟩
    rw [hcast, hclock]; linarith [a1.1]
  · -- the clocks in the window at the node at `e - 1` and the primary node
    intro gt wt gk wk h1 h2
    obtain ⟨hk1, -⟩ := OfferCostLocalAux.crossingVertex_clocks π _ _ _ h1
    obtain ⟨hl1, -⟩ := OfferCostLocalAux.crossingVertex_clocks π _ _ _ h2
    rw [PrimaryNodeSpecAux.longRoad_param] at hk1 hl1
    have a1 := abs_le.mp hk1
    have a2 := abs_le.mp hl1
    push_cast at a2
    obtain ⟨hclock, -⟩ := LongRoadWalkAgreeAux.walk_agree π L (by omega) hn hKs m c x he (gt : ℝ)
      (by linarith [a1.1]) (by linarith [a1.2])
    have hcast : (((gt + ⌊longShift π L (.offer m c) e x⌋ : ℤ)) : ℝ) =
        (gt : ℝ) + longShift π L (.offer m c) e x := by
      rw [hflo]; push_cast; rw [hκls]
    refine ⟨by linarith [a2.1], ?_⟩
    rw [hcast, hclock]; linarith [a1.2]
  · exact hOG

end AhlbergHoffman.Strict.Improvement.OfferBlockWalkLocalAux
