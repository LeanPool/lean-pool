/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferCostLocalAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferCostLocalAuxLabel
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostLocalAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LongRoadWalkAgreeAux

/-!
# Helpers for `offerCost_local`: the occurrence shifts at one end of the alternative

Source: Part V, Section 9.3. Let `x'` agree with `x` as in `Compat` and let `e` be one of the two
cuts `t, u'` of the
cut pair. The walks of `G` in the primary completion and the walk of the wall `W_e` in the primary
completion of `x'` are
reindexings (`WindowAgree`) of those of `x` on the windows of levels about `e`, since the
radius-eleven tubes of the
windows and the gauge windows of radius forty lie in the end window about `e`, which is part of `J`;
the walk of `G` in
the alternative completion is a reindexing of that of `x` on the window about `e` too, since the two
completions of `x`
and of `x'` agree there except for the private inputs of `G` outside `J`. The reindexings `κG, κW,
κO` of these
three walks carry

* the canonical nodes at `e`, at `e + 1` and at `e - 1` (`crossingVertex_shift`; the walls of the
alternative are the
  same in `x` and in `x'`, so the second index of their nodes is not shifted);
* the gauge of the wall `W_e` at the node and the forward excess of `G` in the alternative between
the nodes;
* the shift `longShift` (`longShift x' = longShift x + κO - κG`), which is exactly the re-indexing
of `G` that the
  global occurrence indices need.

All of this is packaged in `EndShift`.
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.R415.P1
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal

namespace AhlbergHoffman.Strict.Improvement.OfferCostLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The walk of a copy tracks its nominal line in the world `w`. -/
def Tracks (π : RoadPair P g n) {Λ : Type} (c : RoadCopy Λ) (w : World π.U Λ) : Prop :=
  ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π c w) u - (1 / (n : ℝ)) • toPlane c.shift
    -
    (copyWalk π c w).val.2 u • copyDirection g c)‖ ≤ (g.s : ℝ) / 1000

/-- Equal walks and equal weights agree on every window, with the shift `0`. -/
theorem windowAgree_of_eq {p q : ParametrizedWalk} {ω ω' : Config} {A B : ℝ} (hp : q =
  p) (hω : ω' = ω) :
    WindowAgree p q ω ω' A B 0 := by
  subst hp hω
  exact ⟨by simp, by simp, fun j _ => by simp, fun u _ => by simp, fun j _ => rfl⟩

/-- The occurrence shifts at the end `e` (see the module docstring). -/
structure EndShift (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (c : Fin 4) (x x' : World π.U
  BlockLabel)
    (e : ℤ) (κG κW κO : ℤ) : Prop where
  /-- The primary node at `e`. -/
  node : primaryNode π L φ e x' = (primaryNode π L φ e x).map (fun k => (k.1 + κG, k.2 + κW))
  /-- The node of the alternative at `e + 1`. -/
  node_succ : offerNode π L φ m c (e + 1) x' = (offerNode π L φ m c (e + 1) x).map (fun k =>
    (k.1 + κO, k.2))
  /-- The node of the alternative at `e - 1`. -/
  node_pred : offerNode π L φ m c (e - 1) x' = (offerNode π L φ m c (e - 1) x).map (fun k =>
    (k.1 + κO, k.2))
  /-- The gauge of the wall at the primary node. -/
  gauge : ∀ gt wt : ℤ, primaryNode π L φ e x = some (gt, wt) →
    gaugeAt π (wall g n φ e) (completionWorld π L .primary x') ((wt + κW : ℤ) : ℝ) =
      gaugeAt π (wall g n φ e) (completionWorld π L .primary x) (wt : ℝ)
  /-- The shift of the occurrence coordinate of `G`. -/
  shift : longShift π L (.offer m c) e x' = longShift π L (.offer m c) e x + κO - κG
  /-- The forward excess of `G` in the alternative from the primary node to the node at `e + 1`. -/
  fwd_succ : ∀ gt wt gl wl : ℤ, primaryNode π L φ e x = some (gt, wt) →
    offerNode π L φ m c (e + 1) x = some (gl, wl) →
    forwardExcess f.h n (completionWorld π L (.offer m c) x').1
        (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x'))
        (((gt + κG : ℤ) : ℝ) + longShift π L (.offer m c) e x') ((gl + κO : ℤ) : ℝ) =
      forwardExcess f.h n (completionWorld π L (.offer m c) x).1
        (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x))
        ((gt : ℝ) + longShift π L (.offer m c) e x) (gl : ℝ)
  /-- The forward excess of `G` in the alternative from the node at `e - 1` to the primary node. -/
  fwd_pred : ∀ gt wt gk wk : ℤ, primaryNode π L φ e x = some (gt, wt) →
    offerNode π L φ m c (e - 1) x = some (gk, wk) →
    forwardExcess f.h n (completionWorld π L (.offer m c) x').1
        (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x'))
        ((gk + κO : ℤ) : ℝ) (((gt + κG : ℤ) : ℝ) + longShift π L (.offer m c) e x') =
      forwardExcess f.h n (completionWorld π L (.offer m c) x).1
        (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x))
        (gk : ℝ) ((gt : ℝ) + longShift π L (.offer m c) e x)


/-- The clocks of the two occurrences of a canonical crossing vertex are within `6r` of the crossing
parameters.
-/
theorem crossingVertex_clocks (π : RoadPair P g n) {Λ : Type} (cA cB : RoadCopy Λ) (o : Plane)
    {w : World π.U Λ} {a b : ℤ} (h : crossingVertex π cA cB o w = some (a, b)) :
    |(copyWalk π cA w).val.2 a - copyParameterAt g n cA o| ≤ 6 * ((g.s : ℝ) / 1000) ∧
      |(copyWalk π cB w).val.2 b - copyParameterAt g n cB o| ≤ 6 * ((g.s : ℝ) / 1000) :=
  CrossingTripLocal.crossingIdx_spec (r := (g.s : ℝ) / 1000) h

section EndShift

/-- The occurrence shifts at one end exist (see the module docstring). -/
theorem endShift (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (c : Fin 4) (J : Set Plane)
    {x x' : World π.U BlockLabel} (hC : Compat π L m c J x x')
    (hL : 41 ≤ L) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1)
    (hn : latticeConstant g ≤ (n : ℝ)) (hKs : 4 * latticeConstant g ≤ (g.s : ℝ) * n)
    {e : ℤ} (he : e = (pairEnds L m c).1 ∨ e = (pairEnds L m c).2)
    (hJ : {z : Plane | |abCoord g ((1 / (n : ℝ)) • z) 0 - (e : ℝ)| ≤ (L : ℝ)} ⊆ J)
    (hex : ∀ i : Fin 2, ∃ z : ℤ, ((n : ℝ) • ((e : ℝ) • directionA g + φ • directionB g)) i = z)
    (htG : Tracks π (longRoad g n) (completionWorld π L .primary x))
    (htW : Tracks π (wall g n φ e) (completionWorld π L .primary x))
    (htO : Tracks π (longRoad g n) (completionWorld π L (.offer m c) x)) :
    ∃ κG κW κO : ℤ, EndShift π L φ m c x x' e κG κW κO := by
  classical
  have hL' : (41 : ℝ) ≤ L := by exact_mod_cast hL
  have h6 := CrossingTripLocal.six_mul_le_one g
  have hmP := merge_primary hC
  have hmO := merge_offer hC
  have hphys := offer_phys hC
  -- the regions
  have hTG : copyTube g n (longRoad g n) ((e : ℝ) - 2) ((e : ℝ) + 3) ⊆ J := by
    refine (CrossingCostLocalAux.copyTube_subset_strip (i := e) (L := (L : ℝ)) _ fun τ hτ =>
      ?_).trans hJ
    rw [CrossingCostLocalAux.abCoord_copyNominal_long]
    have : |τ - (e : ℝ)| ≤ 3 := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    linarith
  have hTW : copyTube g n (wall g n φ e) (-2 - 1) (1 + 1 + 1) ⊆ J := by
    refine (CrossingCostLocalAux.copyTube_subset_strip (i := e) (L := (L : ℝ)) _ fun τ _ =>
      ?_).trans hJ
    rw [CrossingCostLocalAux.abCoord_copyNominal_wall φ e hex]
    simp only [sub_self, abs_zero, zero_add]
    linarith
  have hGW : ∀ k : ℤ, ⌊(-2 : ℝ)⌋ ≤ k → k ≤ ⌊(1 : ℝ)⌋ + 1 → gaugeWindow g n (wall g n φ e) k ⊆ J :=
    by
    intro k _ _
    refine (CrossingCostLocalAux.gaugeWindow_subset_strip (i := e) (L := (L : ℝ)) _ k ?_).trans hJ
    rw [CrossingCostLocalAux.abCoord_copyNominal_wall φ e hex]
    simp only [sub_self, abs_zero, zero_add]
    linarith
  -- the windows of agreement
  obtain ⟨κG, hPGm⟩ := CrossingTripLocal.copyWalk_windowAgree_of_subset hn π (longRoad g n)
    (A := (e : ℝ) - 2) (B := (e : ℝ) + 3) (by linarith) J hTG _ (completionWorld π L .primary x')
      htG
  obtain ⟨κW, hPWm⟩ := CrossingTripLocal.copyWalk_windowAgree_of_subset hn π (wall g n φ e)
    (A := -2 - 1) (B := 1 + 1 + 1) (by norm_num) J hTW _ (completionWorld π L .primary x') htW
  obtain ⟨κO, hOGm⟩ := CrossingTripLocal.copyWalk_windowAgree_of_subset hn π (longRoad g n)
    (A := (e : ℝ) - 2) (B := (e : ℝ) + 3) (by linarith) J hTG _ (completionWorld π L (.offer m c)
      x') htO
  have hPG := hPGm
  have hPW := hPWm
  have hOG := hOGm
  rw [hmP] at hPG hPW
  rw [hmO] at hOG
  have hprim : primaryNode π L φ e x' = (primaryNode π L φ e x).map (fun k => (k.1 + κG,
    k.2 + κW)) := by
    refine CrossingCostLocalAux.crossingVertex_shift π (longRoad g n) (wall g n φ e) ((e : ℝ) •
      directionA g)
      hPG hPW ?_ ?_ ?_ ?_
    · rw [PrimaryNodeSpecAux.longRoad_param]; linarith
    · rw [PrimaryNodeSpecAux.longRoad_param]; linarith
    · rw [CrossingCostLocalAux.wall_param φ e hex]; linarith
    · rw [CrossingCostLocalAux.wall_param φ e hex]; linarith
  -- the nodes of the alternative: the walls are the same in `x` and in `x'`
  have hoff : ∀ j : ℤ, e - 1 ≤ j → j ≤ e + 1 →
      offerNode π L φ m c j x' = (offerNode π L φ m c j x).map (fun k => (k.1 + κO, k.2)) := by
    intro j hj1 hj2
    have hj1' : (e : ℝ) - 1 ≤ j := by exact_mod_cast hj1
    have hj2' : (j : ℝ) ≤ e + 1 := by exact_mod_cast hj2
    have hlab : (wall g n φ j).label = (true, j) := by simp [wall, gridRoad]
    have hwall : WindowAgree (copyWalk π (wall g n φ j) (completionWorld π L (.offer m c) x))
        (copyWalk π (wall g n φ j) (completionWorld π L (.offer m c) x'))
        (completionWorld π L (.offer m c) x).1 (completionWorld π L (.offer m c) x').1
        (copyParameterAt g n (wall g n φ j) ((j : ℝ) • directionA g) - 1)
        (copyParameterAt g n (wall g n φ j) ((j : ℝ) • directionA g) + 2) 0 :=
      windowAgree_of_eq (copyWalk_eq_of_label π (wall g n φ j) hphys
        (by rw [hlab]; exact offer_label hC (by simp))) hphys
    have key := CrossingCostLocalAux.crossingVertex_shift π (longRoad g n) (wall g n φ j)
      ((j : ℝ) • directionA g) hOG hwall ?_ ?_ le_rfl (by linarith)
    · simp only [add_zero] at key
      exact key
    · rw [PrimaryNodeSpecAux.longRoad_param]; linarith
    · rw [PrimaryNodeSpecAux.longRoad_param]; linarith
  have hsucc := hoff (e + 1) (by omega) le_rfl
  have hpred := hoff (e - 1) le_rfl (by omega)
  -- the gauge of the wall at the primary node
  have hgauge : ∀ gt wt : ℤ, primaryNode π L φ e x = some (gt, wt) →
      gaugeAt π (wall g n φ e) (completionWorld π L .primary x') ((wt + κW : ℤ) : ℝ) =
        gaugeAt π (wall g n φ e) (completionWorld π L .primary x) (wt : ℝ) := by
    intro gt wt h
    obtain ⟨-, hk2⟩ := crossingVertex_clocks π _ _ _ h
    rw [CrossingCostLocalAux.wall_param φ e hex] at hk2
    have a := abs_le.mp hk2
    have hlo : (-2 : ℝ) ≤ (copyWalk π (wall g n φ e) (completionWorld π L .primary x)).val.2
        wt := by
      linarith [a.1]
    have hhi : (copyWalk π (wall g n φ e) (completionWorld π L .primary x)).val.2 wt ≤ 1 := by
      linarith [a.2]
    have := WindowQuantitiesLocal.gaugeAt_eq π (wall g n φ e) hGW (completionWorld π L .primary x)
      (completionWorld π L .primary x') hPWm hlo hhi
    rw [hmP] at this
    push_cast
    exact this
  -- the shift of `G`
  have hshift : longShift π L (.offer m c) e x' = longShift π L (.offer m c) e x + κO - κG := by
    unfold longShift copyCut
    rw [hOG.cutParameter_eq (t := (e : ℝ) - 1) ⟨by linarith, by linarith⟩,
      hPG.cutParameter_eq (t := (e : ℝ) - 1) ⟨by linarith, by linarith⟩]
    ring
  refine ⟨κG, κW, κO, ⟨hprim, hsucc, hpred, hgauge, hshift, ?_, ?_⟩⟩
  · -- forward excess from the primary node to the node at `e + 1`
    intro gt wt gl wl h1 h2
    obtain ⟨hk1, -⟩ := crossingVertex_clocks π _ _ _ h1
    obtain ⟨hl1, -⟩ := crossingVertex_clocks π _ _ _ h2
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
      (gl : ℝ) ∧
        (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)).val.2 (gl : ℝ) < (e : ℝ) +
            3
          := by
      constructor <;> linarith [a2.1, a2.2]
    have := CrossingCostLocalAux.forwardExcess_shift hOG f.h n hA hB
    have e1 : ((gt + κG : ℤ) : ℝ) + longShift π L (.offer m c) e x' =
        ((gt : ℝ) + longShift π L (.offer m c) e x) + κO := by
      rw [hshift]; push_cast; ring
    rw [e1]
    push_cast
    exact this
  · -- forward excess from the node at `e - 1` to the primary node
    intro gt wt gk wk h1 h2
    obtain ⟨hk1, -⟩ := crossingVertex_clocks π _ _ _ h1
    obtain ⟨hl1, -⟩ := crossingVertex_clocks π _ _ _ h2
    rw [PrimaryNodeSpecAux.longRoad_param] at hk1 hl1
    have a1 := abs_le.mp hk1
    have a2 := abs_le.mp hl1
    push_cast at a2
    obtain ⟨hclock, -⟩ := LongRoadWalkAgreeAux.walk_agree π L (by omega) hn hKs m c x he (gt : ℝ)
      (by linarith [a1.1]) (by linarith [a1.2])
    have hA : (e : ℝ) - 2 ≤ (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)).val.2
      (gk : ℝ) ∧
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
    have e1 : ((gt + κG : ℤ) : ℝ) + longShift π L (.offer m c) e x' =
        ((gt : ℝ) + longShift π L (.offer m c) e x) + κO := by
      rw [hshift]; push_cast; ring
    rw [e1]
    push_cast
    exact this

end EndShift

section Price

/-- The price of the alternative of `x'` is that of `x` (the alternative reads the primary inputs
only in the end windows).
-/
theorem offerPrice_eq (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (c : Fin 4) (J : Set Plane)
    {x x' : World π.U BlockLabel} (hC : Compat π L m c J x x')
    (hL : 41 ≤ L) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1)
    (hn : latticeConstant g ≤ (n : ℝ)) (hKs : 4 * latticeConstant g ≤ (g.s : ℝ) * n)
    (hJ1 : {z : Plane | |abCoord g ((1 / (n : ℝ)) • z) 0 - ((pairEnds L m c).1 : ℝ)| ≤ (L : ℝ)} ⊆ J)
    (hJ2 : {z : Plane | |abCoord g ((1 / (n : ℝ)) • z) 0 - ((pairEnds L m c).2 : ℝ)| ≤ (L : ℝ)} ⊆ J)
    (hex1 : ∀ i : Fin 2, ∃ z : ℤ,
      ((n : ℝ) • (((pairEnds L m c).1 : ℝ) • directionA g + φ • directionB g)) i = z)
    (hex2 : ∀ i : Fin 2, ∃ z : ℤ,
      ((n : ℝ) • (((pairEnds L m c).2 : ℝ) • directionA g + φ • directionB g)) i = z)
    (htG : Tracks π (longRoad g n) (completionWorld π L .primary x))
    (htW1 : Tracks π (wall g n φ (pairEnds L m c).1) (completionWorld π L .primary x))
    (htW2 : Tracks π (wall g n φ (pairEnds L m c).2) (completionWorld π L .primary x))
    (htO : Tracks π (longRoad g n) (completionWorld π L (.offer m c) x)) :
    offerPrice π L φ m c x' = offerPrice π L φ m c x := by
  classical
  obtain ⟨κG1, κW1, κO1, h1⟩ := endShift π L φ m c J hC hL hφ0 hφ1 hn hKs (e := (pairEnds L m c).1)
    (Or.inl rfl) hJ1 hex1 htG htW1 htO
  obtain ⟨κG2, κW2, κO2, h2⟩ := endShift π L φ m c J hC hL hφ0 hφ1 hn hKs (e := (pairEnds L m c).2)
    (Or.inr rfl) hJ2 hex2 htG htW2 htO
  rcases hnt : primaryNode π L φ (pairEnds L m c).1 x with _ | ⟨gt, wt⟩
  · have e1 : primaryNode π L φ (pairEnds L m c).1 x' = none := by rw [h1.node, hnt]; rfl
    simp [offerPrice, hnt, e1]
  rcases hnu : primaryNode π L φ (pairEnds L m c).2 x with _ | ⟨gu, wu⟩
  · have e1 : primaryNode π L φ (pairEnds L m c).2 x' = none := by rw [h2.node, hnu]; rfl
    simp [offerPrice, hnu, e1]
  rcases hnl : offerNode π L φ m c ((pairEnds L m c).1 + 1) x with _ | ⟨gl, wl⟩
  · have e1 : offerNode π L φ m c ((pairEnds L m c).1 + 1) x' = none := by
      rw [h1.node_succ, hnl]
      rfl
    simp [offerPrice, hnl, e1]
  rcases hnk : offerNode π L φ m c ((pairEnds L m c).2 - 1) x with _ | ⟨gk, wk⟩
  · have e1 : offerNode π L φ m c ((pairEnds L m c).2 - 1) x' = none := by
      rw [h2.node_pred, hnk]
      rfl
    simp [offerPrice, hnk, e1]
  have e1 : primaryNode π L φ (pairEnds L m c).1 x' = some (gt + κG1, wt + κW1) := by
    rw [h1.node, hnt]; rfl
  have e2 : primaryNode π L φ (pairEnds L m c).2 x' = some (gu + κG2, wu + κW2) := by
    rw [h2.node, hnu]; rfl
  have e3 : offerNode π L φ m c ((pairEnds L m c).1 + 1) x' = some (gl + κO1, wl) := by
    rw [h1.node_succ, hnl]; rfl
  have e4 : offerNode π L φ m c ((pairEnds L m c).2 - 1) x' = some (gk + κO2, wk) := by
    rw [h2.node_pred, hnk]; rfl
  have hphys := offer_phys hC
  have hwl : ∀ j : ℤ, (completionWorld π L (.offer m c) x').2 (wall g n φ j).label =
      (completionWorld π L (.offer m c) x).2 (wall g n φ j).label := fun j => by
    have hlab : (wall g n φ j).label = (true, j) := by simp [wall, gridRoad]
    rw [hlab]
    exact offer_label hC (by simp)
  have hcc : ∀ (j : ℤ) (u u' : ℝ), correctedCost π (wall g n φ j) (completionWorld π L (.offer m c)
    x') u u' =
      correctedCost π (wall g n φ j) (completionWorld π L (.offer m c) x) u u' := fun j u u' =>
    correctedCost_eq_of_label π (wall g n φ j) hphys (hwl j) u u'
  have hga : ∀ (j : ℤ) (u : ℝ), gaugeAt π (wall g n φ j) (completionWorld π L (.offer m c) x') u =
      gaugeAt π (wall g n φ j) (completionWorld π L (.offer m c) x) u := fun j u =>
    gaugeAt_eq_of_label π (wall g n φ j) hphys (hwl j) u
  have hwc : ∀ j k : ℤ, wallCenter π φ j k (completionWorld π L (.offer m c) x') =
      wallCenter π φ j k (completionWorld π L (.offer m c) x) := fun j k =>
    wallCenter_eq_of_label π φ j k hphys (offer_label hC (by simp))
  have hlk : ∀ j k : ℤ, link π φ j k (completionWorld π L (.offer m c) x') =
      link π φ j k (completionWorld π L (.offer m c) x) := fun j k =>
    link_eq_of_label π φ j k hphys (offer_label hC (by simp)) (offer_label hC (by simp))
  unfold offerPrice
  rw [hnt, hnu, hnl, hnk, e1, e2, e3, e4]
  dsimp only
  simp only [hcc, hwc, hga, hlk]
  rw [h1.gauge gt wt hnt, h1.fwd_succ gt wt gl wl hnt hnl, h2.fwd_pred gu wu gk wk hnu hnk,
    h2.gauge gu wu hnu]

/-- The normalized cost of the alternative of `x'` is that of `x`. -/
theorem offerCost_eq (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (c : Fin 4) (J : Set Plane)
    {x x' : World π.U BlockLabel} (hC : Compat π L m c J x x')
    (hL : 41 ≤ L) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1)
    (hn : latticeConstant g ≤ (n : ℝ)) (hKs : 4 * latticeConstant g ≤ (g.s : ℝ) * n)
    (hJ1 : {z : Plane | |abCoord g ((1 / (n : ℝ)) • z) 0 - ((pairEnds L m c).1 : ℝ)| ≤ (L : ℝ)} ⊆ J)
    (hJ2 : {z : Plane | |abCoord g ((1 / (n : ℝ)) • z) 0 - ((pairEnds L m c).2 : ℝ)| ≤ (L : ℝ)} ⊆ J)
    (hex1 : ∀ i : Fin 2, ∃ z : ℤ,
      ((n : ℝ) • (((pairEnds L m c).1 : ℝ) • directionA g + φ • directionB g)) i = z)
    (hex2 : ∀ i : Fin 2, ∃ z : ℤ,
      ((n : ℝ) • (((pairEnds L m c).2 : ℝ) • directionA g + φ • directionB g)) i = z)
    (htG : Tracks π (longRoad g n) (completionWorld π L .primary x))
    (htW1 : Tracks π (wall g n φ (pairEnds L m c).1) (completionWorld π L .primary x))
    (htW2 : Tracks π (wall g n φ (pairEnds L m c).2) (completionWorld π L .primary x))
    (htO : Tracks π (longRoad g n) (completionWorld π L (.offer m c) x)) :
    offerCost π L φ m c x' = offerCost π L φ m c x := by
  unfold offerCost
  rw [offerPrice_eq π L φ m c J hC hL hφ0 hφ1 hn hKs hJ1 hJ2 hex1 hex2 htG htW1 htW2 htO]

end Price

end AhlbergHoffman.Strict.Improvement.OfferCostLocalAux
