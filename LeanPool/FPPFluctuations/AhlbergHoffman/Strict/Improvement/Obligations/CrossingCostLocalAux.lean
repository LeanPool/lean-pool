/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingTripLocalAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowQuantitiesLocalAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostLocalAuxBasic

/-!
# Helpers for `crossingCost_local`: the column cost is a function of the window records

Source: Part V, Sections 9.1 and 9.2. The column cost `Z_i` of the master world only reads the
primary completion,
a world of the grid roads (`gCost`, `crossingCost_eq_gCost`), and `completionWorld` commutes with
merging
(`completionWorld_mergeWorld`).

On the grid world `w` and its merge `w' = mergeWorld I w v` along a region `I` containing the tubes
of the windows of
the longitudinal road `G` and of the walls `W_i, W_{i+1}`, the three walks of `w'` are reindexings
of those of `w`
(`WindowAgree`, shifts `κG, κ0, κ1`). Then

* the canonical nodes `c_i, c_{i+1}` of `w'` are those of `w` with the indices shifted
(`gNode_shift`,
  `crossingVertex_shift`: the nodes only read the occurrences with clocks within `6r` of the
  crossing parameters);
* the forward excess of `G` between the nodes and the corrected costs on the walls are unchanged
  (`forwardExcess_shift`, `correctedCost_shift`: gauges and signed excesses of the window are
  transported by the
  shift);
* hence `gLong` and `gRow` are unchanged, given that the link is (`gLong_shift`, `gRow_shift`), and
so is `gCost`
  (`gCost_shift`).
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.R415.P1
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal

namespace AhlbergHoffman.Strict.Improvement.CrossingCostLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### The cost as a function of the primary grid world -/

/-- The node `c_j` read in a world of the grid roads. -/
noncomputable def gNode (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (w : World π.U (Bool × ℤ)) :
    Option (ℤ × ℤ) :=
  crossingVertex π (longRoad g n) (wall g n φ j) ((j : ℝ) • directionA g) w

/-- The price `B_j` read in a world of the grid roads. -/
noncomputable def gLong (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (w : World π.U (Bool × ℤ)) : EReal :=
  match gNode π φ j w, gNode π φ (j + 1) w with
  | some (gj, wj), some (gj', wj') =>
      ((forwardExcess f.h n w.1 (copyWalk π (longRoad g n) w) gj gj' +
        gaugeAt π (wall g n φ j) w wj -
        gaugeAt π (wall g n φ (j + 1)) w wj' : ℝ) : EReal)
  | _, _ => ⊤

/-- The price `L_∓` read in a world of the grid roads. -/
noncomputable def gRow (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (upper : Bool) (w : World π.U (Bool ×
  ℤ)) :
    EReal :=
  match gNode π φ j w, gNode π φ (j + 1) w with
  | some (_, wj), some (_, wj') =>
      (correctedCost π (wall g n φ j) w (wj : ℝ) (wallCenter π φ j (primaryRow j upper) w) : EReal)
        +
        link π φ j (primaryRow j upper) w +
        (correctedCost π (wall g n φ (j + 1)) w
          (wallCenter π φ (j + 1) (primaryRow j upper) w) (wj' : ℝ) : EReal)
  | _, _ => ⊤

/-- The cost `Z_j` read in a world of the grid roads. -/
noncomputable def gCost (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (w : World π.U (Bool × ℤ)) : ℝ :=
  (min (gLong π φ j w) (min (gRow π φ j false w) (gRow π φ j true w))).toReal / π.value

/-- The cost of the master world is the cost of its primary completion. -/
theorem crossingCost_eq_gCost (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (x : World π.U
  BlockLabel) :
    crossingCost π L φ j x = gCost π φ j (completionWorld π L .primary x) := rfl

/-- Completing the master world commutes with merging along a region. -/
theorem completionWorld_mergeWorld (π : RoadPair P g n) (L : ℕ) (κ : Completion) (I : Set Plane)
    (x y : World π.U BlockLabel) :
    completionWorld π L κ (mergeWorld I x y) =
      mergeWorld I (completionWorld π L κ x) (completionWorld π L κ y) := by
  classical
  refine Prod.ext (funext fun e => ?_) rfl
  by_cases he : e ∈ retainedEdges g n L κ <;> by_cases hm : edgeMidpoint e ∈ I <;>
    simp [completionWorld, mergeWorld, mixConfig, he, hm]

theorem gLong_eq (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (w : World π.U (Bool × ℤ)) {a b a' b' : ℤ}
    (h : gNode π φ j w = some (a, b)) (h' : gNode π φ (j + 1) w = some (a', b')) :
    gLong π φ j w = ((forwardExcess f.h n w.1 (copyWalk π (longRoad g n) w) a a' +
        gaugeAt π (wall g n φ j) w b - gaugeAt π (wall g n φ (j + 1)) w b' : ℝ) : EReal) := by
  simp [gLong, h, h']

theorem gLong_eq_top (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (w : World π.U (Bool × ℤ))
    (h : gNode π φ j w = none ∨ gNode π φ (j + 1) w = none) : gLong π φ j w = ⊤ := by
  rcases h with h | h <;> simp [gLong, h]

theorem gRow_eq (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (upper : Bool) (w : World π.U (Bool × ℤ))
    {a b a' b' : ℤ} (h : gNode π φ j w = some (a, b)) (h' : gNode π φ (j + 1) w = some (a', b')) :
    gRow π φ j upper w =
      (correctedCost π (wall g n φ j) w (b : ℝ) (wallCenter π φ j (primaryRow j upper) w) : EReal) +
        link π φ j (primaryRow j upper) w +
        (correctedCost π (wall g n φ (j + 1)) w
          (wallCenter π φ (j + 1) (primaryRow j upper) w) (b' : ℝ) : EReal) := by
  simp [gRow, h, h']

theorem gRow_eq_top (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (upper : Bool) (w : World π.U (Bool × ℤ))
    (h : gNode π φ j w = none ∨ gNode π φ (j + 1) w = none) : gRow π φ j upper w = ⊤ := by
  rcases h with h | h <;> simp [gRow, h]

/-! ### Transport of the window quantities by the reindexing -/

section Shift

variable {Λ : Type}

/-- The forward excess between two occurrences with levels in `[A, B)` is unchanged by the
reindexing (in either order
of the occurrences). -/
theorem forwardExcess_shift {p q : ParametrizedWalk} {ω ω' : Config} {A B : ℝ} {κ : ℤ}
    (h : WindowAgree p q ω ω' A B κ) (hh : Plane →L[ℝ] ℝ) (m : ℕ+) {a b : ℝ}
    (ha : A ≤ p.val.2 a ∧ p.val.2 a < B) (hb : A ≤ p.val.2 b ∧ p.val.2 b < B) :
    forwardExcess hh m ω' q (a + κ) (b + κ) = forwardExcess hh m ω p a b := by
  have ha1 : cutParameter p A ≤ a := (cutParameter_le_iff p A a).mpr ha.1
  have hb1 : cutParameter p A ≤ b := (cutParameter_le_iff p A b).mpr hb.1
  have ha2 := CrossingTripLocal.lt_lastParameter_of_clock_lt p ha.2
  have hb2 := CrossingTripLocal.lt_lastParameter_of_clock_lt p hb.2
  unfold forwardExcess
  rw [h.cost_eq ha1 hb2, h.walkPoint_eq ha1 ha2, h.walkPoint_eq hb1 hb2]

/-- The canonical crossing vertex of the merged world is that of the world, with the indices
shifted.
-/
theorem crossingVertex_shift (π : RoadPair P g n) (cA cB : RoadCopy Λ) (o : Plane)
    {x x' : World π.U Λ} {AA BA AB BB : ℝ} {κA κB : ℤ}
    (hκA : WindowAgree (copyWalk π cA x) (copyWalk π cA x') x.1 x'.1 AA BA κA)
    (hκB : WindowAgree (copyWalk π cB x) (copyWalk π cB x') x.1 x'.1 AB BB κB)
    (hA1 : AA ≤ copyParameterAt g n cA o - 1) (hA2 : copyParameterAt g n cA o + 1 < BA)
    (hB1 : AB ≤ copyParameterAt g n cB o - 1) (hB2 : copyParameterAt g n cB o + 1 < BB) :
    crossingVertex π cA cB o x' =
      (crossingVertex π cA cB o x).map (fun k => (k.1 + κA, k.2 + κB)) := by
  have h6 := CrossingTripLocal.six_mul_le_one g
  refine CrossingTripLocal.crossingIdx_shift (r := (g.s : ℝ) / 1000) ?_ ?_
  · intro k hk
    refine CrossingTripLocal.agree_index_eq hκA ?_
    rcases hk with hk | hk
    · left
      have := abs_le.mp hk
      constructor <;> linarith
    · right
      have := abs_le.mp hk
      constructor <;> linarith
  · intro k hk
    refine CrossingTripLocal.agree_index_eq hκB ?_
    rcases hk with hk | hk
    · left
      have := abs_le.mp hk
      constructor <;> linarith
    · right
      have := abs_le.mp hk
      constructor <;> linarith

/-- The corrected cost between two occurrences of the window is unchanged by merging along a region
containing the
gauge windows, up to the shift. -/
theorem correctedCost_shift (π : RoadPair P g n) (c : RoadCopy Λ) {lo hi : ℝ} {R : Set Plane}
    (hR : ∀ i : ℤ, ⌊lo⌋ ≤ i → i ≤ ⌊hi⌋ + 1 → gaugeWindow g n c i ⊆ R) (x y : World π.U Λ) {κ : ℤ}
    (hκ : WindowAgree (copyWalk π c x) (copyWalk π c (mergeWorld R x y)) x.1 (mergeWorld R x y).1
      (lo - 1) (hi + 1 + 1) κ)
    {u u' : ℝ} (hu1 : lo ≤ (copyWalk π c x).val.2 u) (hu2 : (copyWalk π c x).val.2 u ≤ hi)
    (hv1 : lo ≤ (copyWalk π c x).val.2 u') (hv2 : (copyWalk π c x).val.2 u' ≤ hi) :
    correctedCost π c (mergeWorld R x y) (u + κ) (u' + κ) = correctedCost π c x u u' := by
  have hse : signedExcess f.h n (mergeWorld R x y).1 (copyWalk π c (mergeWorld R x y)) (u + κ) (u' +
  κ) =
      signedExcess f.h n x.1 (copyWalk π c x) u u' :=
    CrossingTripLocal.agree_signedExcess_level hκ f.h n ⟨by linarith, by linarith⟩ ⟨by linarith, by
    linarith⟩
  unfold correctedCost
  rw [hse, WindowQuantitiesLocal.gaugeAt_eq π c hR x y hκ hv1 hv2,
    WindowQuantitiesLocal.gaugeAt_eq π c hR x y hκ hu1 hu2]

end Shift

/-! ### The column `i` -/

section Column

variable (π : RoadPair P g n) (φ : ℝ) (i : ℤ) (I : Set Plane) (w v : World π.U (Bool × ℤ))

/-- The window records of `G` and of the walls `W_i, W_{i+1}` of the merged world are reindexings of
those of the
world. -/
structure Agree (κG κ0 κ1 : ℤ) (lo hi : ℝ) : Prop where
  long : WindowAgree (copyWalk π (longRoad g n) w)
    (copyWalk π (longRoad g n) (mergeWorld I w v)) w.1
    (mergeWorld I w v).1 ((i : ℝ) - 1) ((i : ℝ) + 3) κG
  wall0 : WindowAgree (copyWalk π (wall g n φ i) w)
    (copyWalk π (wall g n φ i) (mergeWorld I w v)) w.1
    (mergeWorld I w v).1 (lo - 1) (hi + 1 + 1) κ0
  wall1 : WindowAgree (copyWalk π (wall g n φ (i + 1)) w)
    (copyWalk π (wall g n φ (i + 1)) (mergeWorld I w v)) w.1
    (mergeWorld I w v).1 (lo - 1) (hi + 1 + 1) κ1
  gauge0 : ∀ k : ℤ, ⌊lo⌋ ≤ k → k ≤ ⌊hi⌋ + 1 → gaugeWindow g n (wall g n φ i) k ⊆ I
  gauge1 : ∀ k : ℤ, ⌊lo⌋ ≤ k → k ≤ ⌊hi⌋ + 1 → gaugeWindow g n (wall g n φ (i + 1)) k ⊆ I

variable {π φ i I w v}
variable {κG κ0 κ1 : ℤ} {lo hi : ℝ}

/-- The nominal parameters of the walls at the crossings with `G` are `-φ`. -/
structure Params (π : RoadPair P g n) (φ : ℝ) (i : ℤ) (lo hi : ℝ) : Prop where
  par0 : copyParameterAt g n (wall g n φ i) ((i : ℝ) • directionA g) = -φ
  par1 : copyParameterAt g n (wall g n φ (i + 1)) (((i + 1 : ℤ) : ℝ) • directionA g) = -φ
  lo_le : lo ≤ -φ - 1
  le_hi : -φ + 1 ≤ hi
  center0 : ∀ upper : Bool, lo ≤ rowHeight g (primaryRow i upper) - (i : ℝ) * (g.s : ℝ) - φ ∧
    rowHeight g (primaryRow i upper) - (i : ℝ) * (g.s : ℝ) - φ ≤ hi
  center1 : ∀ upper : Bool, lo ≤ rowHeight g (primaryRow i upper) - ((i + 1 : ℤ) : ℝ) * (g.s : ℝ) -
  φ ∧
    rowHeight g (primaryRow i upper) - ((i + 1 : ℤ) : ℝ) * (g.s : ℝ) - φ ≤ hi

theorem gNode_shift (hA : Agree π φ i I w v κG κ0 κ1 lo hi) (hP : Params π φ i lo hi) :
    gNode π φ i (mergeWorld I w v) = (gNode π φ i w).map (fun k => (k.1 + κG, k.2 + κ0)) ∧
    gNode π φ (i + 1) (mergeWorld I w v) = (gNode π φ (i + 1) w).map (fun k => (k.1 + κG, k.2 + κ1))
    := by
  constructor
  · refine crossingVertex_shift π _ _ _ hA.long hA.wall0 ?_ ?_ ?_ ?_
    · rw [PrimaryNodeSpecAux.longRoad_param]
    · rw [PrimaryNodeSpecAux.longRoad_param]; linarith
    · rw [hP.par0]; linarith [hP.lo_le]
    · rw [hP.par0]; linarith [hP.le_hi]
  · refine crossingVertex_shift π _ _ _ hA.long hA.wall1 ?_ ?_ ?_ ?_
    · rw [PrimaryNodeSpecAux.longRoad_param]; push_cast; linarith
    · rw [PrimaryNodeSpecAux.longRoad_param]; push_cast; linarith
    · rw [hP.par1]; linarith [hP.lo_le]
    · rw [hP.par1]; linarith [hP.le_hi]

/-- The clocks of the nodes lie in the windows. -/
theorem node_clocks (hP : Params π φ i lo hi) {gj wj gj' wj' : ℤ}
    (h : gNode π φ i w = some (gj, wj)) (h' : gNode π φ (i + 1) w = some (gj', wj')) :
    ((i : ℝ) - 1 ≤ (copyWalk π (longRoad g n) w).val.2 gj ∧ (copyWalk π (longRoad g n) w).val.2 gj <
        (i
    : ℝ) + 3) ∧
    ((i : ℝ) - 1 ≤ (copyWalk π (longRoad g n) w).val.2 gj' ∧
        (copyWalk π (longRoad g n) w).val.2 gj' <
    (i : ℝ) + 3) ∧
    (lo ≤ (copyWalk π (wall g n φ i) w).val.2 wj ∧ (copyWalk π (wall g n φ i) w).val.2 wj ≤ hi) ∧
    (lo ≤ (copyWalk π (wall g n φ (i + 1)) w).val.2 wj' ∧ (copyWalk π (wall g n φ (i +
        1)) w).val.2 wj'
    ≤ hi) := by
  have h6 := CrossingTripLocal.six_mul_le_one g
  obtain ⟨hk1, hk2⟩ := CrossingTripLocal.crossingIdx_spec (r := (g.s : ℝ) / 1000) h
  obtain ⟨hk1', hk2'⟩ := CrossingTripLocal.crossingIdx_spec (r := (g.s : ℝ) / 1000) h'
  rw [PrimaryNodeSpecAux.longRoad_param] at hk1 hk1'
  have hw0 : copyParameterAt g n (wall g n φ i) ((i : ℝ) • directionA g) = -φ := hP.par0
  have hw1 : copyParameterAt g n (wall g n φ (i + 1)) (((i + 1 : ℤ) : ℝ) • directionA g) = -φ :=
  hP.par1
  have a1 := abs_le.mp hk1
  have a2 := abs_le.mp hk1'
  have a3 := abs_le.mp hk2
  have a4 := abs_le.mp hk2'
  push_cast at a2
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have := hP.lo_le; rw [hw0] at a3; linarith [a3.1]
  · have := hP.le_hi; rw [hw0] at a3; linarith [a3.2]
  · have := hP.lo_le; rw [hw1] at a4; linarith [a4.1]
  · have := hP.le_hi; rw [hw1] at a4; linarith [a4.2]

theorem wallCenter_shift (hκ : WindowAgree (copyWalk π (wall g n φ i) w) (copyWalk π (wall g n φ i)
(mergeWorld I w v))
      w.1 (mergeWorld I w v).1 (lo - 1) (hi + 1 + 1) κ0) (k : ℤ)
    (hk : lo ≤ rowHeight g k - (i : ℝ) * (g.s : ℝ) - φ ∧ rowHeight g k - (i : ℝ) * (g.s : ℝ) - φ ≤
    hi) :
    wallCenter π φ i k (mergeWorld I w v) = wallCenter π φ i k w + κ0 := by
  unfold wallCenter copyCut
  exact hκ.cutParameter_eq ⟨by linarith [hk.1], by linarith [hk.2]⟩

theorem clock_wallCenter (c : RoadCopy (Bool × ℤ)) (w' : World π.U (Bool × ℤ)) (t : ℝ) :
    (copyWalk π c w').val.2 (copyCut π c w' t) = t := by
  unfold copyCut
  exact clock_cutParameter _ _

/-- The two rows have the same price in the merged world as in the world, if the link is unchanged.
-/
theorem gRow_shift (hA : Agree π φ i I w v κG κ0 κ1 lo hi) (hP : Params π φ i lo hi) (upper : Bool)
    (hlink : link π φ i (primaryRow i upper) (mergeWorld I w v) = link π φ i (primaryRow i upper) w)
    :
    gRow π φ i upper (mergeWorld I w v) = gRow π φ i upper w := by
  obtain ⟨hn0, hn1⟩ := gNode_shift hA hP
  rcases hc0 : gNode π φ i w with _ | ⟨gj, wj⟩
  · have e : gNode π φ i (mergeWorld I w v) = none := by rw [hn0, hc0]; rfl
    rw [gRow_eq_top π φ i upper _ (Or.inl e), gRow_eq_top π φ i upper _ (Or.inl hc0)]
  rcases hc1 : gNode π φ (i + 1) w with _ | ⟨gj', wj'⟩
  · have e : gNode π φ (i + 1) (mergeWorld I w v) = none := by rw [hn1, hc1]; rfl
    rw [gRow_eq_top π φ i upper _ (Or.inr e), gRow_eq_top π φ i upper _ (Or.inr hc1)]
  have e0 : gNode π φ i (mergeWorld I w v) = some (gj + κG, wj + κ0) := by rw [hn0, hc0]; rfl
  have e1 : gNode π φ (i + 1) (mergeWorld I w v) = some (gj' + κG, wj' + κ1) := by
    rw [hn1, hc1]
    rfl
  obtain ⟨-, -, ⟨hw1, hw2⟩, ⟨hw1', hw2'⟩⟩ := node_clocks hP hc0 hc1
  rw [gRow_eq π φ i upper _ e0 e1, gRow_eq π φ i upper _ hc0 hc1, hlink]
  have hs0 := wallCenter_shift hA.wall0 (primaryRow i upper) (hP.center0 upper)
  have hs1 : wallCenter π φ (i + 1) (primaryRow i upper) (mergeWorld I w v) =
      wallCenter π φ (i + 1) (primaryRow i upper) w + κ1 := by
    unfold wallCenter copyCut
    have hc := hP.center1 upper
    exact hA.wall1.cutParameter_eq ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hcl0 := clock_wallCenter (wall g n φ i) w (rowHeight g (primaryRow i upper) - (i : ℝ) * (g.s
  : ℝ) - φ)
  have hcl1 := clock_wallCenter (wall g n φ (i + 1)) w
    (rowHeight g (primaryRow i upper) - ((i + 1 : ℤ) : ℝ) * (g.s : ℝ) - φ)
  have hcc0 : correctedCost π (wall g n φ i) (mergeWorld I w v) ((wj + κ0 : ℤ) : ℝ)
      (wallCenter π φ i (primaryRow i upper) (mergeWorld I w v)) =
      correctedCost π (wall g n φ i) w (wj : ℝ) (wallCenter π φ i (primaryRow i upper) w) := by
    rw [hs0]
    push_cast
    refine correctedCost_shift π (wall g n φ i) hA.gauge0 w v hA.wall0 hw1 hw2 ?_ ?_
    · have := (hP.center0 upper).1
      change lo ≤ (copyWalk π (wall g n φ i) w).val.2 (copyCut π (wall g n φ i) w _)
      rw [clock_wallCenter]; exact this
    · have := (hP.center0 upper).2
      change (copyWalk π (wall g n φ i) w).val.2 (copyCut π (wall g n φ i) w _) ≤ hi
      rw [clock_wallCenter]; exact this
  have hcc1 : correctedCost π (wall g n φ (i + 1)) (mergeWorld I w v)
      (wallCenter π φ (i + 1) (primaryRow i upper) (mergeWorld I w v)) ((wj' + κ1 : ℤ) : ℝ) =
      correctedCost π (wall g n φ (i + 1)) w (wallCenter π φ (i + 1) (primaryRow i upper) w) (wj' :
      ℝ) := by
    rw [hs1]
    push_cast
    refine correctedCost_shift π (wall g n φ (i + 1)) hA.gauge1 w v hA.wall1 ?_ ?_ hw1' hw2'
    · have := (hP.center1 upper).1
      change lo ≤ (copyWalk π (wall g n φ (i + 1)) w).val.2 (copyCut π (wall g n φ (i + 1)) w _)
      rw [clock_wallCenter]; exact this
    · have := (hP.center1 upper).2
      change (copyWalk π (wall g n φ (i + 1)) w).val.2 (copyCut π (wall g n φ (i + 1)) w _) ≤ hi
      rw [clock_wallCenter]; exact this
  rw [hcc0, hcc1]

/-- The price of the forward portion of `G` is the same in the merged world as in the world. -/
theorem gLong_shift (hA : Agree π φ i I w v κG κ0 κ1 lo hi) (hP : Params π φ i lo hi) :
    gLong π φ i (mergeWorld I w v) = gLong π φ i w := by
  obtain ⟨hn0, hn1⟩ := gNode_shift hA hP
  rcases hc0 : gNode π φ i w with _ | ⟨gj, wj⟩
  · have e : gNode π φ i (mergeWorld I w v) = none := by rw [hn0, hc0]; rfl
    rw [gLong_eq_top π φ i _ (Or.inl e), gLong_eq_top π φ i _ (Or.inl hc0)]
  rcases hc1 : gNode π φ (i + 1) w with _ | ⟨gj', wj'⟩
  · have e : gNode π φ (i + 1) (mergeWorld I w v) = none := by rw [hn1, hc1]; rfl
    rw [gLong_eq_top π φ i _ (Or.inr e), gLong_eq_top π φ i _ (Or.inr hc1)]
  have e0 : gNode π φ i (mergeWorld I w v) = some (gj + κG, wj + κ0) := by rw [hn0, hc0]; rfl
  have e1 : gNode π φ (i + 1) (mergeWorld I w v) = some (gj' + κG, wj' + κ1) := by
    rw [hn1, hc1]
    rfl
  obtain ⟨⟨hg1, hg2⟩, ⟨hg1', hg2'⟩, ⟨hw1, hw2⟩, ⟨hw1', hw2'⟩⟩ := node_clocks hP hc0 hc1
  rw [gLong_eq π φ i _ e0 e1, gLong_eq π φ i _ hc0 hc1]
  have hF : forwardExcess f.h n (mergeWorld I w v).1 (copyWalk π (longRoad g n) (mergeWorld I w v))
      ((gj + κG : ℤ) : ℝ) ((gj' + κG : ℤ) : ℝ) =
      forwardExcess f.h n w.1 (copyWalk π (longRoad g n) w) gj gj' := by
    push_cast
    exact forwardExcess_shift hA.long f.h n ⟨hg1, hg2⟩ ⟨hg1', hg2'⟩
  have hg0 : gaugeAt π (wall g n φ i) (mergeWorld I w v) ((wj + κ0 : ℤ) : ℝ) = gaugeAt π (wall g n φ
  i) w wj := by
    push_cast
    exact WindowQuantitiesLocal.gaugeAt_eq π (wall g n φ i) hA.gauge0 w v hA.wall0 hw1 hw2
  have hg1 : gaugeAt π (wall g n φ (i + 1)) (mergeWorld I w v) ((wj' + κ1 : ℤ) : ℝ) =
      gaugeAt π (wall g n φ (i + 1)) w wj' := by
    push_cast
    exact WindowQuantitiesLocal.gaugeAt_eq π (wall g n φ (i + 1)) hA.gauge1 w v hA.wall1 hw1' hw2'
  rw [hF, hg0, hg1]

/-- The cost of the column is the same in the merged world as in the world, if the two links are. -/
theorem gCost_shift (hA : Agree π φ i I w v κG κ0 κ1 lo hi) (hP : Params π φ i lo hi)
    (hl0 : link π φ i (primaryRow i false) (mergeWorld I w v) = link π φ i (primaryRow i false) w)
    (hl1 : link π φ i (primaryRow i true) (mergeWorld I w v) = link π φ i (primaryRow i true) w) :
    gCost π φ i (mergeWorld I w v) = gCost π φ i w := by
  unfold gCost
  rw [gLong_shift hA hP, gRow_shift hA hP false hl0, gRow_shift hA hP true hl1]

end Column

end AhlbergHoffman.Strict.Improvement.CrossingCostLocalAux
