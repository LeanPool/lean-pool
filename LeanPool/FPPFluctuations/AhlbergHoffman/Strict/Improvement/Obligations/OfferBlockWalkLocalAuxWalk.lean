/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferBlockWalkLocalAuxColumn
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingTripLocalAuxBasic

/-!
# Helpers for `offerBlockWalk_local`: the walk of the alternative in a merged world of the grid
roads

Source: Part V, Sections 9.3 and 9.5.

`offerBody` is the walk of the alternative read in one world `w` of the grid roads, from the four
data of the nodes
(`a₁ = g_t + ⌊longShift⌋`, `b₁ = g_l`, `a₂ = g_k`, `b₂ = g_{u'} + ⌊longShift⌋` on `G`, and `wl`,
`wk` on the walls `W_l, W_k`):
`offerBlockWalk` is `offerBody` of its alternative completion (`offerBlockWalk_eq`). `WallData`
collects the hypotheses on the
walls `W_j`, `t + 1 ≤ j ≤ u' - 1` (windows of agreement of the merged world, gauge windows and link
squares in the merge region,
tracking, levels of the rows). Then `offerBody` of the merged world, with all occurrence indices
carried by the shifts, is
`offerBody` of the world (`offerBody_merge`).
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.R415.P1
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal
  AhlbergHoffman.Strict.Improvement.WindowQuantitiesLocal
open AhlbergHoffman.Strict.Improvement.LinkLocalityAux
open AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkLocalAux

namespace AhlbergHoffman.Strict.Improvement.OfferBlockWalkLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### The walk of the alternative read in a world of the grid roads -/

/-- The contribution of the column `t + 1 + i` to the middle of the walk of the alternative: the
portion of the wall from the
entry (`wl` for the first column, the second occurrence of the crossing of the previous column
  otherwise) to the first
occurrence of the minimizing crossing, then the crossing. -/
noncomputable def midStep (π : RoadPair P g n) (φ : ℝ) (t wl : ℤ) (w : World π.U (Bool × ℤ)) (i : ℤ)
:
    Option (List AnyWalk) :=
  (crossingMinimizer π φ (t + 1 + i) (offerRowIndex t (t + 1 + i)) w).bind fun tj =>
    (if i = 0 then some wl
      else (crossingMinimizer π φ (t + 1 + i - 1) (offerRowIndex t (t + 1 + i - 1)) w).map fun tp =>
      tp.2.1).bind
      fun entry =>
        (occSegment (copyWalk π (wall g n φ (t + 1 + i)) w) entry tj.1).bind fun wp =>
          some [wp, (⟨_, _, tj.2.2⟩ : AnyWalk)]

/-- The walk of the alternative read in a world `w` of the grid roads, from the node data. -/
noncomputable def offerBody (π : RoadPair P g n) (φ : ℝ) (t u : ℤ) (w : World π.U (Bool × ℤ))
    (a₁ b₁ a₂ b₂ wl wk : ℤ) : Option AnyWalk :=
  (occSegment (copyWalk π (longRoad g n) w) a₁ b₁).bind fun g₁ =>
  (occSegment (copyWalk π (longRoad g n) w) a₂ b₂).bind fun g₂ =>
  ((List.range ((u - 1) - (t + 1)).toNat).mapM (midStep π φ t wl w)).bind fun mids =>
  (crossingMinimizer π φ (u - 1 - 1) (offerRowIndex t (u - 1 - 1)) w).bind fun tlast =>
  (occSegment (copyWalk π (wall g n φ (u - 1)) w) tlast.2.1 wk).bind fun wlast =>
  concatList ([g₁] ++ mids.flatten ++ [wlast, g₂])

/-- With the four nodes present, the walk of the alternative is `offerBody` of its completion. -/
theorem offerBlockWalk_eq (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (c : Fin 4) (x : World π.U
BlockLabel)
    {gt wt gu wu gl wl gk wk : ℤ}
    (h1 : primaryNode π L φ (pairEnds L m c).1 x = some (gt, wt))
    (h2 : primaryNode π L φ (pairEnds L m c).2 x = some (gu, wu))
    (h3 : offerNode π L φ m c ((pairEnds L m c).1 + 1) x = some (gl, wl))
    (h4 : offerNode π L φ m c ((pairEnds L m c).2 - 1) x = some (gk, wk)) :
    offerBlockWalk π L φ m c x =
      offerBody π φ (pairEnds L m c).1 (pairEnds L m c).2 (completionWorld π L (.offer m c) x)
        (gt + ⌊longShift π L (.offer m c) (pairEnds L m c).1 x⌋) gl gk
        (gu + ⌊longShift π L (.offer m c) (pairEnds L m c).2 x⌋) wl wk := by
  unfold offerBlockWalk
  rw [h1, h2, h3, h4]
  rfl

/-- `mapM` only depends on the values of the function on the list. -/
theorem mapM_congr' {α : Type} (f f' : ℤ → Option α) (l : List ℤ) (h : ∀ i ∈ l, f' i = f i) :
    l.mapM f' = l.mapM f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mapM_cons]
    rw [h a (by simp), ih fun i hi => h i (by simp [hi])]

/-- A segment of a walk whose records agree on a window of levels is carried by the reindexing. -/
theorem occSegment_window {p q : ParametrizedWalk} {ω ω' : Config} {A B : ℝ} {κ : ℤ}
    (h : WindowAgree p q ω ω' A B κ) {a b : ℤ} (ha : A ≤ p.val.2 a) (hb : p.val.2 b ≤ B) :
    occSegment q (a + κ) (b + κ) = occSegment p a b := by
  refine occSegment_shift κ fun c h1 h2 => ?_
  have m1 := clock_monotone p (Int.cast_le.mpr h1 : (a : ℝ) ≤ c)
  have m2 := clock_monotone p (Int.cast_le.mpr h2 : (c : ℝ) ≤ b)
  exact (CrossingTripLocal.agree_index_eq_left h ⟨ha.trans m1, m2.trans hb⟩).1

/-! ### The data on the walls of the columns -/

/-- The hypotheses on the walls `W_j`, `t + 1 ≤ j ≤ u' - 1`, of the alternative for the merge of `w`
with `v` along `R`.
-/
structure WallData (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (t u : ℤ) (R : Set Plane) (w v : World π.U
(Bool × ℤ))
    (κw : ℤ → ℤ) : Prop where
  hr : roundErr g n ≤ 1 / 2
  win : ∀ j : ℤ, t + 1 ≤ j → j ≤ u - 1 →
    WindowAgree (copyWalk π (wall g n φ j) w) (copyWalk π (wall g n φ j) (mergeWorld R w v)) w.1
      (mergeWorld R w v).1 (winLo L - 1) (2 + 1 + 1) (κw j)
  gauge : ∀ j : ℤ, t + 1 ≤ j → j ≤ u - 1 → ∀ k : ℤ, ⌊winLo L⌋ ≤ k → k ≤ ⌊(2 : ℝ)⌋ + 1 →
    gaugeWindow g n (wall g n φ j) k ⊆ R
  sq : ∀ i : ℤ, t + 1 ≤ i → i + 2 ≤ u → square g n 100 i (offerRowIndex t i) ⊆ R
  track : ∀ j : ℤ, t + 1 ≤ j → j ≤ u - 1 →
    Tracks π (wall g n φ j) w ∧ Tracks π (wall g n φ j) (mergeWorld R w v)
  level : ∀ i : ℤ, t + 1 ≤ i → i + 2 ≤ u →
    (winLo L + 1 ≤ wallLevel g φ i (offerRowIndex t i) ∧ wallLevel g φ i (offerRowIndex t i) ≤ 2 -
    1) ∧
    (winLo L + 1 ≤ wallLevel g φ (i + 1) (offerRowIndex t i) ∧
      wallLevel g φ (i + 1) (offerRowIndex t i) ≤ 2 - 1)

variable {π : RoadPair P g n} {L : ℕ} {φ : ℝ} {t u : ℤ} {R : Set Plane} {w v : World π.U (Bool × ℤ)}
  {κw : ℤ → ℤ}

/-- The link of the column `i` is the same in the merged world. -/
theorem WallData.link (hD : WallData π L φ t u R w v κw) {i : ℤ} (h1 : t + 1 ≤ i) (h2 : i + 2 ≤ u) :
    link π φ i (offerRowIndex t i) (mergeWorld R w v) = link π φ i (offerRowIndex t i) w := by
  obtain ⟨tr0, tr0'⟩ := hD.track i h1 (by omega)
  obtain ⟨tr1, tr1'⟩ := hD.track (i + 1) (by omega) (by omega)
  exact link_eq' π φ w v hD.hr i (offerRowIndex t i) R (hD.win i h1 (by omega)) (hD.win (i + 1) (by
  omega) (by omega))
    (hD.gauge i h1 (by omega)) (hD.gauge (i + 1) (by omega) (by omega)) (hD.sq i h1 h2) tr0 tr1 tr0'
    tr1'
    (hD.level i h1 h2).1 (hD.level i h1 h2).2

/-- The first minimizing crossing of the column `i` of the merged world is that of the world,
reindexed.
-/
theorem WallData.minimizer (hD : WallData π L φ t u R w v κw) {i : ℤ} (h1 : t + 1 ≤ i) (h2 : i + 2 ≤
u) :
    (crossingMinimizer π φ i (offerRowIndex t i) w = none ∧
      crossingMinimizer π φ i (offerRowIndex t i) (mergeWorld R w v) = none) ∨
      ∃ (tr : CrossingTriple π φ i w) (tr' : CrossingTriple π φ i (mergeWorld R w v)),
        crossingMinimizer π φ i (offerRowIndex t i) w = some tr ∧
        crossingMinimizer π φ i (offerRowIndex t i) (mergeWorld R w v) = some tr' ∧
        tr'.1 = tr.1 + κw i ∧ tr'.2.1 = tr.2.1 + κw (i + 1) ∧
        (⟨_, _, tr'.2.2⟩ : AnyWalk) = ⟨_, _, tr.2.2⟩ := by
  obtain ⟨tr0, tr0'⟩ := hD.track i h1 (by omega)
  obtain ⟨tr1, tr1'⟩ := hD.track (i + 1) (by omega) (by omega)
  exact column_minimizer π φ w v hD.hr i (offerRowIndex t i) R (hD.win i h1 (by omega))
    (hD.win (i + 1) (by omega) (by omega)) (hD.gauge i h1 (by omega)) (hD.gauge (i + 1) (by omega)
    (by omega))
    (hD.sq i h1 h2) tr0 tr1 tr0' tr1' (hD.level i h1 h2).1 (hD.level i h1 h2).2

/-- The occurrences of the first minimizing crossing of the column `i` have their clocks in `[winLo
L, 2]`.
-/
theorem WallData.clocks (hD : WallData π L φ t u R w v κw) {i : ℤ} (h1 : t + 1 ≤ i) (h2 : i + 2 ≤ u)
    {tr : CrossingTriple π φ i w} (htr : crossingMinimizer π φ i (offerRowIndex t i) w = some tr) :
    (winLo L ≤ (copyWalk π (wall g n φ i) w).val.2 tr.1 ∧ (copyWalk π (wall g n φ i) w).val.2 tr.1 ≤
        2)
    ∧
      (winLo L ≤ (copyWalk π (wall g n φ (i + 1)) w).val.2 tr.2.1 ∧
        (copyWalk π (wall g n φ (i + 1)) w).val.2 tr.2.1 ≤ 2) := by
  obtain ⟨tr0, -⟩ := hD.track i h1 (by omega)
  obtain ⟨tr1, -⟩ := hD.track (i + 1) (by omega) (by omega)
  exact minimizer_clocks π φ hD.hr i (offerRowIndex t i) w tr0 tr1 (hD.level i h1 h2).1 (hD.level i
  h1 h2).2 htr

/-! ### The middle columns -/

/-- The contribution of a middle column is the same in the merged world, with the entry reindexed.
-/
theorem midStep_merge (hD : WallData π L φ t u R w v κw) {wl : ℤ}
    (hwl : winLo L ≤ (copyWalk π (wall g n φ (t + 1)) w).val.2 wl) {i : ℤ} (hi0 : 0 ≤ i)
    (hi : t + 1 + i + 2 ≤ u) :
    midStep π φ t (wl + κw (t + 1)) (mergeWorld R w v) i = midStep π φ t wl w i := by
  have hj1 : t + 1 ≤ t + 1 + i := by omega
  unfold midStep
  rcases hD.minimizer hj1 hi with ⟨h1, h2⟩ | ⟨tj, tj', h1, h2, e1, e2, e3⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]
    simp only [Option.bind_some]
    -- the entry of the first occurrence on the wall
    have hent : ∃ E : Option ℤ,
        (if i = 0 then some (wl + κw (t + 1))
          else (crossingMinimizer π φ (t + 1 + i - 1) (offerRowIndex t (t + 1 + i - 1))
            (mergeWorld R w v)).map fun tp => tp.2.1) = E.map (fun e => e + κw (t + 1 + i)) ∧
        (if i = 0 then some wl
          else (crossingMinimizer π φ (t + 1 + i - 1) (offerRowIndex t (t + 1 + i - 1)) w).map
            fun tp => tp.2.1) = E ∧
        ∀ e : ℤ, E = some e → winLo L ≤ (copyWalk π (wall g n φ (t + 1 + i)) w).val.2 e := by
      by_cases hi' : i = 0
      · subst hi'
        refine ⟨some wl, by simp, by simp, fun e he => ?_⟩
        have : e = wl := (Option.some.inj he).symm
        subst this
        simpa using hwl
      · simp only [hi', ↓reduceIte]
        rcases hD.minimizer (i := t + 1 + i - 1) (by omega) (by omega) with
          ⟨h1', h2'⟩ | ⟨tp, tp', h1', h2', e1', e2', e3'⟩
        · exact ⟨none, by simp [h2'], by simp [h1'], by simp⟩
        · have hidx : t + 1 + i - 1 + 1 = t + 1 + i := by omega
          have e2'' : tp'.2.1 = tp.2.1 + κw (t + 1 + i) :=
            e2'.trans (congrArg (fun a => tp.2.1 + κw a) hidx)
          have hclk := (hD.clocks (i := t + 1 + i - 1) (by omega) (by omega) h1').2
          have hcl' : ∀ (a b x : ℤ), a = b → winLo L ≤ (copyWalk π (wall g n φ a) w).val.2 x →
              winLo L ≤ (copyWalk π (wall g n φ b) w).val.2 x := by
            intro a b x hab h; subst hab; exact h
          refine ⟨some tp.2.1, by simp [h2', e2''], by simp [h1'], fun e he => ?_⟩
          have : e = tp.2.1 := (Option.some.inj he).symm
          subst this
          exact hcl' _ _ tp.2.1 hidx hclk.1
    obtain ⟨E, hE1, hE2, hE3⟩ := hent
    rw [hE1, hE2]
    rcases E with _ | e
    · simp
    · simp only [Option.map_some, Option.bind_some]
      have hcl := (hD.clocks hj1 hi h1).1
      have hseg := occSegment_window (hD.win (t + 1 + i) hj1 (by omega)) (a := e) (b := tj.1)
        (by linarith [hE3 e rfl]) (by linarith [hcl.2])
      have hseg' : occSegment (copyWalk π (wall g n φ (t + 1 + i)) (mergeWorld R w v)) (e + κw (t +
      1 + i))
          tj'.1 = occSegment (copyWalk π (wall g n φ (t + 1 + i)) w) e tj.1 := by
        rw [e1]; exact hseg
      rw [hseg', e3]

/-! ### The walk of the alternative -/

/-- The walk of the alternative read in the merged world is the walk read in the world, when every
occurrence index is
carried by the reindexing of the record it lies on. -/
theorem offerBody_merge (hD : WallData π L φ t u R w v κw) (htu : t + 3 ≤ u) {a₁ b₁ a₂ b₂ wl wk κ1
κ2 : ℤ}
    (hκG1 : WindowAgree (copyWalk π (longRoad g n) w) (copyWalk π (longRoad g n) (mergeWorld R w v))
    w.1
      (mergeWorld R w v).1 ((t : ℝ) - 2) ((t : ℝ) + 3) κ1)
    (hκG2 : WindowAgree (copyWalk π (longRoad g n) w) (copyWalk π (longRoad g n) (mergeWorld R w v))
    w.1
      (mergeWorld R w v).1 ((u : ℝ) - 2) ((u : ℝ) + 3) κ2)
    (hc1 : (t : ℝ) - 2 ≤ (copyWalk π (longRoad g n) w).val.2 a₁ ∧
      (copyWalk π (longRoad g n) w).val.2 b₁ ≤ (t : ℝ) + 3)
    (hc2 : (u : ℝ) - 2 ≤ (copyWalk π (longRoad g n) w).val.2 a₂ ∧
      (copyWalk π (longRoad g n) w).val.2 b₂ ≤ (u : ℝ) + 3)
    (hwl : winLo L ≤ (copyWalk π (wall g n φ (t + 1)) w).val.2 wl)
    (hwk : (copyWalk π (wall g n φ (u - 1)) w).val.2 wk ≤ 2) :
    offerBody π φ t u (mergeWorld R w v) (a₁ + κ1) (b₁ + κ1) (a₂ + κ2) (b₂ + κ2) (wl + κw (t + 1))
        (wk + κw (u - 1)) =
      offerBody π φ t u w a₁ b₁ a₂ b₂ wl wk := by
  have hg1 := occSegment_window hκG1 hc1.1 hc1.2
  have hg2 := occSegment_window hκG2 hc2.1 hc2.2
  have hmids : (List.range ((u - 1) - (t + 1)).toNat).mapM (midStep π φ t (wl + κw (t + 1))
  (mergeWorld R w v)) =
      (List.range ((u - 1) - (t + 1)).toNat).mapM (midStep π φ t wl w) := by
    refine mapM_congr' _ _ _ fun i hi => ?_
    change i ∈ (List.range ((u - 1) - (t + 1)).toNat).flatMap (fun a : ℕ => [(a : ℤ)]) at hi
    obtain ⟨a, ha, hai⟩ := List.mem_flatMap.mp hi
    have ha' := List.mem_range.mp ha
    have hi_eq : i = (a : ℤ) := List.mem_singleton.mp hai
    subst i
    have h1 : (0 : ℤ) ≤ (a : ℤ) := by positivity
    have h2 : (a : ℤ) < (u - 1) - (t + 1) := by omega
    exact midStep_merge hD hwl h1 (by omega)
  have htail : ∀ (g₁ g₂ : AnyWalk) (mids : List (List AnyWalk)),
      (crossingMinimizer π φ (u - 1 - 1) (offerRowIndex t (u - 1 - 1)) (mergeWorld R w v)).bind (fun
      tlast =>
        (occSegment (copyWalk π (wall g n φ (u - 1)) (mergeWorld R w v)) tlast.2.1 (wk + κw (u -
        1))).bind
          fun wlast => concatList ([g₁] ++ mids.flatten ++ [wlast, g₂])) =
      (crossingMinimizer π φ (u - 1 - 1) (offerRowIndex t (u - 1 - 1)) w).bind (fun tlast =>
        (occSegment (copyWalk π (wall g n φ (u - 1)) w) tlast.2.1 wk).bind
          fun wlast => concatList ([g₁] ++ mids.flatten ++ [wlast, g₂])) := by
    intro g₁ g₂ mids
    rcases hD.minimizer (i := u - 1 - 1) (by omega) (by omega) with
      ⟨h1, h2⟩ | ⟨tl, tl', h1, h2, e1, e2, e3⟩
    · rw [h1, h2]; rfl
    · rw [h1, h2]
      simp only [Option.bind_some]
      have hidx : u - 1 - 1 + 1 = u - 1 := by omega
      have e2'' : tl'.2.1 = tl.2.1 + κw (u - 1) := e2.trans (congrArg (fun a => tl.2.1 + κw a) hidx)
      have hcl := (hD.clocks (i := u - 1 - 1) (by omega) (by omega) h1).2
      have hcl' : ∀ (a b x : ℤ), a = b → winLo L ≤ (copyWalk π (wall g n φ a) w).val.2 x →
          winLo L ≤ (copyWalk π (wall g n φ b) w).val.2 x := by
        intro a b x hab h; subst hab; exact h
      have hseg := occSegment_window (hD.win (u - 1) (by omega) le_rfl) (a := tl.2.1) (b := wk)
        (by linarith [hcl' _ _ tl.2.1 hidx hcl.1]) (by linarith [hwk])
      rw [e2'', hseg]
  unfold offerBody
  rw [hg1, hg2, hmids]
  simp only [htail]

end AhlbergHoffman.Strict.Improvement.OfferBlockWalkLocalAux
