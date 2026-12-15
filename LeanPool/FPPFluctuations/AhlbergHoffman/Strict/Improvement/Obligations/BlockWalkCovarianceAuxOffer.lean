/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkCovarianceAuxWalk

/-!
# Helpers for `blockWalk_covariance`: the alternative path under translation

Source: Part V, Sections 9.3, 9.4 and 9.5.

The price `offerPrice` and the walk `offerBlockWalk` of the alternative path of the master world
only read two grid worlds,
the primary completion `xP` and the alternative completion `xO` (`gOfferPrice`, `gOfferWalk`). If
both `xP` and `xO`
correspond to their translates by `z` (`Good`, with occurrence shifts `kGp` and `kGo` on `G`), the
price and the walk at the
cut levels `t + kb, u + kb` are those at `t, u` of the translates, the walk translated by `z`. The
occurrence offset of
`G` between the completions (`longShift`) moves by `kGo - kGp`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.BlockWalkCovarianceAux

open AhlbergHoffman.Strict.Improvement.LinkLawTranslateAux
open AhlbergHoffman.Strict.Improvement.CrossingCostLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### The alternative path in two grid worlds -/

/-- The occurrence offset of `G` near the level `e` between two grid worlds. -/
noncomputable def gLongShift (π : RoadPair P g n) (xO xP : World π.U (Bool × ℤ)) (e : ℤ) : ℝ :=
  copyCut π (longRoad g n) xO ((e : ℝ) - 1) - copyCut π (longRoad g n) xP ((e : ℝ) - 1)

/-- The price of the alternative path for the cut levels `t, u`, read in the grid worlds `xP` and
`xO`.
-/
noncomputable def gOfferPrice (π : RoadPair P g n) (φ : ℝ) (t u : ℤ) (xP xO : World π.U (Bool × ℤ))
  : EReal :=
  match gNode π φ t xP, gNode π φ u xP, gNode π φ (t + 1) xO, gNode π φ (u - 1) xO with
  | some (gt, wt), some (gu, wu), some (gl, wl), some (gk, wk) =>
      (( gaugeAt π (wall g n φ t) xP wt +
          forwardExcess f.h n xO.1 (copyWalk π (longRoad g n) xO) ((gt : ℝ) + gLongShift π xO xP t)
            gl -
          gaugeAt π (wall g n φ (t + 1)) xO wl +
          correctedCost π (wall g n φ (t + 1)) xO (wl : ℝ)
            (wallCenter π φ (t + 1) (offerRowIndex t (t + 1)) xO) : ℝ) : EReal) +
        (∑ j ∈ Finset.Ico (t + 1) (u - 1), link π φ j (offerRowIndex t j) xO) +
        (( (∑ j ∈ Finset.Ico (t + 1 + 1) (u - 1),
            correctedCost π (wall g n φ j) xO (wallCenter π φ j (offerRowIndex t (j - 1)) xO)
              (wallCenter π φ j (offerRowIndex t j) xO)) +
          correctedCost π (wall g n φ (u - 1)) xO
            (wallCenter π φ (u - 1) (offerRowIndex t (u - 1 - 1)) xO) (wk : ℝ) +
          gaugeAt π (wall g n φ (u - 1)) xO wk +
          forwardExcess f.h n xO.1 (copyWalk π (longRoad g n) xO) gk ((gu : ℝ) + gLongShift π xO xP
            u) -
          gaugeAt π (wall g n φ u) xP wu : ℝ) : EReal)
  | _, _, _, _ => ⊤

theorem offerPrice_eq_gOfferPrice (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (p : Fin 4)
    (x : World π.U BlockLabel) :
    offerPrice π L φ m p x = gOfferPrice π φ (pairEnds L m p).1 (pairEnds L m p).2
      (completionWorld π L .primary x) (completionWorld π L (.offer m p) x) := rfl

/-- The walk of the piece of the alternative path in the column `l + i` (wall part and crossing). -/
noncomputable def midPiece (π : RoadPair P g n) (φ : ℝ) (xO : World π.U (Bool × ℤ)) (t l wl : ℤ) (i
  : ℤ) :
    Option (List AnyWalk) :=
  (crossingMinimizer π φ (l + i) (offerRowIndex t (l + i)) xO).bind fun tj =>
    (if i = 0 then some wl
      else (crossingMinimizer π φ (l + i - 1) (offerRowIndex t (l + i - 1)) xO).map fun tp =>
        tp.2.1).bind
      fun entry =>
      (occSegment (copyWalk π (wall g n φ (l + i)) xO) entry tj.1).bind fun wp =>
        some [wp, (⟨_, _, tj.2.2⟩ : AnyWalk)]

/-- The walk of the alternative path for the cut levels `t, u`, read in the grid worlds `xP` and
`xO`.
-/
noncomputable def gOfferWalk (π : RoadPair P g n) (φ : ℝ) (t u : ℤ) (xP xO : World π.U (Bool × ℤ)) :
    Option AnyWalk :=
  match gNode π φ t xP, gNode π φ u xP, gNode π φ (t + 1) xO, gNode π φ (u - 1) xO with
  | some (gt, _), some (gu, _), some (gl, wl), some (gk, wk) =>
      (occSegment (copyWalk π (longRoad g n) xO) (gt + ⌊gLongShift π xO xP t⌋) gl).bind fun g₁ =>
      (occSegment (copyWalk π (longRoad g n) xO) gk (gu + ⌊gLongShift π xO xP u⌋)).bind fun g₂ =>
      ((List.range (u - 1 - (t + 1)).toNat).mapM (midPiece π φ xO t (t + 1) wl)).bind fun mids =>
      (crossingMinimizer π φ (u - 1 - 1) (offerRowIndex t (u - 1 - 1)) xO).bind fun tlast =>
      (occSegment (copyWalk π (wall g n φ (u - 1)) xO) tlast.2.1 wk).bind fun wlast =>
      concatList ([g₁] ++ mids.flatten ++ [wlast, g₂])
  | _, _, _, _ => none

theorem offerBlockWalk_eq_gOfferWalk (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (c : Fin 4)
    (x : World π.U BlockLabel) :
    offerBlockWalk π L φ m c x = gOfferWalk π φ (pairEnds L m c).1 (pairEnds L m c).2
      (completionWorld π L .primary x) (completionWorld π L (.offer m c) x) := by
  rfl

/-! ### Translation of the price -/

variable {π : RoadPair P g n} {φ : ℝ} {z : ℤ × ℤ} {kb : ℤ}

theorem offerRowIndex_shift (t j kb : ℤ) : offerRowIndex (t + kb) (j + kb) = offerRowIndex t j +
  8000 * kb := by
  unfold offerRowIndex
  ring

theorem forwardExcess_corr' {cx cy : RoadCopy (Bool × ℤ)} {x y : World π.U (Bool × ℤ)} {k i : ℤ} {W
  : ℤ × ℤ}
    (h : WalkCorr π cx cy x y k i W) (a b a' b' : ℝ) (ha : a' = a + k) (hb : b' = b + k) :
    forwardExcess f.h n x.1 (copyWalk π cx x) a' b' = forwardExcess f.h n y.1 (copyWalk π cy y) a b
      := by
  subst ha hb
  exact forwardExcess_corr h a b

theorem sum_Ico_reindex {M : Type*} [AddCommMonoid M] (F G : ℤ → M) (a b kb : ℤ) (h : ∀ j,
  F (j + kb) = G j) :
    ∑ j ∈ Finset.Ico (a + kb) (b + kb), F j = ∑ j ∈ Finset.Ico a b, G j := by
  rw [← Finset.sum_Ico_add']
  exact Finset.sum_congr rfl fun j _ => h j

section Prime

variable {kG : ℤ} {w : World π.U (Bool × ℤ)}

theorem Good.wallCenter' (hg : Good π φ z kb kG w) {j' k' : ℤ} (j k : ℤ) (hj : j' = j + kb)
    (hk : k' = k + 8000 * kb) : wallCenter π φ j' k' w = wallCenter π φ j k (Tg π z kb w) := by
  subst hj hk
  exact wallCenter_translate hg j k

theorem Good.correctedCost' (hg : Good π φ z kb kG w) {j' : ℤ} (j : ℤ) (hj : j' = j + kb) (u v : ℝ)
  :
    correctedCost π (wall g n φ j') w u v = correctedCost π (wall g n φ j) (Tg π z kb w) u v := by
  subst hj
  exact hg.correctedCost_wall j u v

theorem Good.gaugeAt' (hg : Good π φ z kb kG w) {j' : ℤ} (j : ℤ) (hj : j' = j + kb) (u : ℝ) :
    gaugeAt π (wall g n φ j') w u = gaugeAt π (wall g n φ j) (Tg π z kb w) u := by
  subst hj
  exact hg.gaugeAt_wall j u

theorem Good.link' (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) (hg : Good π φ z kb kG w)
  {j' k' : ℤ}
    (j k : ℤ) (hj : j' = j + kb) (hk : k' = k + 8000 * kb) : link π φ j' k' w = link π φ j k (Tg π
      z kb w) := by
  subst hj hk
  exact link_translate hz hg j k

theorem Good.gNode' (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) (hg : Good π φ z kb kG
  w) {j' : ℤ}
    (j : ℤ) (hj : j' = j + kb) :
    gNode π φ j' w = (gNode π φ j (Tg π z kb w)).map (fun v => (v.1 + kG, v.2)) := by
  subst hj
  exact gNode_translate hz hg j

end Prime

theorem gLongShift_translate {kGp kGo : ℤ} {xP xO : World π.U (Bool × ℤ)} (hP : Good π φ z kb kGp
  xP)
    (hO : Good π φ z kb kGo xO) (e : ℤ) :
    gLongShift π xO xP (e + kb) =
      gLongShift π (Tg π z kb xO) (Tg π z kb xP) e + kGo - kGp := by
  unfold gLongShift
  have h : (((e + kb : ℤ)) : ℝ) - 1 = ((e : ℝ) - 1) + (kb : ℤ) := by push_cast; ring
  rw [h, copyCut_corr hO.long.toWalkCorr, copyCut_corr hP.long.toWalkCorr]
  ring

theorem gOfferPrice_translate (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) {kGp kGo : ℤ}
    {xP xO : World π.U (Bool × ℤ)} (hP : Good π φ z kb kGp xP) (hO : Good π φ z kb kGo xO) (t u :
      ℤ) :
    gOfferPrice π φ (t + kb) (u + kb) xP xO = gOfferPrice π φ t u (Tg π z kb xP) (Tg π z kb xO) :=
      by
  have nt := hP.gNode' hz t rfl
  have nu := hP.gNode' hz u rfl
  have nl := hO.gNode' hz (t + 1) (j' := t + kb + 1) (by ring)
  have nk := hO.gNode' hz (u - 1) (j' := u + kb - 1) (by ring)
  unfold gOfferPrice
  rw [nt, nu, nl, nk]
  rcases h1 : gNode π φ t (Tg π z kb xP) with _ | ⟨gt, wt⟩ <;>
  rcases h2 : gNode π φ u (Tg π z kb xP) with _ | ⟨gu, wu⟩ <;>
  rcases h3 : gNode π φ (t + 1) (Tg π z kb xO) with _ | ⟨gl, wl⟩ <;>
  rcases h4 : gNode π φ (u - 1) (Tg π z kb xO) with _ | ⟨gk, wk⟩ <;>
  simp only [Option.map_some, Option.map_none]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (fun x : ℝ => (x : EReal)) ?_) ?_)
    (congrArg (fun x : ℝ => (x : EReal)) ?_)
  · have e1 : ((gt + kGp : ℤ) : ℝ) + gLongShift π xO xP (t + kb) =
        ((gt : ℝ) + gLongShift π (Tg π z kb xO) (Tg π z kb xP) t) + (kGo : ℤ) := by
      rw [gLongShift_translate hP hO]
      push_cast
      ring
    have efe := forwardExcess_corr' hO.long.toWalkCorr
      ((gt : ℝ) + gLongShift π (Tg π z kb xO) (Tg π z kb xP) t) (gl : ℝ)
      (((gt + kGp : ℤ) : ℝ) + gLongShift π xO xP (t + kb)) ((gl + kGo : ℤ) : ℝ) e1 (by
        push_cast
        rfl)
    rw [efe, hP.gaugeAt_wall t, hO.gaugeAt_wall_succ t, hO.correctedCost_wall_succ t,
      hO.wallCenter' (j' := t + kb + 1) (k' := offerRowIndex (t + kb) (t + kb + 1)) (t + 1)
        (offerRowIndex t (t + 1)) (by ring) (by unfold offerRowIndex; ring)]
  · rw [show t + kb + 1 = (t + 1) + kb by ring, show u + kb - 1 = (u - 1) + kb by ring]
    exact sum_Ico_reindex (fun j => link π φ j (offerRowIndex (t + kb) j) xO)
      (fun j => link π φ j (offerRowIndex t j) (Tg π z kb xO)) (t + 1) (u - 1) kb (fun j => by
        show link π φ (j + kb) (offerRowIndex (t + kb) (j + kb)) xO =
          link π φ j (offerRowIndex t j) (Tg π z kb xO)
        exact hO.link' hz j (offerRowIndex t j) rfl (offerRowIndex_shift t j kb))
  · have e2 : ((gu + kGp : ℤ) : ℝ) + gLongShift π xO xP (u + kb) =
        ((gu : ℝ) + gLongShift π (Tg π z kb xO) (Tg π z kb xP) u) + (kGo : ℤ) := by
      rw [gLongShift_translate hP hO]
      push_cast
      ring
    have efe := forwardExcess_corr' hO.long.toWalkCorr (gk : ℝ)
      ((gu : ℝ) + gLongShift π (Tg π z kb xO) (Tg π z kb xP) u) ((gk + kGo : ℤ) : ℝ)
      (((gu + kGp : ℤ) : ℝ) + gLongShift π xO xP (u + kb)) (by push_cast; rfl) e2
    have hsum : ∑ j ∈ Finset.Ico (t + kb + 1 + 1) (u + kb - 1),
          correctedCost π (wall g n φ j) xO (wallCenter π φ j (offerRowIndex (t + kb) (j - 1)) xO)
            (wallCenter π φ j (offerRowIndex (t + kb) j) xO) =
        ∑ j ∈ Finset.Ico (t + 1 + 1) (u - 1),
          correctedCost π (wall g n φ j) (Tg π z kb xO)
            (wallCenter π φ j (offerRowIndex t (j - 1)) (Tg π z kb xO))
            (wallCenter π φ j (offerRowIndex t j) (Tg π z kb xO)) := by
      rw [show t + kb + 1 + 1 = (t + 1 + 1) + kb by ring, show u + kb - 1 = (u - 1) + kb by ring]
      exact sum_Ico_reindex
        (fun j => correctedCost π (wall g n φ j) xO (wallCenter π φ j (offerRowIndex (t + kb) (j -
          1)) xO)
          (wallCenter π φ j (offerRowIndex (t + kb) j) xO))
        (fun j => correctedCost π (wall g n φ j) (Tg π z kb xO)
          (wallCenter π φ j (offerRowIndex t (j - 1)) (Tg π z kb xO))
          (wallCenter π φ j (offerRowIndex t j) (Tg π z kb xO))) (t + 1 + 1) (u - 1) kb (fun j => by
        show correctedCost π (wall g n φ (j + kb)) xO
            (wallCenter π φ (j + kb) (offerRowIndex (t + kb) (j + kb - 1)) xO)
            (wallCenter π φ (j + kb) (offerRowIndex (t + kb) (j + kb)) xO) =
          correctedCost π (wall g n φ j) (Tg π z kb xO)
            (wallCenter π φ j (offerRowIndex t (j - 1)) (Tg π z kb xO))
            (wallCenter π φ j (offerRowIndex t j) (Tg π z kb xO))
        rw [hO.correctedCost' j rfl, hO.wallCenter' j (offerRowIndex t (j - 1)) rfl
          (by unfold offerRowIndex; ring), hO.wallCenter' j (offerRowIndex t j) rfl
          (offerRowIndex_shift t j kb)])
    rw [efe, hsum, hO.correctedCost' (j' := u + kb - 1) (u - 1) (by ring),
      hO.wallCenter' (j' := u + kb - 1) (k' := offerRowIndex (t + kb) (u + kb - 1 - 1)) (u - 1)
        (offerRowIndex t (u - 1 - 1)) (by ring) (by unfold offerRowIndex; ring),
      hO.gaugeAt' (j' := u + kb - 1) (u - 1) (by ring), hP.gaugeAt_wall u]

/-! ### Translation of the walk -/

theorem minimizer_translate' (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) {kG : ℤ}
    {w : World π.U (Bool × ℤ)} (hg : Good π φ z kb kG w) {j' k' : ℤ} (j k : ℤ) (hj : j' = j + kb)
    (hk : k' = k + 8000 * kb) :
    (crossingMinimizer π φ j' k' w = none ∧ crossingMinimizer π φ j k (Tg π z kb w) = none) ∨
      ∃ (t : CrossingTriple π φ j' w) (t' : CrossingTriple π φ j (Tg π z kb w)),
        crossingMinimizer π φ j' k' w = some t ∧ crossingMinimizer π φ j k (Tg π z kb w) = some t' ∧
        t.1 = t'.1 ∧ t.2.1 = t'.2.1 ∧
          (⟨_, _, t.2.2⟩ : AnyWalk) = AnyWalk.translate z ⟨_, _, t'.2.2⟩ := by
  subst hj hk
  exact minimizer_translate hz hg j k

theorem piece_translate {p q : ParametrizedWalk} {i' : ℤ} {z : ℤ × ℤ} (h : Corr p q 0 i' z) {entry
  entry' a b : ℤ}
    (hent : entry = entry') (ha : a = b) {W W' : AnyWalk} (hW : W = AnyWalk.translate z W') :
    (occSegment p entry a).bind (fun wp => some [wp, W]) =
      ((occSegment q entry' b).bind (fun wp => some [wp, W'])).map (List.map (AnyWalk.translate z))
        := by
  subst hent ha hW
  rw [occSegment_corr_zero h]
  cases occSegment q entry a with
  | none => rfl
  | some wp => rfl

theorem midPiece_translate (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) {kG : ℤ}
    {xO : World π.U (Bool × ℤ)} (hO : Good π φ z kb kG xO) (t l wl i : ℤ) :
    midPiece π φ xO (t + kb) (l + kb) wl i =
      (midPiece π φ (Tg π z kb xO) t l wl i).map (List.map (AnyWalk.translate z)) := by
  unfold midPiece
  have hc : Corr (copyWalk π (wall g n φ (l + kb + i)) xO) (copyWalk π (wall g n φ (l + i)) (Tg π z
    kb xO)) 0 0 z := by
    rw [show l + kb + i = l + i + kb by ring]
    exact (hO.walls (l + i)).walk
  rcases minimizer_translate' hz hO (l + i) (offerRowIndex t (l + i)) (j' := l + kb + i)
    (k' := offerRowIndex (t + kb) (l + kb + i)) (by ring) (by unfold offerRowIndex; ring) with
    ⟨hx, hT⟩ | ⟨tj, tj', hx, hT, e1, e2, e3⟩
  · rw [hx, hT]
    rfl
  · rw [hx, hT]
    simp only [Option.bind_some]
    split_ifs with hi
    · simp only [Option.bind_some]
      exact piece_translate hc rfl e1 e3
    · rcases minimizer_translate' hz hO (l + i - 1) (offerRowIndex t (l + i - 1)) (j' :=
      l + kb + i - 1)
        (k' := offerRowIndex (t + kb) (l + kb + i - 1)) (by ring) (by unfold offerRowIndex; ring)
          with
        ⟨hx', hT'⟩ | ⟨tp, tp', hx', hT', f1, f2, f3⟩
      · rw [hx', hT']
        rfl
      · rw [hx', hT']
        simp only [Option.map_some, Option.bind_some]
        exact piece_translate hc f2 e1 e3

theorem gOfferWalk_translate (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) {kGp kGo : ℤ}
    {xP xO : World π.U (Bool × ℤ)} (hP : Good π φ z kb kGp xP) (hO : Good π φ z kb kGo xO) (t u :
      ℤ) :
    gOfferWalk π φ (t + kb) (u + kb) xP xO =
      (gOfferWalk π φ t u (Tg π z kb xP) (Tg π z kb xO)).map (AnyWalk.translate z) := by
  have nt := hP.gNode' hz t rfl
  have nu := hP.gNode' hz u rfl
  have nl := hO.gNode' hz (t + 1) (j' := t + kb + 1) (by ring)
  have nk := hO.gNode' hz (u - 1) (j' := u + kb - 1) (by ring)
  unfold gOfferWalk
  rw [nt, nu, nl, nk]
  rcases h1 : gNode π φ t (Tg π z kb xP) with _ | ⟨gt, wt⟩ <;>
  rcases h2 : gNode π φ u (Tg π z kb xP) with _ | ⟨gu, wu⟩ <;>
  rcases h3 : gNode π φ (t + 1) (Tg π z kb xO) with _ | ⟨gl, wl⟩ <;>
  rcases h4 : gNode π φ (u - 1) (Tg π z kb xO) with _ | ⟨gk, wk⟩ <;>
  simp only [Option.map_some, Option.map_none]
  have hg1 : occSegment (copyWalk π (longRoad g n) xO)
      (gt + kGp + ⌊gLongShift π xO xP (t + kb)⌋) (gl + kGo) =
      (occSegment (copyWalk π (longRoad g n) (Tg π z kb xO))
        (gt + ⌊gLongShift π (Tg π z kb xO) (Tg π z kb xP) t⌋) gl).map (AnyWalk.translate z) := by
    have : gt + kGp + ⌊gLongShift π xO xP (t + kb)⌋ =
        (gt + ⌊gLongShift π (Tg π z kb xO) (Tg π z kb xP) t⌋) + kGo := by
      rw [gLongShift_translate hP hO, Int.floor_sub_intCast, Int.floor_add_intCast]
      ring
    rw [this]
    exact occSegment_corr hO.long.walk _ _
  have hg2 : occSegment (copyWalk π (longRoad g n) xO) (gk + kGo)
      (gu + kGp + ⌊gLongShift π xO xP (u + kb)⌋) =
      (occSegment (copyWalk π (longRoad g n) (Tg π z kb xO)) gk
        (gu + ⌊gLongShift π (Tg π z kb xO) (Tg π z kb xP) u⌋)).map (AnyWalk.translate z) := by
    have : gu + kGp + ⌊gLongShift π xO xP (u + kb)⌋ =
        (gu + ⌊gLongShift π (Tg π z kb xO) (Tg π z kb xP) u⌋) + kGo := by
      rw [gLongShift_translate hP hO, Int.floor_sub_intCast, Int.floor_add_intCast]
      ring
    rw [this]
    exact occSegment_corr hO.long.walk _ _
  have hm : (List.range (u + kb - 1 - (t + kb + 1)).toNat).mapM (midPiece π φ xO (t + kb) (t + kb +
    1) wl) =
      ((List.range (u - 1 - (t + 1)).toNat).mapM (midPiece π φ (Tg π z kb xO) t (t + 1) wl)).map
        (List.map (List.map (AnyWalk.translate z))) := by
    have e : u + kb - 1 - (t + kb + 1) = u - 1 - (t + 1) := by ring
    rw [e, show t + kb + 1 = (t + 1) + kb by ring]
    exact mapM_map _ _ _ (fun i => midPiece_translate hz hO t (t + 1) wl i) _
  rw [hg1, hg2, hm]
  have hc : Corr (copyWalk π (wall g n φ (u + kb - 1)) xO) (copyWalk π (wall g n φ (u - 1)) (Tg π z
    kb xO)) 0 0 z := by
    rw [show u + kb - 1 = u - 1 + kb by ring]
    exact (hO.walls (u - 1)).walk
  rcases hs1 : occSegment (copyWalk π (longRoad g n) (Tg π z kb xO))
    (gt + ⌊gLongShift π (Tg π z kb xO) (Tg π z kb xP) t⌋) gl with _ | G1
  · simp
  rcases hs2 : occSegment (copyWalk π (longRoad g n) (Tg π z kb xO)) gk
    (gu + ⌊gLongShift π (Tg π z kb xO) (Tg π z kb xP) u⌋) with _ | G2
  · simp
  rcases hms : (List.range (u - 1 - (t + 1)).toNat).mapM (midPiece π φ (Tg π z kb xO) t (t + 1) wl)
    with _ | M
  · simp
  simp only [Option.map_some, Option.bind_some]
  rcases minimizer_translate' hz hO (u - 1 - 1) (offerRowIndex t (u - 1 - 1)) (j' := u + kb - 1 - 1)
    (k' := offerRowIndex (t + kb) (u + kb - 1 - 1)) (by ring) (by unfold offerRowIndex; ring) with
    ⟨hx, hT⟩ | ⟨tl, tl', hx, hT, e1, e2, e3⟩
  · rw [hx, hT]
    rfl
  · rw [hx, hT]
    simp only [Option.bind_some]
    have hw : occSegment (copyWalk π (wall g n φ (u + kb - 1)) xO) tl.2.1 wk =
        (occSegment (copyWalk π (wall g n φ (u - 1)) (Tg π z kb xO)) tl'.2.1 wk).map
          (AnyWalk.translate z) := by
      rw [e2]
      exact occSegment_corr_zero hc _ _
    rw [hw]
    rcases hws : occSegment (copyWalk π (wall g n φ (u - 1)) (Tg π z kb xO)) tl'.2.1 wk with _ | W
    · rfl
    · simp only [Option.map_some, Option.bind_some]
      rw [← concatList_translate]
      congr 1
      simp [List.map_append, List.map_flatten]

end AhlbergHoffman.Strict.Improvement.BlockWalkCovarianceAux
