/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LongRoadWalkAgreeAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrepareTrackingAux

/-!
# Helpers for `longRoad_gauge_agree`: merged worlds of the product integral of the gauge

Source: Part V, Section 9.3 ("For the gauges this follows by using the same product integral"). The
marked gauge of the
longitudinal road `G` at the level `i` is a product integral over the inputs located outside the
window
`U_i = gaugeWindow g n G i` of the forward excess of `G`, in the world `y` merged with the
completion world `x`
inside the window. The primary and an alternative completion give `G` the same private inputs, and
the same
physical weights on every edge of its strip meeting the window (these edges lie in the end window of
the alternative
completion and in the band of the primary one). Hence the two merged worlds give `G` the same rule
inputs, so the
same walk, and carry the same physical weight on every edge of the strip and outside the window; a
walk that
tracks its line traverses only strip edges.

* `abCoord_sub_smul_directionA_zero`: the first `(A, B)` coordinate of `y - t A` is that of `y`
minus `t`.
* `mem_retained_offer_of_mem_window`: a point of the window of a level within three of an end `e`
lies in the end
  window of the alternative completion.
* `merge_weight_eq`: the merged physical weights agree on the strip of `G` and outside the window.
* `copyWalk_merge_eq`: the merged worlds give `G` the same walk.
* `edge_mem_strip_of_tracking`: every edge of a walk tracking its line lies in the strip of the
line.
* `copyForward_merge_eq`: the forward excesses of `G` in the two merged worlds agree when the walk
tracks its line.
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.R415.P1
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal
open AhlbergHoffman.Strict.Improvement.LongRoadWalkAgreeAux

namespace AhlbergHoffman.Strict.Improvement.LongRoadGaugeAgreeAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-! ### Geometry of the window -/

/-- The first `(A, B)` coordinate of `y - t A` is that of `y` minus `t`. -/
theorem abCoord_sub_smul_directionA_zero (g : RoadGeometry f) (y : Plane) (t : ℝ) :
    abCoord g (y - t • directionA g) 0 = abCoord g y 0 - t := by
  have hs0 : 0 < (g.s : ℝ) := Rat.cast_pos.mpr g.s_pos
  have hs1 : (g.s : ℝ) < 1 / 4 := by
    have := (Rat.cast_lt (K := ℝ)).mpr g.s_lt
    simpa using this
  have hpos : 0 < 1 - (g.s : ℝ) ^ 2 := by nlinarith
  obtain ⟨h0, h1⟩ := frame_smul_directionA g t
  simp only [abCoord, Matrix.cons_val_zero, map_sub, Pi.sub_apply, h0, h1]
  field_simp
  ring

/-- A point of the window of the level `i`, `|i - e| ≤ 3`, of `G` lies in the end window `|ξ₁ - e| ≤
L`
retained by the alternative completion, for `L ≥ 43`. -/
theorem mem_retained_offer_of_mem_window (g : RoadGeometry f) (n : ℕ+) (L : ℕ) (hL : 43 ≤ L) (m : ℤ)
    (c : Fin 4) {e : ℤ} (he : e = (pairEnds L m c).1 ∨ e = (pairEnds L m c).2) {i : ℤ} (hi1 : e - 3
    ≤ i)
    (hi2 : i ≤ e + 3) {e' : Edge} (h : edgeMidpoint e' ∈ gaugeWindow g n (longRoad g n) i) :
    e' ∈ retainedEdges g n L (.offer m c) := by
  have hw : ‖abCoord g ((1 / (n : ℝ)) • edgeMidpoint e' - copyNominal g n (longRoad g n) i)‖ ≤ 40 :=
  h
  rw [copyNominal_longRoad] at hw
  have h0 := (norm_le_pi_norm (abCoord g ((1 / (n : ℝ)) • edgeMidpoint e' - (i : ℝ) • directionA g))
  0).trans hw
  rw [Real.norm_eq_abs, abCoord_sub_smul_directionA_zero] at h0
  have hL' : (43 : ℝ) ≤ L := by exact_mod_cast hL
  have hi1' : ((e : ℝ)) - 3 ≤ i := by exact_mod_cast hi1
  have hi2' : (i : ℝ) ≤ (e : ℝ) + 3 := by exact_mod_cast hi2
  have h3 : |abCoord g ((1 / (n : ℝ)) • edgeMidpoint e') 0 - (e : ℝ)| ≤ L := by
    have h4 : |(i : ℝ) - (e : ℝ)| ≤ 3 := by rw [abs_le]; constructor <;> linarith
    calc
      _ = |(abCoord g ((1 / (n : ℝ)) • edgeMidpoint e') 0 - (i : ℝ)) + ((i : ℝ) - (e : ℝ))| := by
        ring_nf
      _ ≤ |abCoord g ((1 / (n : ℝ)) • edgeMidpoint e') 0 - (i : ℝ)| + |(i : ℝ) - (e : ℝ)| :=
        abs_add_le _ _
      _ ≤ L := by linarith
  change _ ∨ _ ∨ _
  rcases he with rfl | rfl
  · exact Or.inl h3
  · exact Or.inr (Or.inl h3)

/-! ### Merged worlds -/

variable {P : Measure Config} [IsProbabilityMeasure P]

/-- The private inputs of `G` are the same in the primary and in an alternative completion. -/
theorem completion_label_eq {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (L : ℕ) (m : ℤ) (c :
Fin 4)
    (x : World π.U BlockLabel) :
    (completionWorld π L .primary x).2 (longRoad g n).label =
      (completionWorld π L (.offer m c) x).2 (longRoad g n).label := by
  have hP : (completionWorld π L .primary x).2 (longRoad g n).label = x.2 (.primary, some (false,
  0)) := by
    rw [longRoad_label]; rfl
  have hO : (completionWorld π L (.offer m c) x).2 (longRoad g n).label = x.2 (.primary, some
  (false, 0)) := by
    rw [longRoad_label]
    change x.2 (completionLabel (.offer m c) (false, 0)) = _
    rw [completionLabel_offer_long]
  rw [hP, hO]

/-- The physical weights of the primary and of an alternative completion agree on every edge of the
strip of `G`
meeting the window of a level within three of an end. -/
theorem completion_weight_eq {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (L : ℕ) (hL : 43 ≤
L)
    (hKs : 4 * latticeConstant g ≤ (g.s : ℝ) * n) (m : ℤ) (c : Fin 4) (x : World π.U BlockLabel) {e
    : ℤ}
    (he : e = (pairEnds L m c).1 ∨ e = (pairEnds L m c).2) {i : ℤ} (hi1 : e - 3 ≤ i) (hi2 : i ≤ e +
    3)
    {e' : Edge} (hs : e' ∈ stripEdges g n (copyDirection g (longRoad g n)) (longRoad g n).shift)
    (hw : edgeMidpoint e' ∈ gaugeWindow g n (longRoad g n) i) :
    (completionWorld π L .primary x).1 e' = (completionWorld π L (.offer m c) x).1 e' := by
  have h1 : e' ∈ retainedEdges g n L .primary := mem_retained_primary_of_mem_strip g n L hKs hs
  have h2 : e' ∈ retainedEdges g n L (.offer m c) :=
    mem_retained_offer_of_mem_window g n L hL m c he hi1 hi2 hw
  change mixConfig (retainedEdges g n L .primary) x.1 (x.2 (.primary, none)).2 e' =
    mixConfig (retainedEdges g n L (.offer m c)) x.1 (x.2 (.offer m c, none)).2 e'
  rw [mixConfig_of_mem h1, mixConfig_of_mem h2]

/-- The merged physical weights agree on every edge of the strip of `G` and on every edge located
outside the
window. -/
theorem merge_weight_eq {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (L : ℕ) (hL : 43 ≤ L)
    (hKs : 4 * latticeConstant g ≤ (g.s : ℝ) * n) (m : ℤ) (c : Fin 4) (x : World π.U BlockLabel) {e
    : ℤ}
    (he : e = (pairEnds L m c).1 ∨ e = (pairEnds L m c).2) {i : ℤ} (hi1 : e - 3 ≤ i) (hi2 : i ≤ e +
    3)
    (y : World π.U (Bool × ℤ)) {e' : Edge}
    (hs : e' ∈ stripEdges g n (copyDirection g (longRoad g n)) (longRoad g n).shift ∨
      edgeMidpoint e' ∉ gaugeWindow g n (longRoad g n) i) :
    (mergeWorld (gaugeWindow g n (longRoad g n) i) (completionWorld π L .primary x) y).1 e' =
      (mergeWorld (gaugeWindow g n (longRoad g n) i) (completionWorld π L (.offer m c) x) y).1 e' :=
      by
  by_cases hmem : edgeMidpoint e' ∈ gaugeWindow g n (longRoad g n) i
  · have hstrip := hs.resolve_right (not_not.mpr hmem)
    simp only [mergeWorld, hmem, ite_true]
    exact completion_weight_eq π L hL hKs m c x he hi1 hi2 hstrip hmem
  · simp [mergeWorld, hmem]

/-- A copy walk depends on the world only through the weights on its strip, the private weights off
its strip and
its private array. -/
theorem copyWalk_congr {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) {Λ : Type} (c : RoadCopy
Λ)
    (z z' : World π.U Λ)
    (h1 : mixConfig (stripEdges g n (copyDirection g c) c.shift) z.1 (z.2 c.label).2 =
      mixConfig (stripEdges g n (copyDirection g c) c.shift) z'.1 (z'.2 c.label).2)
    (h2 : (z.2 c.label).1 = (z'.2 c.label).1) :
    copyWalk π c z = copyWalk π c z' := by
  unfold copyWalk
  simp only [h1, h2]

/-- The two merged worlds give `G` the same walk. -/
theorem copyWalk_merge_eq {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (L : ℕ) (hL : 43 ≤ L)
    (hKs : 4 * latticeConstant g ≤ (g.s : ℝ) * n) (m : ℤ) (c : Fin 4) (x : World π.U BlockLabel) {e
    : ℤ}
    (he : e = (pairEnds L m c).1 ∨ e = (pairEnds L m c).2) {i : ℤ} (hi1 : e - 3 ≤ i) (hi2 : i ≤ e +
    3)
    (y : World π.U (Bool × ℤ)) :
    copyWalk π (longRoad g n)
        (mergeWorld (gaugeWindow g n (longRoad g n) i) (completionWorld π L .primary x) y) =
      copyWalk π (longRoad g n)
        (mergeWorld (gaugeWindow g n (longRoad g n) i) (completionWorld π L (.offer m c) x) y) := by
  have hlab := completion_label_eq π L m c x
  refine copyWalk_congr π _ _ _ ?_ ?_
  · funext e'
    by_cases hs : e' ∈ stripEdges g n (copyDirection g (longRoad g n)) (longRoad g n).shift
    · rw [mixConfig_of_mem hs, mixConfig_of_mem hs]
      exact merge_weight_eq π L hL hKs m c x he hi1 hi2 y (Or.inl hs)
    · rw [mixConfig_of_notMem hs, mixConfig_of_notMem hs]
      by_cases hmem : edgeMidpoint e' ∈ gaugeWindow g n (longRoad g n) i
      · simp only [mergeWorld, hmem, ite_true, hlab]
      · simp [mergeWorld, hmem]
  · funext j
    by_cases hmem : π.U.location j ∈ gaugeWindow g n (longRoad g n) i
    · simp only [mergeWorld, hmem, ite_true, hlab]
    · simp [mergeWorld, hmem]

/-! ### Tracking walks traverse only strip edges -/

/-- Every edge of a walk tracking the nominal line of a copy lies in the strip of the line. -/
theorem edge_mem_strip_of_tracking (g : RoadGeometry f) (n : ℕ+) {Λ : Type} (c : RoadCopy Λ)
    (w : ParametrizedWalk)
    (htrack : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint w u - (1 / (n : ℝ)) • toPlane c.shift -
      w.val.2 u • copyDirection g c)‖ ≤ (g.s : ℝ) / 1000) (k : ℤ) :
    (⟨s(w.val.1 k, w.val.1 (k + 1)),
        w.property.1 k⟩ : Edge) ∈ stripEdges g n (copyDirection g c) c.shift := by
  refine ⟨w.val.2 ((k : ℝ) + 1 / 2), ?_⟩
  have h := htrack ((k : ℝ) + 1 / 2)
  rw [walkPoint_intCast_add_half] at h
  have hmid : edgeMidpoint (⟨s(w.val.1 k, w.val.1 (k + 1)), w.property.1 k⟩ : Edge) =
      midpoint ℝ (toPlane (w.val.1 k)) (toPlane (w.val.1 (k + 1))) := edgeMidpoint_eq rfl
  rw [hmid, sub_add_eq_sub_sub]
  exact h.trans (le_add_of_nonneg_right (div_nonneg (latticeConstant_nonneg g) (Nat.cast_nonneg _)))

/-- The forward excess of a copy is the same in two worlds that give it the same walk and the same
weight on every
edge of that walk. -/
theorem copyForward_eq_of_walk_eq {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) {Λ : Type}
    (c : RoadCopy Λ) (z z' : World π.U Λ) (hw : copyWalk π c z = copyWalk π c z')
    (hedge : ∀ k : ℤ,
      z.1 ⟨s((copyWalk π c z).val.1 k, (copyWalk π c z).val.1 (k + 1)),
          (copyWalk π c z).property.1 k⟩ =
        z'.1 ⟨s((copyWalk π c z).val.1 k, (copyWalk π c z).val.1 (k + 1)),
            (copyWalk π c z).property.1 k⟩)
    (i : ℤ) (j : ℕ) :
    copyForward π c z i j = copyForward π c z' i j := by
  have hs : ∀ a b : ℝ, fractionalOccurrenceCost z.1 (copyWalk π c z) a b =
      fractionalOccurrenceCost z'.1 (copyWalk π c z) a b := by
    intro a b
    unfold fractionalOccurrenceCost
    exact Finset.sum_congr rfl fun k _ => by rw [hedge k]
  unfold copyForward
  simp only [copyCut, forwardExcess, ← hw, hs]

/-- The forward excess of `G` in the two merged worlds agree when the walk of `G` in the first one
tracks its
line. -/
theorem copyForward_merge_eq {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (L : ℕ) (hL : 43 ≤
L)
    (hKs : 4 * latticeConstant g ≤ (g.s : ℝ) * n) (m : ℤ) (c : Fin 4) (x : World π.U BlockLabel) {e
    : ℤ}
    (he : e = (pairEnds L m c).1 ∨ e = (pairEnds L m c).2) {i : ℤ} (hi1 : e - 3 ≤ i) (hi2 : i ≤ e +
    3)
    (y : World π.U (Bool × ℤ))
    (htrack : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) •
      walkPoint (copyWalk π (longRoad g n)
        (mergeWorld (gaugeWindow g n (longRoad g n) i) (completionWorld π L .primary x) y)) u -
        (1 / (n : ℝ)) • toPlane (longRoad g n).shift -
        (copyWalk π (longRoad g n)
          (mergeWorld (gaugeWindow g n (longRoad g n) i) (completionWorld π L .primary x) y)).val.2
              u
          •
          copyDirection g (longRoad g n))‖ ≤ (g.s : ℝ) / 1000) (j : ℕ) :
    copyForward π (longRoad g n)
        (mergeWorld (gaugeWindow g n (longRoad g n) i) (completionWorld π L .primary x) y) i j =
      copyForward π (longRoad g n)
        (mergeWorld (gaugeWindow g n (longRoad g n) i) (completionWorld π L (.offer m c) x) y) i j
        := by
  refine copyForward_eq_of_walk_eq π _ _ _ (copyWalk_merge_eq π L hL hKs m c x he hi1 hi2 y) ?_ i j
  intro k
  exact merge_weight_eq π L hL hKs m c x he hi1 hi2 y
    (Or.inl (edge_mem_strip_of_tracking g n _ _ htrack k))

end AhlbergHoffman.Strict.Improvement.LongRoadGaugeAgreeAux
