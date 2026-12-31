/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PriceDifferenceSmallAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MergeWorldMeasurePreservingAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawIndepDisjointAux

/-!
# Helpers for `priceDifference_small`: the roads do not read a set of edges that their strips miss

Let `E` be a set of edges that misses the strip of a prepared road copy `c`. Then the walk of `c`
does not depend on the
physical weights of the edges of `E` (`copyWalk_agree`), and, if the walk of `c` is tracked (every
edge occurrence lies in
its strip) in the world and in the worlds merged with an independent world along the gauge windows,
then neither do
its forward excesses, marked gauges, interpolated gauges and corrected costs
(`correctedCost_agree`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.PriceDifferenceSmallAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- `w'` has the same inputs as `w` except for the physical weights of the edges in `E`. -/
def AgreeOff (E : Set Edge) {U : PrivateField} (w' w : World U Λ) : Prop :=
  w'.2 = w.2 ∧ ∀ e, e ∉ E → w'.1 e = w.1 e

theorem AgreeOff.symm {E : Set Edge} {U : PrivateField} {w' w : World U Λ} (h : AgreeOff E w' w) :
    AgreeOff E w w' :=
  ⟨h.1.symm, fun e he => (h.2 e he).symm⟩

theorem AgreeOff.merge {E : Set Edge} {U : PrivateField} {w' w : World U Λ} (h : AgreeOff E w' w)
    (I : Set Plane) (y : World U Λ) : AgreeOff E (mergeWorld I w' y) (mergeWorld I w y) := by
  refine ⟨?_, fun e he => ?_⟩
  · unfold mergeWorld
    simp only [h.1]
  · unfold mergeWorld
    by_cases hm : edgeMidpoint e ∈ I
    · simp only [hm, ite_true]
      exact h.2 e he
    · simp [hm]

theorem agreeOff_updWorld {ι : Type} (emb : ι → Edge) {U : PrivateField} (w : World U Λ) (τ : ι →
  ℝ≥0) :
    AgreeOff (Set.range emb) (updWorld emb w τ) w :=
  ⟨rfl, fun _ he => updWorld_of_notMem w τ he⟩

theorem agreeOff_setW {ι : Type} [DecidableEq ι] (emb : ι → Edge) {U : PrivateField} (w : World U
  Λ) (i : ι)
    (u : ℝ≥0) : AgreeOff (Set.range emb) (setW emb w i u) w :=
  agreeOff_updWorld emb w _

/-- The edges of `E` all miss the strip of the road copy `c`. -/
def StripDisj (g : RoadGeometry f) (n : ℕ+) (E : Set Edge) (c : RoadCopy Λ) : Prop :=
  ∀ e ∈ E, e ∉ stripEdges g n (copyDirection g c) c.shift

theorem mixConfig_of_mem' {E : Set Edge} {ω ω' : Config} {e : Edge} (h : e ∈ E) :
    mixConfig E ω ω' e = ω e := by
  simp [mixConfig, h]

theorem mixConfig_of_notMem' {E : Set Edge} {ω ω' : Config} {e : Edge} (h : e ∉ E) :
    mixConfig E ω ω' e = ω' e := by
  simp [mixConfig, h]

/-- The walk of a prepared copy does not depend on the weights of the edges that miss its strip. -/
theorem copyWalk_agree (π : RoadPair P g n) (c : RoadCopy Λ) {E : Set Edge} (hc : StripDisj g n E c)
    {w' w : World π.U Λ} (h : AgreeOff E w' w) : copyWalk π c w' = copyWalk π c w := by
  have h1 : mixConfig (stripEdges g n (copyDirection g c) c.shift) w'.1 (w'.2 c.label).2 =
      mixConfig (stripEdges g n (copyDirection g c) c.shift) w.1 (w.2 c.label).2 := by
    funext e
    by_cases he : e ∈ stripEdges g n (copyDirection g c) c.shift
    · rw [mixConfig_of_mem' he, mixConfig_of_mem' he]
      exact h.2 e (fun hE => hc e hE he)
    · rw [mixConfig_of_notMem' he, mixConfig_of_notMem' he, h.1]
  have h2 : (w'.2 c.label).1 = (w.2 c.label).1 := by rw [h.1]
  unfold copyWalk
  simp only [h1, h2]

theorem copyCut_agree (π : RoadPair P g n) (c : RoadCopy Λ) {E : Set Edge} (hc : StripDisj g n E c)
    {w' w : World π.U Λ} (h : AgreeOff E w' w) (t : ℝ) : copyCut π c w' t = copyCut π c w t := by
  unfold copyCut
  rw [copyWalk_agree π c hc h]

/-- Every edge occurrence of the walk of `c` lies in the strip of `c`. -/
def Track (π : RoadPair P g n) (c : RoadCopy Λ) (w : World π.U Λ) : Prop :=
  ∀ i : ℤ, (⟨s((copyWalk π c w).val.1 i, (copyWalk π c w).val.1 (i + 1)),
      (copyWalk π c w).property.1 i⟩ :
    Edge) ∈
    stripEdges g n (copyDirection g c) c.shift

theorem Track.congr (π : RoadPair P g n) (c : RoadCopy Λ) {w' w : World π.U Λ}
    (h : copyWalk π c w' = copyWalk π c w) : Track π c w' ↔ Track π c w := by
  simp only [Track, h]

theorem forwardExcess_agree (π : RoadPair P g n) (c : RoadCopy Λ) {E : Set Edge} (hc : StripDisj g
  n E c)
    {w' w : World π.U Λ} (h : AgreeOff E w' w) (htr : Track π c w) (a b : ℝ) :
    forwardExcess f.h n w'.1 (copyWalk π c w) a b = forwardExcess f.h n w.1 (copyWalk π c w) a b :=
      by
  have hs : fractionalOccurrenceCost w'.1 (copyWalk π c w) a b =
      fractionalOccurrenceCost w.1 (copyWalk π c w) a b := by
    unfold fractionalOccurrenceCost
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h.2 _ (fun hE => hc _ hE (htr k))]
  unfold forwardExcess
  rw [hs]

theorem signedExcess_agree (π : RoadPair P g n) (c : RoadCopy Λ) {E : Set Edge} (hc : StripDisj g n
  E c)
    {w' w : World π.U Λ} (h : AgreeOff E w' w) (htr : Track π c w) (a b : ℝ) :
    signedExcess f.h n w'.1 (copyWalk π c w) a b = signedExcess f.h n w.1 (copyWalk π c w) a b := by
  unfold signedExcess
  rw [forwardExcess_agree π c hc h htr, forwardExcess_agree π c hc h htr]

theorem copyForward_agree (π : RoadPair P g n) (c : RoadCopy Λ) {E : Set Edge} (hc : StripDisj g n
  E c)
    {w' w : World π.U Λ} (h : AgreeOff E w' w) (htr : Track π c w) (i : ℤ) (j : ℕ) :
    copyForward π c w' i j = copyForward π c w i j := by
  have hw := copyWalk_agree π c hc h
  unfold copyForward
  simp only [copyCut_agree π c hc h, hw]
  exact forwardExcess_agree π c hc h htr _ _

/-- The data making the gauges of the road copy `c` independent of the weights of the edges in `E`:
`E` misses the
strip of `c`, and the walk of `c` is tracked in `w` and in the merges of `w` with an independent
  world along the
gauge windows. -/
structure RoadOK (π : RoadPair P g n) (E : Set Edge) (c : RoadCopy Λ) (w : World π.U Λ) : Prop where
  disj : StripDisj g n E c
  track : Track π c w
  merge : letI := worldMeasurableSpace π.U Λ
    ∀ i : ℤ, ∀ᵐ y ∂(worldLaw P π.U Λ), Track π c (mergeWorld (gaugeWindow g n c i) w y)

theorem RoadOK.agree {π : RoadPair P g n} {E : Set Edge} {c : RoadCopy Λ} {w' w : World π.U Λ}
    (hok : RoadOK π E c w) (h : AgreeOff E w' w) : RoadOK π E c w' := by
  refine ⟨hok.disj, ?_, fun i => ?_⟩
  · exact (Track.congr π c (copyWalk_agree π c hok.disj h)).mpr hok.track
  · filter_upwards [hok.merge i] with y hy
    exact (Track.congr π c (copyWalk_agree π c hok.disj (h.merge _ y))).mpr hy

theorem markedGauge_agree (π : RoadPair P g n) (c : RoadCopy Λ) {E : Set Edge} {w' w : World π.U Λ}
    (hok : RoadOK π E c w) (h : AgreeOff E w' w) (i : ℤ) : markedGauge π c w' i = markedGauge π c w
    i := by
  let := worldMeasurableSpace π.U Λ
  unfold markedGauge
  congr 1
  unfold centeredCond condMean
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hok.merge i] with y hy
  exact copyForward_agree π c hok.disj (h.merge _ y) hy i 100

theorem periodSlope_agree (π : RoadPair P g n) (c : RoadCopy Λ) {E : Set Edge} {w' w : World π.U Λ}
    (hok : RoadOK π E c w) (h : AgreeOff E w' w) (i : ℤ) : periodSlope π c w' i = periodSlope π c w
    i := by
  unfold periodSlope
  rw [copyForward_agree π c hok.disj h hok.track, markedGauge_agree π c hok h, markedGauge_agree π c
  hok h]

theorem gaugeAt_agree (π : RoadPair P g n) (c : RoadCopy Λ) {E : Set Edge} {w' w : World π.U Λ}
    (hok : RoadOK π E c w) (h : AgreeOff E w' w) (u : ℝ) : gaugeAt π c w' u = gaugeAt π c w u := by
  have hw := copyWalk_agree π c hok.disj h
  simp only [gaugeAt, hw, copyCut_agree π c hok.disj h, forwardExcess_agree π c hok.disj h
  hok.track,
    markedGauge_agree π c hok h, periodSlope_agree π c hok h]

theorem correctedCost_agree (π : RoadPair P g n) (c : RoadCopy Λ) {E : Set Edge} {w' w : World π.U
Λ}
    (hok : RoadOK π E c w) (h : AgreeOff E w' w) (u u' : ℝ) :
    correctedCost π c w' u u' = correctedCost π c w u u' := by
  unfold correctedCost
  rw [copyWalk_agree π c hok.disj h, signedExcess_agree π c hok.disj h hok.track,
    gaugeAt_agree π c hok h, gaugeAt_agree π c hok h]

theorem wallCenter_agree (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) {E : Set Edge} {w' w : World π.U
(Bool × ℤ)}
    (hc : StripDisj g n E (gridRoad g n φ (true, j))) (h : AgreeOff E w' w) :
    wallCenter π φ j k w' = wallCenter π φ j k w := by
  unfold wallCenter
  exact copyCut_agree π _ hc h _

theorem crossingVertex_agree (π : RoadPair P g n) (cA cB : RoadCopy Λ) (o : Plane) {E : Set Edge}
    (hA : StripDisj g n E cA) (hB : StripDisj g n E cB) {w' w : World π.U Λ} (h : AgreeOff E w' w) :
    crossingVertex π cA cB o w' = crossingVertex π cA cB o w := by
  unfold crossingVertex
  rw [copyWalk_agree π cA hA h, copyWalk_agree π cB hB h]

/-! ### Almost sure tracking, also after merging -/

theorem ae_roadOK (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (π : RoadPair
P g n)
    (E : Set Edge) (c : RoadCopy Λ) (hc : StripDisj g n E c)
    (htr : letI := worldMeasurableSpace π.U Λ; ∀ᵐ x ∂(worldLaw P π.U Λ), Track π c x) :
    letI := worldMeasurableSpace π.U Λ
    ∀ᵐ x ∂(worldLaw P π.U Λ), RoadOK π E c x := by
  let := worldMeasurableSpace π.U Λ
  have := WorldLawIndep.isProbabilityMeasure_worldLaw P π.U Λ
  have hmerge : ∀ i : ℤ, ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ᵐ y ∂(worldLaw P π.U Λ),
      Track π c (mergeWorld (gaugeWindow g n c i) x y) := fun i =>
    Measure.ae_ae_of_ae_prod
      ((mergeWorld_measurePreserving_core P F hPF π.U (Λ := Λ) (gaugeWindow g n c
      i)).quasiMeasurePreserving.ae htr)
  filter_upwards [htr, ae_all_iff.mpr hmerge] with x hx hxm
  exact ⟨hc, hx, hxm⟩

end AhlbergHoffman.Strict.Improvement.PriceDifferenceSmallAux
