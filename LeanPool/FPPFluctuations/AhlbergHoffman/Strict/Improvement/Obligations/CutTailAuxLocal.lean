/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutTailAuxMix
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrepareLawAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MergeWorldMeasurePreservingAux

/-!
# The cut control of a road reads only the road's own inputs, almost surely (helpers for `cutTail`)

A road copy `c` reads the physical weights of its strip and all the inputs of its label
(`copyWalk`); the costs it pays
are physical, but almost surely every edge it traverses lies in the strip (`prepare_tracking`).  So
on a
full-measure set of worlds `w` every quantity entering `cutControl` is unchanged when `w` is
replaced by a world
`w'` agreeing with `w` on the strip and on the label (`Agree`).  The conditional means (`wallBound`,
`markedGauge`)
integrate over merged worlds, which are again good almost surely.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.CutTailAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- The strip of a road copy. -/
noncomputable def copyStrip (g : RoadGeometry f) (n : ℕ+) (c : RoadCopy Λ) : Set Edge :=
  stripEdges g n (copyDirection g c) c.shift

/-- Two worlds agree on the inputs read by the copy: the physical weights of its strip and the
inputs of its
label. -/
def Agree (π : RoadPair P g n) (c : RoadCopy Λ) (w w' : World π.U Λ) : Prop :=
  (∀ e ∈ copyStrip g n c, w.1 e = w'.1 e) ∧ w.2 c.label = w'.2 c.label

/-- Every edge occurrence of the walk of the copy lies in its strip (`prepare_tracking`). -/
def OccIn (π : RoadPair P g n) (c : RoadCopy Λ) (w : World π.U Λ) : Prop :=
  ∀ i : ℤ, (⟨s((copyWalk π c w).val.1 i, (copyWalk π c w).val.1 (i + 1)),
      (copyWalk π c w).property.1 i⟩ :
  Edge) ∈
    copyStrip g n c

theorem mixConfig_congr_left {E : Set Edge} {ω ω' : Config} (h : ∀ e ∈ E, ω e = ω' e) (η : Config) :
    mixConfig E ω η = mixConfig E ω' η := by
  funext e
  by_cases he : e ∈ E
  · rw [mixConfig_of_mem he, mixConfig_of_mem he, h e he]
  · rw [mixConfig_of_not_mem he, mixConfig_of_not_mem he]

section Pointwise

variable {π : RoadPair P g n} {c : RoadCopy Λ} {w w' : World π.U Λ}

theorem copyWalk_eq_of_agree (hag : Agree π c w w') : copyWalk π c w' = copyWalk π c w := by
  have h1 := mixConfig_congr_left (E := stripEdges g n (copyDirection g c) c.shift) hag.1 (w.2
  c.label).2
  unfold copyWalk
  dsimp only
  rw [← hag.2, ← h1]

theorem fractionalOccurrenceCost_eq (hocc : OccIn π c w) (hag : Agree π c w w') (a b : ℝ) :
    fractionalOccurrenceCost w'.1 (copyWalk π c w) a b = fractionalOccurrenceCost w.1 (copyWalk π c
    w) a b := by
  unfold fractionalOccurrenceCost
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hag.1 _ (hocc k)]

theorem forwardExcess_eq (hocc : OccIn π c w) (hag : Agree π c w w') (a b : ℝ) :
    forwardExcess f.h n w'.1 (copyWalk π c w) a b = forwardExcess f.h n w.1 (copyWalk π c w) a b :=
    by
  unfold forwardExcess
  rw [fractionalOccurrenceCost_eq hocc hag]

theorem signedExcess_eq (hocc : OccIn π c w) (hag : Agree π c w w') (a b : ℝ) :
    signedExcess f.h n w'.1 (copyWalk π c w) a b = signedExcess f.h n w.1 (copyWalk π c w) a b := by
  unfold signedExcess
  simp only [forwardExcess_eq hocc hag]

theorem copyCut_eq (hag : Agree π c w w') (t : ℝ) : copyCut π c w' t = copyCut π c w t := by
  unfold copyCut
  rw [copyWalk_eq_of_agree hag]

theorem copyForward_eq (hocc : OccIn π c w) (hag : Agree π c w w') (i : ℤ) (j : ℕ) :
    copyForward π c w' i j = copyForward π c w i j := by
  unfold copyForward
  rw [copyWalk_eq_of_agree hag, forwardExcess_eq hocc hag, copyCut_eq hag, copyCut_eq hag]

theorem agree_mergeWorld (I : Set Plane) (hag : Agree π c w w') (y : World π.U Λ) :
    Agree π c (mergeWorld I w y) (mergeWorld I w' y) := by
  refine ⟨fun e he => ?_, ?_⟩
  · simp only [mergeWorld]
    split_ifs
    · exact hag.1 e he
    · rfl
  · simp only [mergeWorld, hag.2]

end Pointwise

variable (P) in
/-- Merging two independent worlds along any region has the world law
(`mergeWorld_measurePreserving`).
-/
def MergePres (π : RoadPair P g n) (Λ : Type) : Prop :=
  letI := worldMeasurableSpace π.U Λ
  ∀ I : Set Plane, MeasurePreserving (fun z : World π.U Λ × World π.U Λ => mergeWorld I z.1 z.2)
    ((worldLaw P π.U Λ).prod (worldLaw P π.U Λ)) (worldLaw P π.U Λ)

theorem mergePres {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (π : RoadPair
P g n)
    (Λ : Type) : MergePres P π Λ :=
  fun I => mergeWorld_measurePreserving_core P F hPF π.U I

/-- The worlds at which the walk of `c` and, for every level, the walks of almost all worlds merged
with it along the
gauge window are in the strip. -/
def GoodW (P : Measure Config) [IsProbabilityMeasure P] (π : RoadPair P g n) (c : RoadCopy Λ)
    (w : World π.U Λ) : Prop :=
  OccIn π c w ∧ ∀ i : ℤ, ∀ᵐ y ∂(worldLaw P π.U Λ), OccIn π c (mergeWorld (gaugeWindow g n c i) w y)

/-- The worlds that are good, and all of whose merges along an observation region are almost surely
good.
-/
def GoodTot (P : Measure Config) [IsProbabilityMeasure P] (π : RoadPair P g n) (c : RoadCopy Λ)
    (rObs : ℕ) (w : World π.U Λ) : Prop :=
  GoodW P π c w ∧ ∀ z : ℤ × ℤ, ∀ᵐ y ∂(worldLaw P π.U Λ),
    GoodW P π c (mergeWorld (observationRegion g n rObs z) w y)

section Pointwise2

variable {π : RoadPair P g n} {c : RoadCopy Λ} {w w' : World π.U Λ}

theorem markedGauge_eq (hGW : GoodW P π c w) (hag : Agree π c w w') (i : ℤ) :
    markedGauge π c w' i = markedGauge π c w i := by
  let := worldMeasurableSpace π.U Λ
  have hint : ∫ y, copyForward π c (mergeWorld (gaugeWindow g n c i) w' y) i 100 ∂(worldLaw P π.U Λ)
  =
      ∫ y, copyForward π c (mergeWorld (gaugeWindow g n c i) w y) i 100 ∂(worldLaw P π.U Λ) :=
    integral_congr_ae ((hGW.2 i).mono fun y hy =>
      copyForward_eq hy (agree_mergeWorld _ hag y) i 100)
  simp only [markedGauge, centeredCond, condMean]
  rw [hint]

theorem periodSlope_eq (hGW : GoodW P π c w) (hag : Agree π c w w') (i : ℤ) :
    periodSlope π c w' i = periodSlope π c w i := by
  unfold periodSlope
  rw [copyForward_eq hGW.1 hag, markedGauge_eq hGW hag, markedGauge_eq hGW hag]

theorem gaugeAt_eq (hGW : GoodW P π c w) (hag : Agree π c w w') (u : ℝ) :
    gaugeAt π c w' u = gaugeAt π c w u := by
  unfold gaugeAt
  simp only [copyWalk_eq_of_agree hag, markedGauge_eq hGW hag, copyCut_eq hag,
    forwardExcess_eq hGW.1 hag, periodSlope_eq hGW hag]

end Pointwise2

theorem gridRoad_label (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (ℓ : Bool × ℤ) :
    (gridRoad g n φ ℓ).label = ℓ := by
  unfold gridRoad
  split_ifs <;> rfl

theorem wallBound_eq {π : RoadPair P g n} {S rObs : ℕ} {z : ℤ × ℤ} {ℓ : Bool × ℤ}
    {w w' : World π.U (Bool × ℤ)} (hGT : GoodTot P π (gridRoad g n 0 ℓ) rObs w)
    (hag : Agree π (gridRoad g n 0 ℓ) w w') :
    wallBound π S rObs z ℓ w' = wallBound π S rObs z ℓ w := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hint : ∫ y, (∑ j ∈ Finset.Icc (longitudinal ℓ.1 z - ((S / 2 : ℕ) : ℤ) - 4)
        (longitudinal ℓ.1 z + ((S / 2 : ℕ) : ℤ) + 4),
        |periodSlope π (gridRoad g n 0 ℓ) (mergeWorld (observationRegion g n rObs z) w' y) j|)
        ∂(worldLaw P π.U (Bool × ℤ)) =
      ∫ y, (∑ j ∈ Finset.Icc (longitudinal ℓ.1 z - ((S / 2 : ℕ) : ℤ) - 4)
        (longitudinal ℓ.1 z + ((S / 2 : ℕ) : ℤ) + 4),
        |periodSlope π (gridRoad g n 0 ℓ) (mergeWorld (observationRegion g n rObs z) w y) j|)
        ∂(worldLaw P π.U (Bool × ℤ)) :=
    integral_congr_ae ((hGT.2 z).mono fun y hy => by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [periodSlope_eq hy (agree_mergeWorld _ hag y) j])
  simp only [wallBound, condMean]
  rw [hint]

theorem cutControl_eq {π : RoadPair P g n} {S rObs K H : ℕ} {aₙ : ℝ} {b : ℤ × ℤ} {ℓ : Bool × ℤ}
    {w w' : World π.U (Bool × ℤ)} (hGT : GoodTot P π (gridRoad g n 0 ℓ) rObs w)
    (hag : Agree π (gridRoad g n 0 ℓ) w w') :
    cutControl π S rObs K H aₙ b ℓ w' = cutControl π S rObs K H aₙ b ℓ w := by
  unfold cutControl occurrenceWindow
  simp only [copyWalk_eq_of_agree hag, wallBound_eq hGT hag, gaugeAt_eq hGT.1 hag,
    signedExcess_eq hGT.1.1 hag]

theorem agree_mixLab {π : RoadPair P g n} (c : RoadCopy (Bool × ℤ)) (x y : World π.U (Bool × ℤ)) :
    Agree π c x (mixLab (copyStrip g n c) c.label x y) := by
  refine ⟨fun e he => ?_, ?_⟩
  · simp [mixLab, mixConfig, he]
  · simp [mixLab]

section Ae

variable {π : RoadPair P g n} {c : RoadCopy Λ}

theorem ae_ae_merge (hmp : MergePres P π Λ) (I : Set Plane)
    {Q : World π.U Λ → Prop} (hQ : ∀ᵐ w ∂(worldLaw P π.U Λ), Q w) :
    ∀ᵐ w ∂(worldLaw P π.U Λ), ∀ᵐ y ∂(worldLaw P π.U Λ), Q (mergeWorld I w y) :=
  by
  let := worldMeasurableSpace π.U Λ
  have := WorldLawIndep.isProbabilityMeasure_worldLaw P π.U Λ
  exact Measure.ae_ae_of_ae_prod ((hmp I).quasiMeasurePreserving.ae hQ)

theorem ae_goodW (hmp : MergePres P π Λ)
    (hocc : ∀ᵐ w ∂(worldLaw P π.U Λ), OccIn π c w) :
    ∀ᵐ w ∂(worldLaw P π.U Λ), GoodW P π c w := by
  filter_upwards [hocc, ae_all_iff.2 fun i : ℤ => ae_ae_merge hmp (gaugeWindow g n c i) hocc]
    with w h1 h2 using ⟨h1, h2⟩

theorem ae_goodTot (hmp : MergePres P π Λ)
    (hocc : ∀ᵐ w ∂(worldLaw P π.U Λ), OccIn π c w) (rObs : ℕ) :
    ∀ᵐ w ∂(worldLaw P π.U Λ), GoodTot P π c rObs w := by
  have hGW := ae_goodW hmp hocc
  filter_upwards [hGW, ae_all_iff.2 fun z : ℤ × ℤ =>
    ae_ae_merge hmp (observationRegion g n rObs z) hGW] with w h1 h2 using ⟨h1, h2⟩

end Ae

end AhlbergHoffman.Strict.Improvement.CutTailAux
