/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LongRoadGaugeAgreeAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LongRoadExcessAgreeAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CompletionWorldLawAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTracking
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CenteredCondCongrAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MergeWorldMeasurePreserving

/-!
# Helpers for `longRoad_gauge_agree`: the own gauge of `G` near the ends

Source: Part V, Section 9.3 ("For the gauges this follows by using the same product integral in
(found:eq-gauge-formula) and then (found:eq-interpolation)").

* `merge_tracking_ae`: for almost every world `x` the walk of a prepared copy in `mergeWorld I x y`
tracks its line for
  almost every `y` (`copyWalk_tracking` transported by `mergeWorld_measurePreserving`).
* `markedGauge_agree_of_tracking`: for a completion world `x` of the primary completion whose merges
track, the marked
  gauge of `G` at a level within three of an end is the same in the primary and the alternative
  completion (the two
  product integrals have the same integrand almost everywhere, `LongRoadGaugeAgreeAuxBasic`).
* `markedGauge_agree_ae`: the same for almost every master world, all levels within three of the end
at once.
* `gaugeAt_agree`: the interpolation (found:eq-interpolation) at an occurrence within two nominal
units of the end,
  from the marked gauges, the clock and the cut shift of `WindowAgree` and the forward excess
  agreement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open AhlbergHoffman.Strict.R415.P1
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal
open AhlbergHoffman.Strict.Improvement.LongRoadWalkAgreeAux
open AhlbergHoffman.Strict.Improvement.LongRoadExcessAgreeAux
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.LongRoadGaugeAgreeAux

variable {μ : PlaneNorm} {f : FlatFace μ}
variable {P : Measure Config} [IsProbabilityMeasure P]

/-! ### The merged worlds track almost surely -/

/-- For almost every world `x`, the walk of a prepared copy in the merge of `x` with an independent
world `y` along
a region tracks its nominal line, for almost every `y`. -/
theorem merge_tracking_ae
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n)
    (c : RoadCopy (Bool × ℤ)) (I : Set Plane) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)), ∀ u : ℝ,
      ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π c (mergeWorld I x y)) u -
        (1 / (n : ℝ)) • toPlane c.shift - (copyWalk π c (mergeWorld I x y)).val.2 u •
          copyDirection g c)‖ ≤ (g.s : ℝ) / 1000 := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have := isProbabilityMeasure_worldLaw P π.U (Bool × ℤ)
  have h := copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π c
  exact Measure.ae_ae_of_ae_prod
    ((mergeWorld_measurePreserving P F hPF π.U (Λ := Bool × ℤ) I).quasiMeasurePreserving.ae h)

/-! ### The marked gauge of `G` near an end -/

/-- The marked gauge of `G` at a level within three of an end is the same in the primary and in an
alternative
completion: the two product integrals over the inputs outside the window have the same integrand
  almost everywhere. -/
theorem markedGauge_agree_of_tracking {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (L : ℕ)
    (hL : 43 ≤ L) (hKs : 4 * latticeConstant g ≤ (g.s : ℝ) * n) (m : ℤ) (c : Fin 4)
    (x : World π.U BlockLabel) {e : ℤ} (he : e = (pairEnds L m c).1 ∨ e = (pairEnds L m c).2) {i :
    ℤ}
    (hi1 : e - 3 ≤ i) (hi2 : i ≤ e + 3)
    (hgood : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)), ∀ u : ℝ,
        ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π (longRoad g n)
          (mergeWorld (gaugeWindow g n (longRoad g n) i) (completionWorld π L .primary x) y)) u -
          (1 / (n : ℝ)) • toPlane (longRoad g n).shift -
          (copyWalk π (longRoad g n)
            (mergeWorld (gaugeWindow g n (longRoad g n) i) (completionWorld π L .primary x)
                y)).val.2
            u •
            copyDirection g (longRoad g n))‖ ≤ (g.s : ℝ) / 1000) :
    markedGauge π (longRoad g n) (completionWorld π L (.offer m c) x) i =
      markedGauge π (longRoad g n) (completionWorld π L .primary x) i := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  unfold markedGauge
  congr 1
  unfold centeredCond condMean
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hgood] with y hy
  exact (copyForward_merge_eq π L hL hKs m c x he hi1 hi2 y hy 100).symm

/-- For almost every master world, the marked gauge of `G` at every level within three of an end is
the same in the
primary and in the alternative completion. -/
theorem markedGauge_agree_ae
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (L : ℕ)
    (hL : 43 ≤ L) (hKs : 4 * latticeConstant g ≤ (g.s : ℝ) * n) (m : ℤ) (c : Fin 4) {e : ℤ}
    (he : e = (pairEnds L m c).1 ∨ e = (pairEnds L m c).2) :
    letI := worldMeasurableSpace π.U BlockLabel
    ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ i : ℤ, e - 3 ≤ i → i ≤ e + 3 →
      markedGauge π (longRoad g n) (completionWorld π L (.offer m c) x) i =
        markedGauge π (longRoad g n) (completionWorld π L .primary x) i := by
  let := worldMeasurableSpace π.U BlockLabel
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hgrid : ∀ᵐ x' ∂(worldLaw P π.U (Bool × ℤ)), ∀ i : ℤ, ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)),
      ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π (longRoad g n)
          (mergeWorld (gaugeWindow g n (longRoad g n) i) x' y)) u -
          (1 / (n : ℝ)) • toPlane (longRoad g n).shift -
          (copyWalk π (longRoad g n) (mergeWorld (gaugeWindow g n (longRoad g n) i) x' y)).val.2 u •
            copyDirection g (longRoad g n))‖ ≤ (g.s : ℝ) / 1000 := by
    rw [ae_all_iff]
    exact fun i => merge_tracking_ae F hPF p hp hMoment hAtom hμ g n π (longRoad g n)
      (gaugeWindow g n (longRoad g n) i)
  have hcomp := CompletionWorldLawAux.completion_law hPF π L .primary
  filter_upwards [hcomp.quasiMeasurePreserving.ae hgrid] with x hx i hi1 hi2
  exact markedGauge_agree_of_tracking π L hL hKs m c x he hi1 hi2 (hx i)

/-! ### The interpolated gauge of `G` near an end -/

/-- The interpolated gauge unfolded. -/
theorem gaugeAt_eq {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) {Λ : Type} (c : RoadCopy Λ)
    (x : World π.U Λ) (u : ℝ) :
    gaugeAt π c x u =
      markedGauge π c x ⌊(copyWalk π c x).val.2 u⌋ +
        forwardExcess f.h n x.1 (copyWalk π c x) (copyCut π c x ⌊(copyWalk π c x).val.2 u⌋) u -
        ((copyWalk π c x).val.2 u - ⌊(copyWalk π c x).val.2 u⌋) *
          periodSlope π c x ⌊(copyWalk π c x).val.2 u⌋ := rfl

/-- The interpolated gauge of `G` at an occurrence within two nominal units of the end `e` agrees in
the primary and
an alternative completion up to the shift `longShift`, for a world whose primary walk of `G` tracks
  its line and whose
marked gauges at the levels within three of the end agree. -/
theorem gaugeAt_agree {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (L : ℕ) (hL : 43 ≤ L)
    (hK : latticeConstant g ≤ n) (hKs : 4 * latticeConstant g ≤ (g.s : ℝ) * n) (m : ℤ) (c : Fin 4)
    (x : World π.U BlockLabel) {e : ℤ} (he : e = (pairEnds L m c).1 ∨ e = (pairEnds L m c).2)
    (htrack : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) •
      walkPoint (copyWalk π (longRoad g n) (completionWorld π L .primary x)) u -
        (1 / (n : ℝ)) • toPlane (longRoad g n).shift -
        (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 u •
          copyDirection g (longRoad g n))‖ ≤ (g.s : ℝ) / 1000)
    (hM : ∀ i : ℤ, e - 3 ≤ i → i ≤ e + 3 →
      markedGauge π (longRoad g n) (completionWorld π L (.offer m c) x) i =
        markedGauge π (longRoad g n) (completionWorld π L .primary x) i)
    (u : ℝ)
    (hu1 : (e : ℝ) - 2 ≤ (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 u)
    (hu2 : (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 u ≤ (e : ℝ) + 2) :
    gaugeAt π (longRoad g n) (completionWorld π L (.offer m c) x) (u + longShift π L (.offer m c) e
    x) =
      gaugeAt π (longRoad g n) (completionWorld π L .primary x) u := by
  have hL17 : 17 ≤ L := by omega
  have hAB : (e : ℝ) - 2 < (e : ℝ) + 2 := by linarith
  obtain ⟨hu, hω⟩ := long_inputs_agree π L hL17 hKs m c x he
  have hrec := copyWalk_record_eq_of_agree hK π (longRoad g n) hAB.le
    (completionWorld π L .primary x) (completionWorld π L (.offer m c) x) hu hω
  obtain ⟨κ, hκ⟩ := windowAgree_of_record_eq hAB hrec
    (fun j hj => long_weights_agree π L hL17 hK m c x he htrack hj)
  have hshift : longShift π L (.offer m c) e x = κ := by
    have h := hκ.cutParameter_eq (t := (e : ℝ) - 1) ⟨by linarith, by linarith⟩
    unfold longShift copyCut
    rw [h]; ring
  rw [hshift]
  set wP := copyWalk π (longRoad g n) (completionWorld π L .primary x) with hwP
  set wO := copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x) with hwO
  set t := wP.val.2 u with ht
  have hl : cutParameter wP ((e : ℝ) - 2) ≤ u := (cutParameter_le_iff _ _ _).mpr hu1
  have hr : u ≤ lastParameter wP ((e : ℝ) + 2) := (le_lastParameter_iff _ _ _).mpr hu2
  have hclock : wO.val.2 (u + κ) = t := hκ.clock u ⟨hl, hr⟩
  -- the level
  have hi1 : e - 2 ≤ ⌊t⌋ := Int.le_floor.mpr (by push_cast; exact hu1)
  have hi2 : ⌊t⌋ ≤ e + 2 := by
    have : ((⌊t⌋ : ℤ) : ℝ) ≤ (e : ℝ) + 2 := (Int.floor_le t).trans hu2
    exact_mod_cast this
  set i := ⌊t⌋ with hi
  have hir1 : (e : ℝ) - 2 ≤ i := by exact_mod_cast hi1
  have hir2 : (i : ℝ) ≤ (e : ℝ) + 2 := by exact_mod_cast hi2
  have hit : (i : ℝ) ≤ t := Int.floor_le t
  have hcut : copyCut π (longRoad g n) (completionWorld π L (.offer m c) x) i =
      copyCut π (longRoad g n) (completionWorld π L .primary x) i + κ := by
    unfold copyCut
    exact hκ.cutParameter_eq ⟨hir1, hir2⟩
  have hmg : markedGauge π (longRoad g n) (completionWorld π L (.offer m c) x) i =
      markedGauge π (longRoad g n) (completionWorld π L .primary x) i := hM i (by omega) (by omega)
  have hcutP : cutParameter wP i ≤ u := (cutParameter_le_iff _ _ _).mpr hit
  have hex : forwardExcess f.h n (completionWorld π L (.offer m c) x).1 wO
      (copyCut π (longRoad g n) (completionWorld π L (.offer m c) x) i) (u + κ) =
      forwardExcess f.h n (completionWorld π L .primary x).1 wP
        (copyCut π (longRoad g n) (completionWorld π L .primary x) i) u := by
    rw [hcut]
    exact forwardExcess_eq_of_le hκ f.h n (cutParameter_mono wP hir1) hcutP hr
  have hslope : (t - i) * periodSlope π (longRoad g n) (completionWorld π L (.offer m c) x) i =
      (t - i) * periodSlope π (longRoad g n) (completionWorld π L .primary x) i := by
    rcases hit.eq_or_lt with heq | hlt
    · rw [← heq]; simp
    · congr 1
      have hi3 : i + 1 ≤ e + 2 := by
        have : (i : ℝ) < (e : ℝ) + 2 := hlt.trans_le hu2
        have : i < e + 2 := by exact_mod_cast this
        omega
      have hir3 : (i : ℝ) + 1 ≤ (e : ℝ) + 2 := by exact_mod_cast hi3
      have hcut1 : copyCut π (longRoad g n) (completionWorld π L (.offer m c) x) ((i : ℝ) + 1) =
          copyCut π (longRoad g n) (completionWorld π L .primary x) ((i : ℝ) + 1) + κ := by
        unfold copyCut
        exact hκ.cutParameter_eq ⟨by linarith, hir3⟩
      have hcf : copyForward π (longRoad g n) (completionWorld π L (.offer m c) x) i 1 =
          copyForward π (longRoad g n) (completionWorld π L .primary x) i 1 := by
        unfold copyForward
        rw [Nat.cast_one, hcut, hcut1]
        exact forwardExcess_eq_of_le hκ f.h n (cutParameter_mono wP hir1)
          (cutParameter_mono wP (by linarith)) (cutParameter_le_lastParameter wP hir3)
      unfold periodSlope
      rw [hcf, hmg, hM (i + 1) (by omega) (by omega)]
  rw [gaugeAt_eq, gaugeAt_eq, hclock]
  simp only [← hwO, ← hwP, ← ht, ← hi] at *
  rw [hmg, hex, hslope]

end AhlbergHoffman.Strict.Improvement.LongRoadGaugeAgreeAux
