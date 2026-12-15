/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import LeanPool.C187.C187PhysicalCutoffWeakBridge
public import LeanPool.C187.C187LongitudinalWedges
public import Mathlib.MeasureTheory.Group.Prod

/-! # Additive physical form split -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators

namespace C187.PassB

noncomputable section

/-- Every distinct physical pair difference pulls planar null sets back to
configuration-space null sets. -/
theorem quasiMeasurePreserving_planarPairDifference {L : ℕ} {p q : Fin L} (hpq : p ≠ q) :
    QuasiMeasurePreserving (fun z : KatoConfiguration L => z p - z q)
      volume (volume : Measure KatoPlane) := by
  cases L with
  | zero => exact Fin.elim0 p
  | succ L =>
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hpq.symm
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L+1) => KatoPlane) p
    have he : MeasurePreserving e := volume_preserving_piFinSuccAbove _ p
    have htail : QuasiMeasurePreserving (fun z : KatoConfiguration L => z j) volume volume :=
      Measure.quasiMeasurePreserving_eval (fun _ : Fin L => (volume : Measure KatoPlane)) j
    have hpair : QuasiMeasurePreserving (fun z : KatoConfiguration (L+1) => (z p,z q)) volume
        volume := by
      have hproj := (MeasurePreserving.id (volume : Measure
          KatoPlane)).quasiMeasurePreserving.prodMap htail
      have hcomp := hproj.comp he.quasiMeasurePreserving
      convert hcomp using 1
      funext z
      change (z p, z q) = (z p, z (p.succAbove j))
      rw [hj]
    have hd : QuasiMeasurePreserving (fun r : KatoPlane × KatoPlane => r.1-r.2) volume volume :=
      (measurePreserving_sub_prod (volume : Measure KatoPlane) volume).quasiMeasurePreserving.fst
    exact hd.comp hpair

/-- Choose exactly even axis representatives while retaining the original a.e.
two-axis additive decomposition. -/
theorem ae_additive_even_axis_representatives {w : KatoPlane → ℝ}
    (heven : ∀ᵐ z ∂volume, w (-z) = w z) {f h : ℝ → ℝ}
    (ha : ∀ᵐ z ∂volume, w z = f z.1 + h z.2) :
    ∃ F H : ℝ → ℝ, (∀ x, F (-x) = F x) ∧ (∀ y, H (-y) = H y) ∧
      ∀ᵐ z ∂volume, w z = F z.1 + H z.2 := by
  let F x := (f x + f (-x))/2
  let H y := (h y + h (-y))/2
  have hflip := (Measure.measurePreserving_neg (volume : Measure
      KatoPlane)).quasiMeasurePreserving.ae ha
  refine ⟨F,H,fun x => ?_,fun y => ?_,?_⟩
  · dsimp [F]; rw [neg_neg]; ring
  · dsimp [H]; rw [neg_neg]; ring
  · filter_upwards [ha,hflip,heven] with z hz hz' hE
    change w (-z) = f (-z.1) + h (-z.2) at hz'
    unfold F H
    linarith

/-- The literal sum of all pairs on one physical trap axis. -/
def physicalAxisPairWeight {N M : ℕ} (i : Fin 2) (f : ℝ → ℝ) (x : Configuration N M) : ℝ :=
  ∑ p ∈ labeledPairs (N+M), f (trapAxis i x p.1 - trapAxis i x p.2)

/-- The additive case splits the actual many-body weight on the two axes,
with all intra- and inter-population pairs included. -/
theorem configurationPairWeight_ae_additive_axis_sum {N M : ℕ} {w : KatoPlane → ℝ}
    {f h : ℝ → ℝ} (ha : ∀ᵐ z ∂volume, w z = f z.1 + h z.2) :
    ∀ᵐ x : Configuration N M ∂volume,
      configurationPairWeight w x = physicalAxisPairWeight 0 f x + physicalAxisPairWeight 1 h
          x := by
  classical
  have hpair (p : Fin (N+M) × Fin (N+M)) :
      ∀ᵐ x : Configuration N M ∂volume, p ∈ labeledPairs (N+M) →
        w (labeledPositions x p.1 - labeledPositions x p.2) =
          f ((labeledPositions x p.1).1 - (labeledPositions x p.2).1) +
            h ((labeledPositions x p.1).2 - (labeledPositions x p.2).2) := by
    by_cases hp : p ∈ labeledPairs (N+M)
    · have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
      have hq := (quasiMeasurePreserving_planarPairDifference hne).comp
        (measurePreserving_labeledPositions (N := N) (M := M)).quasiMeasurePreserving
      exact (hq.ae ha).mono fun _ he _ => he
    · exact ae_of_all _ fun _ h => (hp h).elim
  filter_upwards [eventually_all.mpr hpair] with x hx
  unfold configurationPairWeight pairPotential physicalAxisPairWeight
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl hx

end

end C187.PassB
