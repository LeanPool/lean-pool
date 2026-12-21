/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanDarkEnergyDerivation. -/
module

public import LeanPool.C19Pulse.Comparison
public import LeanPool.C19Pulse.FaceSupport

/-! # What crosses a forward plane of the finite axial example -/

@[expose] public section

namespace C19Pulse.Station.CircularSector.Pulse.Forward
open C19Pulse.V37Substrate C19Pulse.EnergyTransfer
open C19Pulse.SpatialRelease C19Pulse.Line C19Pulse.PsiPhaseCurrent
open C19Pulse.TransportSplit
noncomputable section

theorem matter (q : State ℤ) (i : ℤ) :
    cut 0 false axial q i = 2 * cut 0 true axial q i := by
  apply axial_edge_twice_face 0 axial q i (area (q.chi (i+1)) (q.psi (i+1)))
  intro d hd
  simp only [axial,hd]

theorem silentEdges (q : State ℤ) (i : ℤ) (h : cut 0 false axial q i = 0) :
    cut 0 true axial q i = 0 := by
  rw [matter] at h
  linarith

/-- Spring power through the forward plane for one neighbor class. -/
def power (f : Bool) (P : Block) (i : ℤ) :=
  ∑ d : C19Neighbor, if c19Coord 0 d = 1 then
    if decide (d.val < 6) = f then
      localPower axial (fields P.1) (fields P.2) (fields (step P).2) i d
    else 0 else 0

/-- Forward spring power per unit weight on the axial profile. -/
def unitPower (P : Block) (i : ℤ) :=
  let v := fun k => half (read (fields P.1) k) (read (fields (step P).2) k)
  chiBondCurrent 1 (read (fields P.2) i) (read (fields P.2) (i+1)) (v i) (v (i+1))

theorem powerParts (f : Bool) (P : Block) (i : ℤ) :
    power f P i = (if f then 2 else 4) * unitPower P i := by
  rw [power,← cut_weight 0 f, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : c19Coord 0 d = 1
  · by_cases k : decide (d.val < 6) = f <;>
      simp [weight, localPower, axial, h, unitPower, chiBondCurrent, k]
  · simp [h]

theorem powerTotal (P : Block) (i : ℤ) :
    power true P i + power false P i = (value P i).energy := by
  simp only [power, value, sample]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : d.val < 6 <;> simp [h]

theorem fraction {P : Block} {i : ℤ} (h : 0 < (value P i).energy) :
    power true P i / (value P i).energy = 1 / 3 ∧
    power false P i / (value P i).energy = 2 / 3 ∧
    power true P i / (value P i).energy ≠ 6 / 19 := by
  have e := powerTotal P i
  rw [powerParts,powerParts] at e
  simp only [Bool.false_eq_true,↓reduceIte] at e
  have a : power true P i / (value P i).energy = 1/3 := by
    rw [div_eq_iff h.ne',powerParts,ite_eq_left rfl]
    linarith
  refine ⟨a,?_,by rw [a]; norm_num⟩
  rw [div_eq_iff h.ne',powerParts,ite_eq_right (by decide)]
  linarith

/-- Positive measured energy with one third face and two thirds edge power. -/
def splitAt (P : Block) (i : ℤ) : Prop :=
  0 < (value P i).energy ∧
  power true P i / (value P i).energy = 1/3 ∧
  power false P i / (value P i).energy = 2/3 ∧
  power true P i / (value P i).energy ≠ 6/19

theorem stations {p : ℝ} (hp : p ∈ domain) :
    let P := run (world p) 4
    splitAt P 64 ∧ splitAt P 34 ∧ splitAt P 4 := by
  have r := (reference hp).power
  have n := (nearTrip hp).finish.power
  have f := (farTrip hp).finish.power
  exact ⟨⟨r,fraction r⟩,⟨n,fraction n⟩,⟨f,fraction f⟩⟩

theorem sameSharesOppositeRates :
    (∀ p ∈ domain, let P := run (world p) 4
      splitAt P 64 ∧ splitAt P 34 ∧ splitAt P 4) ∧
    VersionOne.earlier (world (1/16)) < VersionOne.recent (world (1/16)) ∧
    VersionOne.recent (world (1/3)) ≤ VersionOne.earlier (world (1/3)) :=
  ⟨fun _ h => stations h, VersionOne.fixedExample.2.2.2, VersionOne.control.2⟩

end
end C19Pulse.Station.CircularSector.Pulse.Forward
