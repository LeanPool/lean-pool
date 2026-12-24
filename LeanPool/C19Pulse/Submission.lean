/-
Copyright (c) 2026 Greg D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg D. Partin
-/
module

public import LeanPool.C19Pulse.Comparison
public import LeanPool.C19Pulse.PulseForward
public import LeanPool.C19Pulse.FaceTest
public import LeanPool.C19Pulse.Receiver
meta import LeanPoolLinters.Challenge

/-! # Finite phase comparisons -/

challenge_pair

open C19Pulse.Station.CircularSector.Pulse
open C19Pulse.Station.CircularSector.Pulse.VersionOne

public theorem problem_observedFamily :
    ∀ {p : ℝ}, p ∈ domain → Observations p :=
  C19Pulse.Station.CircularSector.Pulse.VersionOne.observedFamily

public theorem problem_fixedExample :
    let P := world (1 / 16)
    Observations (1 / 16) ∧ 0 < earlier P ∧
    20 * earlier P ≤ 19 * recent P ∧ earlier P < recent P :=
  C19Pulse.Station.CircularSector.Pulse.VersionOne.fixedExample

public theorem problem_control :
    Observations (1 / 3) ∧ recent (world (1 / 3)) ≤ earlier (world (1 / 3)) :=
  C19Pulse.Station.CircularSector.Pulse.VersionOne.control

public theorem problem_selectedFit :
    ∃ p ∈ domain, Observations p ∧ inference (world p) :=
  C19Pulse.Station.CircularSector.Pulse.VersionOne.selectedFit

open C19Pulse.Station.CircularSector.Pulse.Forward C19Pulse.Line

public theorem problem_sameSharesOppositeRates :
    (∀ p ∈ domain, let P := run (world p) 4
      splitAt P 64 ∧ splitAt P 34 ∧ splitAt P 4) ∧
    VersionOne.earlier (world (1/16)) < VersionOne.recent (world (1/16)) ∧
    VersionOne.recent (world (1/3)) ≤ VersionOne.earlier (world (1/3)) :=
  _root_.C19Pulse.Station.CircularSector.Pulse.Forward.sameSharesOppositeRates

open C19Pulse.Station.FacePickup C19Pulse.QuarterCell C19Pulse.Station

public theorem problem_noDecoder :
    ¬ ∃ decode : (ℝ × (Site → ℝ × ℝ × ℂ × ℂ × ℂ × ℂ)) → ℝ,
      ∀ q n : Layer, wellLit q n → (∀ i, counted q i ∧ counted n i) →
        decode (observed q n) = frequency (view q n) :=
  _root_.C19Pulse.Station.FacePickup.noDecoder

open C19Pulse.Station.FacePickup C19Pulse.Station.FacePickup.Receiver C19Pulse.Station

public theorem problem_material_measurement :
    ∀ {u : ℂ} (_ok : admitted u),
    let f := freePath initial (signal u)
    wellLit initial (signal u) ∧
    (∀ c : ℂ, star c * c = 1 →
      let x := rotate c ((f 0).2.psi 0)
      let y := rotate c ((f 1).2.psi 0)
      let w := c * (f 3).2.psi 0 1
      decode x w = u ∧ 0 < delta (beat x) (beat y) ∧
      rate x y w = frequency (view initial (signal u))) :=
  _root_.C19Pulse.Station.FacePickup.Receiver.material_measurement
