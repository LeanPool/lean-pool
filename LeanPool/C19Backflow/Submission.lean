/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Backflow.WeightedIntensity
meta import LeanPoolLinters.Challenge

/-! # Quantum backflow at periodic C19 ticks -/

challenge_pair

open Backflow C19SpeedLimit C19Core.CoarseGraining LeanDirac Complex

/-- The packet is a first variation of the reciprocal native two-field update. -/
public theorem problem_full_action_derivative :
    ∀ {h : ℝ}, StableBand h → ∀ (n : ℕ) (x : Site),
      let next := fun ε : ℝ => LeanGauge.advance h (c19Bond (periodicC19Geometry 8))
        (stateOfLayer (packetLine (packet 8 h amplitudes n) ε))
        (stateOfLayer (packetLine (packet 8 h amplitudes (n + 1)) ε))
      HasDerivAt (fun ε => (next ε).psi x 1) (line h (n + 2) (x 0)) 0 ∧
      (∀ j : Fin 3, HasDerivAt (fun ε => (next ε).chi x j) 0 0) :=
  Backflow.full_action_derivative

/-- The planar current sums both orientations of the native action bonds. -/
public theorem problem_plane_flux_is_action_flux :
    ∀ (h : ℝ) (n : ℕ) (x : Site),
      planeFlux h n (x 0) =
        2 * ∑ d : C19Neighbor, if c19Coord 0 d = 1 then
          LeanGauge.Matter.flux (tangentCoordinates h n)
            (c19Bond (periodicC19Geometry 8) (x, d)) else 0 :=
  Backflow.plane_flux_is_action_flux

/-- The two periodic cuts certify finite-tick negative transfer and regional charge gain. -/
public theorem problem_compact_interval_backflow :
    ∀ {ticks : ℕ}, ticks ≤ 16 →
      planeTransfer specimenStep ticks 0 ≤ -(ticks : ℝ) * specimenStep / 8 ∧
      (ticks : ℝ) * specimenStep ≤
        slabCharge specimenStep ticks - slabCharge specimenStep 0 :=
  Backflow.compact_interval_backflow

/-- The regional phase-charge versus spatial-intensity difference has an explicit bound. -/
public theorem problem_weighted_regional_readout_error :
    ∀ {h : ℝ}, StableBand h → ∀ {w : ℝ}, 0 ≤ w → w ≤ 1 → ∀ n : ℕ,
      |weightedRegionalCharge w h n -
        (C19Wigner.root 8 h slow).im / h * weightedRegionalIntensity w h n| ≤
        8 * w * ‖C19Wigner.root 8 h fast - C19Wigner.root 8 h slow‖ / h :=
  Backflow.weighted_regional_readout_error

/-- An open weight interval has both negative current and first-tick regional intensity gain. -/
public theorem problem_weighted_both_effects :
    ∀ {w : ℝ}, 799 / 1000 < w → w < 801 / 1000 →
      (∀ n ≤ 16, weightedPlaneFlux w specimenStep n 0 < 0) ∧
      weightedRegionalIntensity w specimenStep 0 <
        weightedRegionalIntensity w specimenStep 1 :=
  Backflow.weighted_both_effects
