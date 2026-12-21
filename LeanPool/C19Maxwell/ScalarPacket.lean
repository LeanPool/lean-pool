/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMaxwellDerivation. -/
module

public import LeanPool.C19FreeWaveLorentz.NativePacketEvolution

/-! # Centered scalar light packets and their phase estimate -/

@[expose] public section

open LeanLorentz

namespace MaxwellPackets
/-- The scalar light branch obeys the centered packet recurrence. For the
same list of frequencies the phase sum has a small-band error estimate.
This does not assert nonlinear superposition of the vector readouts. -/
theorem lightBand {I : Type*} [Fintype I] (k : I → LeanDirac.LatticeMomentum)
    (phase theta : I → ℝ) (a : I → ℂ) (n : ℤ) (x : LeanDirac.InfiniteCubicSite)
    (dt radius t : ℝ) (hdt : 0 < dt) (hr : 0 ≤ radius) (hsmall : 2 * radius ≤ 1)
    (hband : ∀ i j, |k i j| ≤ radius) (htheta : ∀ i, 0 ≤ theta i ∧ theta i ≤ 1)
    (hphase : ∀ i, 2 * (1 - Real.cos (theta i)) = dt ^ 2 * branchNativeSq .light (k i)) :
    ((∑ j, nativeModeHistory (k j) (theta j) (a j) (n + 1) x) =
        2 * (∑ j, nativeModeHistory (k j) (theta j) (a j) n x) -
        (∑ j, nativeModeHistory (k j) (theta j) (a j) (n - 1) x) -
        (dt ^ 2 : ℝ) * nativeBranchOperator .light
          (fun y => ∑ j, nativeModeHistory (k j) (theta j) (a j) n y) x) ∧
    ‖phasePacket a phase (fun i => theta i / dt) t -
      phasePacket a phase (fun i => Real.sqrt (branchContinuumSq .light (k i))) t‖ ≤
        |t| * ∑ i, ‖a i‖ * branchFreqBound dt (theta i) radius :=
  ⟨native_packet_history_step .light k dt theta a n x hphase,
    propagating_packet_bound .light k phase theta a dt radius t hdt hr hsmall hband htheta hphase⟩
end MaxwellPackets
