/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Ehrenfest.Background
public import LeanPool.C19Ehrenfest.Continuum

/-! # Packet handoff on a homogeneous energy-carrying V3.7 background -/

@[expose] public section

namespace Ehrenfest

noncomputable section

open LeanEinstein.V37Substrate LeanEinstein.Stage1.InfiniteDynamics Stage1Native.SharedAction

/-- Effective matter step obtained by factoring the homogeneous regulator's
radius out of the tangent stiffness. -/
def occupiedMatterStep (dt r : ℝ) : ℝ := dt * r / chi0

/-- The two independent transverse packet amplitudes on the same live χ
history. -/
def occupiedMatter (dt r : ℝ) (F : Fin 2 → Spectrum) (n : ℕ) : Transverse :=
  fun a => packetAt (occupiedMatterStep dt r) (F a) n

/-- This is the matter derivative of the original step on the same prepared
occupied history, at the two adjacent packet layers. -/
theorem occupied_packet_matter (dt r : ℝ) (F : Fin 2 → Spectrum)
    (hchi : 0 ≤ Stage1Native.V2.centeredPhaseRateSq dt (regulatorRate r))
    (hm : StableStep (occupiedMatterStep dt r))
    (n : ℕ) (x : CubicSite) (a : Fin 2) :
    HasDerivAt (fun e => (next dt
      (occupiedLine (occupiedChi dt r n) (occupiedMatter dt r F n) e)
      (occupiedLine (occupiedChi dt r (n + 1)) (occupiedMatter dt r F (n + 1)) e)).psi x a.castSucc)
      (occupiedMatter dt r F (n + 2) a x) 0 := by
  rw [occupiedMatter, packet_recurrence (occupiedMatterStep dt r) (F a) hm n x]
  exact occupied_action_matter_step dt r (occupiedChi dt r n) (occupiedChi dt r (n + 1))
    (occupied_chi_radius dt r (n + 1) hchi) (occupiedMatter dt r F n)
    (occupiedMatter dt r F (n + 1)) x a

/-- The reciprocal update has zero first-order χ perturbation on those exact
same states. The underlying occupied χ itself continues its orbit. -/
theorem occupied_packet_regulator (dt r : ℝ) (F : Fin 2 → Spectrum)
    (n : ℕ) (x : CubicSite) (j : Fin 3) :
    HasDerivAt (fun e => (next dt
      (occupiedLine (occupiedChi dt r n) (occupiedMatter dt r F n) e)
      (occupiedLine (occupiedChi dt r (n + 1)) (occupiedMatter dt r F (n + 1)) e)).chi x j) 0 0 :=
  occupied_action_regulator_step dt (occupiedChi dt r n) (occupiedChi dt r (n + 1))
    (occupiedMatter dt r F n) (occupiedMatter dt r F (n + 1)) x j

/-- At fixed native clock step, the low-band rate obtains a factor r / chi0
from the analytically derived matter timescale. -/
theorem occupied_continuum_displacement (dt r R : ℝ) (ht : 0 < dt) (hr : 0 < r)
    (hd : occupiedMatterStep dt r ≤ 1 / 25) (hR : 0 ≤ R)
    (F : Fin 2 → Spectrum) (a : Fin 2) {axis : Fin 3} (S : AxisSmooth axis (F a))
    (hw : 0 < weight (F a)) (hb : InBand (F a) R) (n : ℕ) :
    |center axis (occupiedMatter dt r F n a) - center axis (occupiedMatter dt r F 0 a) -
      (n : ℝ) * dt * ((12 / 19 : ℝ) * r / chi0) *
        meanMomentum axis (occupiedMatter dt r F n a)| ≤
      (n : ℝ) * dt * (r / chi0) * (12 * (R + 3 * R ^ 3) *
        (R ^ 2 + 15 * (occupiedMatterStep dt r) ^ 2)) := by
  have hstep : 0 < occupiedMatterStep dt r := by
    unfold occupiedMatterStep chi0
    positivity
  have h := continuum_displacement_bound (occupiedMatterStep dt r) R hstep hd hR S hw hb n
  unfold occupiedMatter
  have hscale : (n : ℝ) * occupiedMatterStep dt r * (12 / 19 : ℝ) =
      (n : ℝ) * dt * ((12 / 19 : ℝ) * r / chi0) := by unfold occupiedMatterStep; ring
  rw [hscale] at h
  convert h using 1
  unfold occupiedMatterStep
  ring

end

end Ehrenfest
