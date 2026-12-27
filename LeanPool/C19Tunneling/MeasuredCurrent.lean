/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanTunnelingDerivation. -/
module

public import LeanPool.C19Tunneling.Native
public import LeanPool.C19Tunneling.Transfer
public import LeanPool.LatticeDiracDerivation.Gauge.MatterPhase

/-! # The strip current is the native directed matter-phase bond readout -/

@[expose] public section
namespace Tunneling

noncomputable section

open Stage1Native.SharedAction

/-- The same planar triplets in the Core matter-charge readout representation. -/
def chargeState (p a : Profile) : LeanDirac.State CubicSite :=
  ⟨(planarState p a).psi, (planarState p a).chi⟩

/-- No amplitude or velocity readout is substituted for the bond phase current.
The displayed sign converts the native outward phase convention to the
orientation used by the transfer matrix. -/
theorem directed_flux_eq (p a : Profile) (bond : LeanDirac.Bond CubicSite) :
    -LeanGauge.Matter.flux (chargeState p a) bond =
      bond.weight / 361 *
        current (weighted p a (bond.target 2), weighted p a (bond.source 2)) := by
  simp [LeanGauge.Matter.flux, LeanGauge.area, LeanGauge.Matter.cross,
    chargeState, planarState, weighted, current, LeanDirac.wedge, Fin.sum_univ_succ]
  ring

theorem current_scale (c : ℂ) (q : Bond) :
    current (c * q.1, c * q.2) = Complex.normSq c * current q := by
  have h : star c * c = (Complex.normSq c : ℂ) := by
    change (starRingEnd ℂ) c * c = _
    rw [mul_comm, Complex.mul_conj]
  unfold current
  dsimp only
  rw [star_mul, show (star q.2 * star c) * (c * q.1) =
    (star c * c) * (star q.2 * q.1) by ring, h]
  simp [Complex.mul_im]

/-- Normalizing the incident amplitude to one gives precisely the fraction
`transmission` of the incoming positive current, with a nonzero denominator. -/
theorem transmitted_current_fraction {z : ℂ} (hz : 0 < z.im) (b : ℝ) (n : ℕ) :
    current ((incoming z (through b z n))⁻¹ * z, (incoming z (through b z n))⁻¹ * 1) / z.im =
      transmission b z n := by
  change current ((incoming z (through b z n))⁻¹ * (z, (1 : ℂ)).1,
    (incoming z (through b z n))⁻¹ * (z, (1 : ℂ)).2) / z.im = _
  rw [current_scale, Complex.normSq_inv]
  simp [current, transmission, ne_of_gt hz]

end

end Tunneling
