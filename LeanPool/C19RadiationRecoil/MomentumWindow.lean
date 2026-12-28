/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanStressEnergyDerivation. -/
module

public import LeanPool.C19RadiationRecoil.PlanarMomentum

/-! # Regional and time-window consequences of the native momentum balance -/

@[expose] public section
namespace StressEnergy.Momentum

open LeanDirac C19Core.CoarseGraining
open scoped BigOperators

noncomputable section

/-- Sum the longitudinal momentum over the entire periodic planar quotient. -/
def ringMomentum {N : ℕ} [NeZero N] (B : SiteVector →ₗ[ℝ] SiteVector →ₗ[ℝ] ℝ)
    (p q : VectorLayer (ZMod N)) : ℝ :=
  ∑ i, layerMomentum B p q (i - 1) i (i + 1)

/-- Neighboring planes record opposite signs for the same oriented interface. -/
theorem ring_flux_cancel {N : ℕ} [NeZero N] (flux : ZMod N → ZMod N → ℝ) :
    (∑ i, (flux i (i + 1) - flux (i - 1) i)) = 0 := by
  rw [Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  let shift := Equiv.addRight (1 : ZMod N)
  calc
    (∑ i, flux i (i + 1)) = ∑ i, flux (shift i - 1) (shift i) := by
      apply Finset.sum_congr rfl
      intro i _
      change flux i (i + 1) = flux (i + 1 - 1) (i + 1)
      rw [add_sub_cancel_right]
    _ = ∑ i, flux (i - 1) i := Equiv.sum_comp shift (fun i => flux (i - 1) i)

/-- The native translation defect remaining after the periodic flux cancels. -/
def ringDefect {N : ℕ} [NeZero N] (q : VectorLayer (ZMod N)) : ℝ :=
  ∑ i, (onsiteDefect (q (i - 1)) (q i) (q (i + 1)) + areaDefect (q (i - 1)) (q i) (q (i + 1)))

theorem native_ring_momentum_balance {N : ℕ} [NeZero N] (h : ℝ)
    (old now : State (ZMod N)) :
    let q := vectorLayer now
    ringMomentum (sitePair 1 1) q
        (vectorLayer (LeanGauge.advance h (c19Bond (axialGeometry N)) old now)) -
      ringMomentum (sitePair 1 1) (vectorLayer old) q = -(h ^ 2) / 2 * ringDefect q := by
  dsimp only
  let p := vectorLayer old
  let q := vectorLayer now
  let r := vectorLayer (LeanGauge.advance h (c19Bond (axialGeometry N)) old now)
  have step := congrArg (fun f : ZMod N → ℝ => ∑ i, f i)
    (funext (native_planar_momentum_balance h old now))
  change (∑ i, (layerMomentum (sitePair 1 1) q r (i - 1) i (i + 1) -
    layerMomentum (sitePair 1 1) p q (i - 1) i (i + 1) +
    (axialFlux (h ^ 2) p q r i (i + 1) - axialFlux (h ^ 2) p q r (i - 1) i))) = _ at step
  rw [Finset.sum_add_distrib, ring_flux_cancel, add_zero, Finset.sum_sub_distrib, ← Finset.mul_sum]
    at step
  exact step

/-- Sum the exact one-step momentum law over a finite number of consecutive
planes. Only the stresses through the two end faces survive. -/
theorem native_segment_momentum_balance {N : ℕ} [NeZero N] (h : ℝ)
    (old now : State (ZMod N)) (first : ZMod N) (count : ℕ) :
    let p := vectorLayer old
    let q := vectorLayer now
    let r := vectorLayer (LeanGauge.advance h (c19Bond (axialGeometry N)) old now)
    let i := fun k : ℕ => first + (k : ZMod N)
    let P := fun a b k => layerMomentum (sitePair 1 1) a b (i k - 1) (i k) (i k + 1)
    let stress := fun k => axialFlux (h ^ 2) p q r (i k - 1) (i k)
    let defect := fun k => onsiteDefect (q (i k - 1)) (q (i k)) (q (i k + 1)) +
      areaDefect (q (i k - 1)) (q (i k)) (q (i k + 1))
    (∑ k ∈ Finset.range count, (P q r k - P p q k)) + (stress count - stress 0) =
      -(h ^ 2) / 2 * (∑ k ∈ Finset.range count, defect k) := by
  dsimp only
  induction count with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have nextSite : first + ((n + 1 : ℕ) : ZMod N) = first + (n : ZMod N) + 1 := by
        simp [Nat.cast_add, add_assoc]
      rw [nextSite, add_sub_cancel_right]
      have step := native_planar_momentum_balance h old now (first + (n : ZMod N))
      dsimp only at step
      linear_combination ih + step

/-- A finite window of any scalar balance, with both endpoint readouts retained. -/
theorem time_window (P current residual : ℕ → ℝ) (steps : ℕ)
    (step : ∀ n, P (n + 1) - P n + current n = residual n) :
    P steps - P 0 + ∑ n ∈ Finset.range steps, current n = ∑ n ∈ Finset.range steps, residual n := by
  induction steps with
  | zero => simp
  | succ n hn =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith only [hn, step n]

/-- The time-centered optical convention is the average of the two staggered
readings up to a local kinetic difference. The latter cancels over a closed ring. -/
theorem centered_readout_relation {V S : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (p q r : S → V) (left i right : S) :
    (layerMomentum B q r left i right + layerMomentum B p q left i right) / 2 +
      (B (r i - q i) (span (r - q) left right) - B (q i - p i) (span (q - p) left right)) / 8 =
        -B (r i - p i) (span q left right) / 4 := by
  simp only [layerMomentum, span, Pi.sub_apply, map_add, map_sub, LinearMap.sub_apply]
  ring

end
end StressEnergy.Momentum
