/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanRadiationPressureDerivation. -/
module

public import LeanPool.C19RadiationRecoil.ClearanceCheck
public import LeanPool.C19RadiationRecoil.MomentumWindow

/-! # Independent optical and material momentum on the live slab -/

@[expose] public section
namespace RadiationPressure.Impulse

open LeanDirac C19Core.CoarseGraining StressEnergy.Momentum
open scoped BigOperators

noncomputable section

/-- The two transverse regulator components, read from the committed state. -/
def transverse {S : Type} (q : VectorLayer S) : VectorLayer S :=
  fun i => (0, fun j => if j = 2 then 0 else (q i).2 j)

/-- The longitudinal regulator component that the transverse reading omits. -/
def longitudinal {S : Type} (q : VectorLayer S) : VectorLayer S :=
  fun i => (0, fun j => if j = 2 then (q i).2 j else 0)

/-- The momentum read from material alone, using no optical force input. -/
def matterReading {S : Type} (p q : VectorLayer S) (l i r : S) : ℝ :=
  layerMomentum (sitePair 1 0) p q l i r

/-- The momentum read from light's transverse regulator components. -/
def lightReading {S : Type} (p q : VectorLayer S) (l i r : S) : ℝ :=
  layerMomentum (sitePair 0 1) (transverse p) (transverse q) l i r

/-- The co-propagating regulator momentum outside the transverse light readout. -/
def wakeReading {S : Type} (p q : VectorLayer S) (l i r : S) : ℝ :=
  layerMomentum (sitePair 0 1) (longitudinal p) (longitudinal q) l i r

/-- The three independent readouts sum to the original real-pairing momentum. -/
theorem reading_partition {S : Type} (p q : VectorLayer S) (l i r : S) :
    layerMomentum (sitePair 1 1) p q l i r =
      matterReading p q l i r + lightReading p q l i r + wakeReading p q l i r := by
  simp [layerMomentum, sitePair_apply, matterReading, lightReading, wakeReading,
    span, transverse, longitudinal, c3RealPair, Fin.sum_univ_three]
  ring

/-- Apply Stage 7 to the exact original slab history. Neither field is frozen
or projected in the evolution. -/
theorem live_slab_balance {N : ℕ} [NeZero N] (lit : Bool) (dir : ℝ) (n : ℕ) :
    let p := vectorLayer (Wide.history N lit dir n).1
    let q := vectorLayer (Wide.history N lit dir n).2
    let r := vectorLayer (Wide.history N lit dir (n + 1)).2
    ringMomentum (sitePair 1 1) q r - ringMomentum (sitePair 1 1) p q =
      -(dt ^ 2) / 2 * ringDefect q := by
  dsimp only
  have eq : Wide.geometry N = axialGeometry N := rfl
  change ringMomentum (sitePair 1 1) (vectorLayer (Wide.history N lit dir n).2)
      (vectorLayer (Wide.step dt (Wide.history N lit dir n).1 (Wide.history N lit dir n).2)) -
    ringMomentum (sitePair 1 1) (vectorLayer (Wide.history N lit dir n).1)
      (vectorLayer (Wide.history N lit dir n).2) = _
  simpa only [Wide.step, eq] using
    (native_ring_momentum_balance dt (Wide.history N lit dir n).1 (Wide.history N lit dir n).2)

theorem history_succ_old {N : ℕ} [NeZero N] (lit : Bool) (dir : ℝ) (n : ℕ) :
    (Wide.history N lit dir (n + 1)).1 = (Wide.history N lit dir n).2 := rfl

/-- The same optical seed and regulator background with zero material on both
input layers. This measures the pulse's native change in the absence of a slab. -/
def withoutMatter {S : Type} (q : VectorLayer S) : VectorLayer S := fun i => (0, (q i).2)

/-- An exact window of the original slab, its dark control, or the optical-only
control on the integer covering line. -/
def lineHistory (lit matter : Bool) (dir : ℝ) (n : ℕ) : VectorLayer ℤ × VectorLayer ℤ :=
  let p := Wide.lineLaunch lit true dir
  let q := Wide.lineLaunch lit false dir
  Wide.layers (Wide.lineStep dt) (if matter then p else withoutMatter p)
    (if matter then q else withoutMatter q) n

/-- The periodic version of the matched optical-only control. -/
def opticalHistory {N : ℕ} [NeZero N] (dir : ℝ) (n : ℕ) : State (ZMod N) × State (ZMod N) :=
  let seed := fun old => stateOfLayer (withoutMatter (vectorLayer (Wide.launch N true old dir)))
  Wide.layers (Wide.step dt) (seed true) (seed false) n

theorem optical_history_succ_old {N : ℕ} [NeZero N] (dir : ℝ) (n : ℕ) :
    (opticalHistory (N := N) dir (n + 1)).1 = (opticalHistory (N := N) dir n).2 := rfl

theorem optical_history_no_wrap {N : ℕ} [NeZero N] (n r : ℕ) (size : r + n + 2 < N)
    (dir : ℝ) :
    Wide.agrees 0 r (Wide.cover (opticalHistory (N := N) dir n).1)
      (lineHistory true false dir n).1 ∧
    Wide.agrees 0 r (Wide.cover (opticalHistory (N := N) dir n).2)
      (lineHistory true false dir n).2 := by
  have seed (old : Bool) : Wide.agrees 0 (r + n)
      (Wide.cover (stateOfLayer (withoutMatter (vectorLayer (Wide.launch N true old dir)))))
      (withoutMatter (Wide.lineLaunch true old dir)) := by
    intro z hl hr
    have h := Wide.seed_agrees size true old dir z hl hr
    change (0, (Wide.cover (Wide.launch N true old dir) z).2) =
      (0, (Wide.lineLaunch true old dir z).2)
    rw [h]
  exact Wide.no_wrap dt _ _ _ _ 0 n r (seed true) (seed false)

/-- Add a local channel reading over the planar quotient in common raw units. -/
def ringReading {N : ℕ} [NeZero N]
    (read : VectorLayer (ZMod N) → VectorLayer (ZMod N) → ZMod N → ZMod N → ZMod N → ℝ)
    (p q : VectorLayer (ZMod N)) : ℝ :=
  ∑ i, read p q (i - 1) i (i + 1)

theorem ring_reading_partition {N : ℕ} [NeZero N] (p q : VectorLayer (ZMod N)) :
    ringMomentum (sitePair 1 1) p q =
      ringReading matterReading p q + ringReading lightReading p q +
        ringReading wakeReading p q := by
  simp only [ringMomentum, ringReading, reading_partition, Finset.sum_add_distrib]

/-- State layers from the lit experiment, dark slab, and slab-free optical control. -/
def histories {N : ℕ} [NeZero N] (dir : ℝ) (n : ℕ) :
    (State (ZMod N) × State (ZMod N)) × (State (ZMod N) × State (ZMod N)) ×
      (State (ZMod N) × State (ZMod N)) :=
  (Wide.history N true dir n, Wide.history N false dir n, opticalHistory dir n)

/-- The residual estimator uses the three middle layers, independently of the
momentum change read out from the endpoint links. -/
def matchedDefect {N : ℕ} [NeZero N] (dir : ℝ) (n : ℕ) : ℝ :=
  let states := histories (N := N) dir n
  ringDefect (vectorLayer states.1.2) - ringDefect (vectorLayer states.2.1.2) -
    ringDefect (vectorLayer states.2.2.2)

/-- The ring reading during illumination, with the dark and material-free controls subtracted. -/
def matchedReading {N : ℕ} [NeZero N]
    (read : VectorLayer (ZMod N) → VectorLayer (ZMod N) → ZMod N → ZMod N → ZMod N → ℝ)
    (dir : ℝ) (n : ℕ) : ℝ :=
  let states := histories (N := N) dir n
  let measure := fun pair : State (ZMod N) × State (ZMod N) =>
    ringReading read (vectorLayer pair.1) (vectorLayer pair.2)
  measure states.1 - measure states.2.1 - measure states.2.2

/-- All three channels have one shared budget. The interaction readings subtract
both controls and use the very same centered momentum definition. -/
theorem matched_impulse_budget {N : ℕ} [NeZero N] (dir : ℝ) (n : ℕ) :
    let delta := fun read => matchedReading (N := N) read dir (n + 1) -
      matchedReading (N := N) read dir n
    delta matterReading + delta lightReading + delta wakeReading =
      -(dt ^ 2) / 2 * matchedDefect (N := N) dir n := by
  have lit := live_slab_balance (N := N) true dir n
  have dark := live_slab_balance (N := N) false dir n
  have control := native_ring_momentum_balance dt (opticalHistory (N := N) dir n).1
    (opticalHistory (N := N) dir n).2
  change ringMomentum _ (vectorLayer (opticalHistory (N := N) dir n).2)
      (vectorLayer (opticalHistory (N := N) dir (n + 1)).2) -
    ringMomentum _ (vectorLayer (opticalHistory (N := N) dir n).1)
      (vectorLayer (opticalHistory (N := N) dir n).2) = _ at control
  simp only [ring_reading_partition] at lit dark control
  change _ + _ + _ = _
  unfold matchedReading matchedDefect histories
  simp only [history_succ_old, optical_history_succ_old]
  linear_combination lit - dark - control

/-- A light-only impulse claim becomes an independent wake-versus-defect
check once the full live balance is known. -/
theorem transverse_loss_matches_matter_iff {N : ℕ} [NeZero N] (dir : ℝ) (n : ℕ) :
    let delta := fun read => matchedReading (N := N) read dir (n + 1) -
      matchedReading (N := N) read dir n;
    -delta lightReading = delta matterReading ↔
      delta wakeReading = -(dt ^ 2) / 2 * matchedDefect (N := N) dir n := by
  dsimp only
  have balance := matched_impulse_budget (N := N) dir n
  dsimp only at balance
  constructor <;> intro equal <;> linarith only [balance, equal]

/-- Impulse over an arbitrary number of exact updates on the same three
histories, retaining the accumulated translation remainder. -/
theorem matched_impulse_over_window {N : ℕ} [NeZero N] (dir : ℝ) (count : ℕ) :
    let total := fun n => matchedReading (N := N) matterReading dir n +
      matchedReading (N := N) lightReading dir n + matchedReading (N := N) wakeReading dir n
    total count - total 0 =
      ∑ n ∈ Finset.range count, (-(dt ^ 2) / 2 * matchedDefect (N := N) dir n) := by
  let total := fun n => matchedReading (N := N) matterReading dir n +
    matchedReading (N := N) lightReading dir n + matchedReading (N := N) wakeReading dir n
  have single (n : ℕ) : total (n + 1) - total n + 0 =
      -(dt ^ 2) / 2 * matchedDefect (N := N) dir n := by
    have step := matched_impulse_budget (N := N) dir n
    dsimp only [total] at step ⊢
    linear_combination step
  simpa only [Finset.sum_const_zero, add_zero] using time_window total (fun _ => 0) _ count single

end
end RadiationPressure.Impulse
