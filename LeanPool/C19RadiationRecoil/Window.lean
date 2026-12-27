/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanRadiationPressureDerivation. -/
module

public import LeanPool.C19RadiationRecoil.OpticalFlow

/-! # Observable controls for a post-pulse material displacement -/

@[expose] public section
namespace RadiationPressure.Wide

open LeanDirac LeanGauge.Matter C19Core.CoarseGraining
open scoped BigOperators
noncomputable section

/-- Antisymmetrized integer coordinate, so reflection remains exact even for
an even period with a fixed antipodal plane. -/
def centerChart (N : ℕ) (z : ZMod N) : ℝ :=
  ((z.valMinAbs : ℝ) - ((-z).valMinAbs : ℝ)) / 2

theorem center_chart_odd (N : ℕ) (z : ZMod N) : centerChart N (-z) = -centerChart N z := by
  simp only [centerChart, neg_neg]
  ring

variable {N : ℕ} [NeZero N]

theorem chart_on_cover (z : ℤ) (h : 2 * |z| < (N : ℤ)) :
    centerChart N (z : ZMod N) = (z : ℝ) := by
  have interval := abs_lt.mp (show |z * 2| < (N : ℤ) by
    rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℤ))]
    omega)
  have pos : (z : ZMod N).valMinAbs = z :=
    (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, interval.1, interval.2.le⟩
  have neg : (-(z : ZMod N)).valMinAbs = -z :=
    (ZMod.valMinAbs_spec _ _).mpr ⟨by simp, by constructor <;> omega⟩
  rw [centerChart, pos, neg, Int.cast_neg]
  ring

/-- Incoming optical spring activity at both ends of a monitored slab.
A nonnegative part is taken separately for each transverse quadrature and
each boundary, so cancellation cannot hide inward activity. -/
def incoming (left right : ZMod N) (p q r : State (ZMod N)) : ℝ :=
  ∑ j : Fin 2,
    let k : Fin 3 := j.castLE (by decide)
    let a := fun z => p.chi z k
    let b := fun z => q.chi z k
    let c := fun z => r.chi z k
    max 0 (-opticalFlow 12 a b c left (left - 1)) +
      max 0 (-opticalFlow 12 a b c right (right + 1))

omit [NeZero N] in
theorem incoming_nonneg (left right : ZMod N) (p q r : State (ZMod N)) :
    0 ≤ incoming left right p q r := by
  exact Finset.sum_nonneg fun _ _ => add_nonneg (le_max_left _ _) (le_max_left _ _)

/-- A transverse envelope bound on the four boundary planes, measured on
three adjacent committed layers of the actual history. -/
def boundaryEnvelope (left right : ZMod N) (p q r : State (ZMod N)) (ε : ℝ) : Prop :=
  ∀ z, z = left ∨ z = left - 1 ∨ z = right ∨ z = right + 1 →
    ∀ j : Fin 2, let k : Fin 3 := j.castLE (by decide)
      ‖p.chi z k‖ ≤ ε ∧ ‖q.chi z k‖ ≤ ε ∧ ‖r.chi z k‖ ≤ ε

omit [NeZero N] in
theorem incoming_envelope (left right : ZMod N) (p q r : State (ZMod N)) (ε : ℝ)
    (ε0 : 0 ≤ ε) (cover : boundaryEnvelope left right p q r ε) :
    incoming left right p q r ≤ 96 * ε^2 := by
  have bound (j : Fin 2) (i z : ZMod N)
      (hi : i = left ∨ i = left - 1 ∨ i = right ∨ i = right + 1)
      (hz : z = left ∨ z = left - 1 ∨ z = right ∨ z = right + 1) :
      let k : Fin 3 := j.castLE (by decide)
      max 0 (-opticalFlow 12 (fun x => p.chi x k) (fun x => q.chi x k)
        (fun x => r.chi x k) i z) ≤ 24 * ε^2 := by
    obtain ⟨a, b, c⟩ := cover i hi j
    obtain ⟨d, e, f⟩ := cover z hz j
    exact optical_flow_envelope _ _ _ _ _ ε ε0 a d b e c f
  calc
    incoming left right p q r ≤ ∑ _j : Fin 2, (24 * ε^2 + 24 * ε^2) := by
      unfold incoming
      apply Finset.sum_le_sum
      intro j _
      exact add_le_add (bound j left (left - 1) (Or.inl rfl) (Or.inr (Or.inl rfl)))
        (bound j right (right + 1) (Or.inr (Or.inr (Or.inl rfl)))
          (Or.inr (Or.inr (Or.inr rfl))))
    _ = _ := by simp; ring

/-- Charge retained inside a monitored set of planes on two committed layers. -/
def retained (D : Finset (ZMod N)) (p q : State (ZMod N)) : ℝ :=
  ∑ z ∈ D, dt * charge dt p q z

/-- Hypotheses to certify on one actual freely evolved history. The optical
threshold and the charge-retention threshold are readout requirements. -/
structure Window (left right : ZMod N) (D : Finset (ZMod N)) (radius start count : ℕ)
    (cap fraction : ℝ) : Prop where
  length : 0 < count
  noWrap : 2 * (radius + start + count + 2) < N
  leftBoundary : left = (- (radius : ℤ) : ZMod N)
  rightBoundary : right = ((radius : ℤ) : ZMod N)
  interior : ∀ z ∈ D, ∃ k : ℤ, |k| ≤ radius ∧ (k : ZMod N) = z
  incidentPositive : 0 < ∑ k ∈ Finset.range start,
    let pair := history N true 1 k
    incoming left right pair.1 pair.2 (step dt pair.1 pair.2)
  threshold : 0 ≤ cap ∧ cap < 1
  clearance :
    (∑ k ∈ Finset.range count,
      let pair := history N true 1 (start + k)
      incoming left right pair.1 pair.2 (step dt pair.1 pair.2)) ≤
    cap * ∑ k ∈ Finset.range start,
      let pair := history N true 1 k
      incoming left right pair.1 pair.2 (step dt pair.1 pair.2)
  nonnegativeCharge : ∀ k ≤ count, ∀ z,
    let pair := history N true 1 (start + k)
    0 ≤ dt * charge dt pair.1 pair.2 z
  retention : ∀ k ≤ count,
    let pair := history N true 1 (start + k)
    fraction ≤ retained D pair.1 pair.2
  driftMargin :
    (∑ k ∈ Finset.range count,
      transferError (centerChart N) (c19Bond (geometry N)) (history N true 1 (start + k)).2) <
    ∑ k ∈ Finset.range count,
      chargeTransfer (centerChart N) (c19Bond (geometry N))
        (axialReading (history N true 1 (start + k)).2)

/-- Displacement across a window using the native charge chart. All three
experiments below have the same initial rescaled matter charge. -/
def displacement (L : ℕ → State (ZMod N) × State (ZMod N)) (start count : ℕ) : ℝ :=
  chargeMoment dt (centerChart N) (L (start + count)).1 (L (start + count)).2 -
    chargeMoment dt (centerChart N) (L start).1 (L start).2

/-- A cleared-window certificate implies positive displacement, exact reversed
displacement, and zero matched control. All inequalities are evaluated on
the same live history before making any inference about the slab. -/
theorem window_controls {left right : ZMod N} {D : Finset (ZMod N)}
    {radius start count : ℕ} {cap fraction : ℝ}
    (certificate : Window left right D radius start count cap fraction) :
    let forward := history N true 1
    let reverse := layers (step dt) (mirror (launch N true true 1))
      (mirror (launch N true false 1))
    0 < displacement forward start count ∧
      displacement reverse start count = -displacement forward start count ∧
      displacement (history N false 1) start count = 0 := by
  refine ⟨?_, reflected_window true 1 start count _ (center_chart_odd N), ?_⟩
  · exact late_drift_of_margin dt dt_pos.ne' (centerChart N) (c19Bond (geometry N))
      (launch N true true 1) (launch N true false 1) start count certificate.driftMargin
  · unfold displacement
    rw [no_pulse_moment_zero 1 _ _ (center_chart_odd N),
      no_pulse_moment_zero 1 _ _ (center_chart_odd N), sub_zero]

/-- The original first measured interval still contains a growing transverse
field at the slab even after the front reaches the next plane. A larger
period cannot remove this wake. -/
theorem wide_first_wake (size : 5 < N) :
    let pair := history N true 1 2
    ((pair.1.chi 0) 0).re < ((pair.2.chi 0) 0).re ∧
      0 < ((pair.2.chi 1) 0).re := by
  let p := history N true 1 2
  let q := history 6 true 1 2
  have a := launch_no_wrap (N := N) 2 1 (by omega) true 1
  have b := launch_no_wrap (N := 6) 2 1 (by decide) true 1
  have old0 : atSite p.1 0 = atSite q.1 0 := by
    simpa only [cover, p, q, history, Int.cast_zero] using
      (a.1 0 (by decide) (by decide)).trans (b.1 0 (by decide) (by decide)).symm
  have now0 : atSite p.2 0 = atSite q.2 0 := by
    simpa only [cover, p, q, history, Int.cast_zero] using
      (a.2 0 (by decide) (by decide)).trans (b.2 0 (by decide) (by decide)).symm
  have now1 : atSite p.2 1 = atSite q.2 1 := by
    simpa only [cover, p, q, history, Int.cast_one] using
      (a.2 1 (by decide) (by decide)).trans (b.2 1 (by decide) (by decide)).symm
  change (p.1.chi 0 0).re < (p.2.chi 0 0).re ∧ 0 < (p.2.chi 1 0).re
  have e0 : (p.1.chi 0 0).re = (q.1.chi 0 0).re :=
    congrArg (fun x : SiteVector => (x.2 0).re) old0
  have e1 : (p.2.chi 0 0).re = (q.2.chi 0 0).re :=
    congrArg (fun x : SiteVector => (x.2 0).re) now0
  have e2 : (p.2.chi 1 0).re = (q.2.chi 1 0).re :=
    congrArg (fun x : SiteVector => (x.2 0).re) now1
  rw [e0, e1, e2]
  simpa [q, history, layers, launch_six, step, geometry, RadiationPressure.second,
    RadiationPressure.third, RadiationPressure.next, RadiationPressure.geometry]
    using RadiationPressure.first_wake_and_front

end
end RadiationPressure.Wide
