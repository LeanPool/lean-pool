/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Moshinsky.Arrival
public import LeanPool.C19Moshinsky.SharpEdge

/-! # The shutter benchmark measured on native update ticks -/

@[expose] public section

open LeanDirac C19SpeedLimit C19Wigner C19Talbot Complex ComplexConjugate Filter
open C19Core.CoarseGraining
open scoped Topology

namespace Moshinsky
noncomputable section

/-- Prepared finite aperture coefficients sampled on a symmetric angular
frequency mesh. These coefficients are chosen before free evolution. -/
def shutterWeights (d width R : ℝ) (M : ℕ) (i : Fin (2 * M)) : ℂ :=
  cellWeight (spectralDensity d width) (R/M) (-(M : ℤ)) i

/-- Signed angular frequency label of a shutter cell. -/
def shutterMode (M : ℕ) (i : Fin (2 * M)) : ℤ := -(M : ℤ) + i.val

/-- The actual sampled response of the prepared shutter packet, represented by
the common-zero-mode-carrier-removed native envelope. -/
def shutterReadout (L : ℕ) [NeZero L] (h d width R : ℝ) (M : ℕ)
    (t x : ℝ) (j : Fin 2) : ℂ :=
  nativeEnvelope L h (shutterMode M) (shutterWeights d width R M)
    (atTick h (gridSpacing L) (observedSlowTime h (R/M) t)) j (detectorSite L (R/M) x)

/-- The prepared shutter packet is propagated by the first variation of
both equations of the actual synchronous action-derived update. -/
private theorem shutter_native_action_step (L : ℕ) [NeZero L] {h : ℝ} (hs : StableBand h)
    (d width R : ℝ) (M n : ℕ) (x : ℤ) :
    let a := gridPacket L (axisMode ∘ shutterMode M) (shutterWeights d width R M)
    let y := gridLabel L (axisMode x)
    let next := fun ε : ℝ => LeanGauge.advance h (c19Bond (periodicC19Geometry L))
      (stateOfLayer (packetLine (packet L h a n) ε))
      (stateOfLayer (packetLine (packet L h a (n+1)) ε))
    (∀ j : Fin 2, HasDerivAt (fun ε => (next ε).psi y j.succ * conj (root L h 0 ^ (n+2)))
      (nativeEnvelope L h (shutterMode M) (shutterWeights d width R M) (n+2) j x) 0) ∧
    (∀ j : Fin 3, HasDerivAt (fun ε => (next ε).chi y j) 0 0) :=
  nativeEnvelope_action_step L hs (shutterMode M) (shutterWeights d width R M) n x

/-- After the illuminated interval is wide enough, a finite prepared
native packet can approach the quarter-intensity benchmark to arbitrary
accuracy on all sufficiently fine grids, at committed ticks. -/
theorem native_shutter_quarter_intensity {h t : ℝ} (hs : StableBand h) (ht : 0 < t)
    {η : ℝ} (hη : 0 < η) :
    ∃ W : ℝ, ∀ width ≥ W, ∃ (d R : ℝ) (M N : ℕ), 0 < d ∧ 0 < R ∧ 0 < M ∧
      ∀ (L : ℕ) [NeZero L], N ≤ L → ∀ j : Fin 2,
        |intensity (shutterReadout L h d width R M t 0 j) - 1 / 4| < η := by
  have hp := aperture_intensity_tendsto_quarter ht
  obtain ⟨W₀, hW₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hp (η / 2) (by positivity))
  refine ⟨max 0 W₀, fun width hw => ?_⟩
  have hw0 : 0 ≤ width := (le_max_left _ _).trans hw
  have htarget := hW₀ width ((le_max_right _ _).trans hw)
  rw [Real.dist_eq] at htarget
  have hc : Continuous (intensity : ℂ → ℝ) := continuous_norm.pow 2
  obtain ⟨δ, hδ, hδall⟩ := Metric.continuousAt_iff.mp
    (hc.continuousAt (x := apertureProfile t width 0)) (η / 2) (by positivity)
  obtain ⟨d, R, M, N, hd, hR, hM, hN⟩ := native_finite_shutter_fresnel hs ht hw0 0 hδ
  refine ⟨d, R, M, N, hd, hR, hM, fun L _ hL j => ?_⟩
  have hnear := hN L hL j
  have hdist : dist (shutterReadout L h d width R M t 0 j) (apertureProfile t width 0) < δ := by
    rw [dist_eq_norm]
    exact hnear
  have hb := hδall hdist
  rw [Real.dist_eq] at hb
  have hsum := abs_sub_le (intensity (shutterReadout L h d width R M t 0 j))
    (intensity (apertureProfile t width 0)) (1 / 4)
  linarith only [hb, htarget, hsum]

end
end Moshinsky
