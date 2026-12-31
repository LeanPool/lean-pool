/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Airy.Center
public import LeanPool.C19Airy.Profile

/-! # Resolved lattice peak measurements -/

@[expose] public section

namespace C19Airy

noncomputable section

open Ehrenfest Stage1Native.SharedAction

/-- A carrier phase drops out of the intensity readout. -/
theorem detector_error_of_amplitude {actual reference carrier : ℂ}
    (hcarrier : ‖carrier‖ = 1) :
    |‖actual‖ - ‖reference‖| ≤ ‖actual - carrier * reference‖ := by
  have h := abs_norm_sub_norm_le actual (carrier * reference)
  rwa [norm_mul, hcarrier, one_mul] at h

/-- The magnitude read by a site detector. It has the same maximizers as intensity. -/
def detector (dt : ℝ) (F : Spectrum) (n : ℕ) (i : CubicSite) : ℝ :=
  ‖packetAt dt F n i‖

/-- A reference peak and the contrast it has over points outside its window. -/
def HasLobeContrast (reference : ℝ → ℝ) (y width gap : ℝ) : Prop :=
  ∀ x, width ≤ |x - y| → reference x + gap ≤ reference y

/-- A nearby reference sample only needs to clear the error budget, rather
than coincide with the exact continuous peak. -/
theorem sampled_peak_near {Site : Type} {scan : Finset Site} {siteX : Site → ℝ}
    {actual : Site → ℝ} {reference : ℝ → ℝ} {xStar width gap err sampleLoss : ℝ}
    (contrast : HasLobeContrast reference xStar width gap)
    (error : ∀ i ∈ scan, |actual i - reference (siteX i)| ≤ err)
    {sample peak : Site} (hs : sample ∈ scan) (hp : peak ∈ scan)
    (coverage : reference xStar ≤ reference (siteX sample) + sampleLoss)
    (hpeak : ∀ i ∈ scan, actual i ≤ actual peak)
    (budget : 2 * err + sampleLoss < gap) :
    |siteX peak - xStar| < width := by
  by_contra! hout
  have hleft := (abs_le.mp (error sample hs)).1
  have hright := (abs_le.mp (error peak hp)).2
  linarith [contrast (siteX peak) hout, hpeak sample hs]

/-- Three measured peaks in a common parabolic tube have a positive second
difference once the shift is larger than the combined spatial tolerance. -/
theorem positive_sampled_second_difference {x0 x1 x2 y s v w : ℝ}
    (h0 : |x0 - (y + s ^ 2)| < w)
    (h1 : |x1 - (y + (s + v) ^ 2)| < w)
    (h2 : |x2 - (y + (s + 2 * v) ^ 2)| < w)
    (hres : 4 * w < 2 * v ^ 2) :
    0 < x2 - 2 * x1 + x0 := by
  have hcurve : (y + (s + 2 * v) ^ 2) - 2 * (y + (s + v) ^ 2) + (y + s ^ 2) = 2 * v ^ 2 := by ring
  linarith [(abs_lt.mp h0).1, (abs_lt.mp h1).2, (abs_lt.mp h2).1]

/-- The exact centered solver and the detector refer to the same spectrum.
The three coefficient-error budgets, sample coverage, and the reference
contrast suffice for positive second difference of the measured maxima. -/
theorem same_packet_tick_readout
    (dt : ℝ) (hs : StableStep dt) {axis : Fin 3}
    {F : Spectrum} (smooth : AxisSmooth axis F)
    (heven : ∀ x : Torus, Complex.normSq (F (-x)) = Complex.normSq (F x))
    {n stride : ℕ} (hstride : 0 < stride) (slowPerTick scale : ℝ)
    (hx : 0 < scale) (ht : 0 < slowPerTick)
    (scan : Finset CubicSite) (peaks samples : Fin 3 → CubicSite)
    (hp : ∀ j, peaks j ∈ scan) (hsample : ∀ j, samples j ∈ scan)
    (reference : ℝ → ℝ) (y w gap err sampleLoss : ℝ)
    (contrast : HasLobeContrast reference y w gap)
    (budget : 2 * err + sampleLoss < gap)
    (hres : 4 * w < 2 * (slowPerTick * stride) ^ 2)
    (coverage : ∀ j : Fin 3, reference y ≤
      reference (scale * (samples j axis : ℝ) -
        (slowPerTick * (n + j.val * stride)) ^ 2) + sampleLoss)
    (error : ∀ (j : Fin 3) i, i ∈ scan →
      |detector dt F (n + j.val * stride) i -
        reference (scale * (i axis : ℝ) - (slowPerTick * (n + j.val * stride)) ^ 2)| ≤ err)
    (hpeak : ∀ (j : Fin 3) i, i ∈ scan →
      detector dt F (n + j.val * stride) i ≤ detector dt F (n + j.val * stride) (peaks j)) :
    (∀ k, center axis (packetAt dt F k) = center axis (packetAt dt F 0)) ∧
    (∀ k i, packetAt dt F (k + 2) i =
      transverseStep dt (packetAt dt F k) (packetAt dt F (k + 1)) i) ∧
    0 < ((peaks 2 axis : ℝ) - 2 * (peaks 1 axis : ℝ) + (peaks 0 axis : ℝ)) /
      ((stride : ℝ) * dt) ^ 2 := by
  refine ⟨center_fixed dt hs smooth heven, packet_recurrence dt F hs, ?_⟩
  have hnear (j : Fin 3) : |scale * (peaks j axis : ℝ) -
      (y + (slowPerTick * (n + j.val * stride)) ^ 2)| < w := by
    have h := sampled_peak_near (siteX := fun i : CubicSite =>
        scale * (i axis : ℝ) - (slowPerTick * (n + j.val * stride)) ^ 2)
      contrast (error j) (hsample j) (hp j) (coverage j) (hpeak j) budget
    rwa [show scale * (peaks j axis : ℝ) - (slowPerTick * (n + j.val * stride)) ^ 2 - y =
      scale * (peaks j axis : ℝ) - (y + (slowPerTick * (n + j.val * stride)) ^ 2) by ring] at h
  have hdt : 0 < dt := hs.1
  have hstep : 0 < (stride : ℝ) * dt := mul_pos (by exact_mod_cast hstride) hdt
  have _hslow : 0 < slowPerTick * (stride : ℝ) := mul_pos ht (by exact_mod_cast hstride)
  apply div_pos _ (sq_pos_of_pos hstep)
  apply pos_of_mul_pos_left (b := scale) _ hx.le
  rw [mul_comm _ scale, mul_add, mul_sub]
  rw [show scale * (2 * (peaks 1 axis : ℝ)) = 2 * (scale * (peaks 1 axis : ℝ)) by ring]
  apply positive_sampled_second_difference (s := slowPerTick * n) (v := slowPerTick * stride)
      (y := y) (w := w) _ _ _ hres
  · simpa using hnear 0
  · convert hnear 1 using 2
    simp
    ring
  · convert hnear 2 using 2
    simp
    ring

end
end C19Airy
