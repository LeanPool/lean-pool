/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Airy.Aperture
public import LeanPool.C19Airy.Contrast
public import LeanPool.C19Airy.Detector

/-! # The explicit scan and aperture -/

@[expose] public section

namespace C19Airy

noncomputable section

open Ehrenfest Stage1Native.SharedAction

/-- Dimensionless detector cadence. The wide contrast certificate still
resolves the second difference at this cadence. -/
def airyCadence : ℝ := 4096

/-- The reference origin at three successive Airy times lies at integer
detector coordinates when the spatial scale is 1 / m. -/
def markerSite (axis : Fin 3) (m : ℕ) (j : Fin 3) : CubicSite :=
  Pi.single axis (((16777216 : ℕ) * j.val ^ 2 * m : ℕ) : ℤ)

/-- The axial site coordinate in units of the chosen packet width. -/
def markerCoordinate (axis : Fin 3) (m : ℕ) (i : CubicSite) : ℝ :=
  (i axis : ℝ) / m

theorem marker_exact (axis : Fin 3) {m : ℕ} (hm : 0 < m) (j : Fin 3) :
    markerCoordinate axis m (markerSite axis m j) = (airyCadence * j.val) ^ 2 := by
  unfold markerCoordinate markerSite airyCadence
  rw [Pi.single_eq_same]
  push_cast
  field_simp
  ring

/-- The finite scan can be any scan that includes the three calibrated
reference-origin sites. Its maxima are selected from the actual spectrum's
native readout. Only one joint amplitude-accuracy obligation remains. -/
theorem three_airy_measurements (dt : ℝ) (hd : StableStep dt)
    (axis : Fin 3) (strength : ℝ) (radius edge : Fin 3 → ℝ)
    {m stride : ℕ} (hm : 0 < m) (hn : 0 < stride)
    (scan : Finset CubicSite) (covers : ∀ j, markerSite axis m j ∈ scan)
    (gain : ℝ) (hg : 0 < gain)
    (accuracy : ∀ (j : Fin 3) i, i ∈ scan →
      |gain * detector dt (aperturePacket axis strength radius edge) (j.val * stride) i -
        ‖airyProfile (markerCoordinate axis m i - (airyCadence * j.val) ^ 2)‖| ≤ 1 / 16) :
    (∀ direction n, center direction
      (packetAt dt (aperturePacket axis strength radius edge) n) =
      center direction (packetAt dt (aperturePacket axis strength radius edge) 0)) ∧
    ∃ peaks : Fin 3 → CubicSite,
      (∀ j, peaks j ∈ scan) ∧
      (∀ (j : Fin 3) i, i ∈ scan →
        detector dt (aperturePacket axis strength radius edge) (j.val * stride) i ≤
        detector dt (aperturePacket axis strength radius edge) (j.val * stride) (peaks j)) ∧
      0 < ((peaks 2 axis : ℝ) - 2 * (peaks 1 axis : ℝ) + (peaks 0 axis : ℝ)) /
        ((stride : ℝ) * dt) ^ 2 := by
  let F := aperturePacket axis strength radius edge
  have scanNonempty : scan.Nonempty := ⟨markerSite axis m 0, covers 0⟩
  have existsPeak (j : Fin 3) : ∃ p ∈ scan, ∀ i ∈ scan,
      detector dt F (j.val * stride) i ≤ detector dt F (j.val * stride) p :=
    Finset.exists_max_image scan (detector dt F (j.val * stride)) scanNonempty
  choose peaks hp hpeak using existsPeak
  refine ⟨fun direction n => aperture_packet_center dt hd axis direction strength radius edge n,
    peaks, hp, hpeak, ?_⟩
  have hnear (j : Fin 3) :
      |markerCoordinate axis m (peaks j) - (airyCadence * j.val) ^ 2| < 4194304 := by
    by_contra! hoff
    have href := airy_lobe_contrast hoff
    have hl := accuracy j (markerSite axis m j) (covers j)
    rw [marker_exact axis hm, sub_self] at hl
    have hl' := (abs_le.mp hl).1
    have hr := (abs_le.mp (accuracy j (peaks j) (hp j))).2
    have hpeak' := mul_le_mul_of_nonneg_left (hpeak j (markerSite axis m j) (covers j)) hg.le
    dsimp [F] at hpeak'
    linarith
  have hacc : 0 < markerCoordinate axis m (peaks 2) -
       2 * markerCoordinate axis m (peaks 1) + markerCoordinate axis m (peaks 0) := by
    apply positive_sampled_second_difference (y := 0) (s := 0) (v := airyCadence)
      (w := 4194304) _ _ _ (by norm_num [airyCadence])
    · simpa using hnear 0
    · simpa using hnear 1
    · convert hnear 2 using 2
      norm_num [mul_comm]
  unfold markerCoordinate at hacc
  rw [← mul_div_assoc, ← sub_div, ← add_div] at hacc
  exact div_pos ((div_pos_iff_of_pos_right (by exact_mod_cast hm)).mp hacc)
    (sq_pos_of_pos (mul_pos (by exact_mod_cast hn) hd.1))

/-- Explicit scale proposed for the analytic amplitude estimate. The much
narrower transverse window controls transverse dispersion at the same ticks. -/
def witnessScale : ℕ := 10 ^ 20

/-- The native step size for the explicit three-sample packet. -/
def witnessDt : ℝ := 19 / (6 * (witnessScale : ℝ))

/-- The number of native updates between adjacent detector observations. -/
def witnessStride : ℕ := 4096 * witnessScale ^ 3

/-- The radian widths of the flat part of the explicit aperture. -/
def witnessRadius (a : Fin 3) : ℝ :=
  if a = 0 then 65536 / (witnessScale : ℝ) else 1 / (witnessScale : ℝ) ^ 2

/-- The radian widths where the explicit aperture reaches zero in the sine chart. -/
def witnessEdge (a : Fin 3) : ℝ :=
  if a = 0 then (65536 + 1 / 1024) / (witnessScale : ℝ)
  else (1 + 1 / 10 ^ 12) / (witnessScale : ℝ) ^ 2

/-- The single prepared spectrum used for the center and three detector samples. -/
def witnessPacket : Spectrum :=
  aperturePacket 0 ((witnessScale : ℝ) ^ 3 / 3) witnessRadius witnessEdge

theorem witness_stable : StableStep witnessDt :=
  step_stable_small _ (by norm_num [witnessDt, witnessScale])
    (by norm_num [witnessDt, witnessScale])

theorem witness_aperture_margin (a : Fin 3) : witnessRadius a ^ 2 < witnessEdge a ^ 2 := by
  fin_cases a <;> norm_num [witnessRadius, witnessEdge, witnessScale]

theorem witness_center (direction : Fin 3) (n : ℕ) :
    center direction (packetAt witnessDt witnessPacket n) =
      center direction (packetAt witnessDt witnessPacket 0) :=
  aperture_packet_center witnessDt witness_stable 0 direction _ _ _ n

theorem witness_exact_cadence (j : Fin 3) :
    (6 / 19 : ℝ) * witnessDt * (j.val * witnessStride : ℕ) / (witnessScale : ℝ) ^ 2 =
      airyCadence * j.val := by
  unfold witnessDt witnessStride airyCadence witnessScale
  push_cast
  norm_num
  ring

/-- The finite set of sites used for all three axial peak measurements. -/
def witnessScan : Finset CubicSite :=
  (Finset.Icc (0 : ℤ) (67108864 * (witnessScale : ℤ))).image (Pi.single (0 : Fin 3))

theorem witness_scan_site (j : Fin 3) : markerSite 0 witnessScale j ∈ witnessScan := by
  apply Finset.mem_image.mpr
  refine ⟨_, ?_, rfl⟩
  apply Finset.mem_Icc.mpr
  fin_cases j <;> norm_num [witnessScale]

theorem witness_scan_bound (i : CubicSite) (hi : i ∈ witnessScan) :
    |markerCoordinate 0 witnessScale i| ≤ 100663296 := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hi
  have hs' := Finset.mem_Icc.mp hs
  have hz : 0 ≤ (s : ℝ) := by exact_mod_cast hs'.1
  have hb : (s : ℝ) ≤ 67108864 * (witnessScale : ℝ) := by exact_mod_cast hs'.2
  have hm : (0 : ℝ) < witnessScale := by norm_num [witnessScale]
  unfold markerCoordinate
  rw [Pi.single_eq_same, abs_of_nonneg (div_nonneg hz hm.le)]
  apply (div_le_iff₀ hm).mpr
  exact hb.trans (mul_le_mul_of_nonneg_right (by norm_num) hm.le)

/-- Only the native lift of the single aperture needs a remaining estimate.
The continuum cutoff, native detector scan, fixed center and acceleration
criteria in this application all have explicit numerical values. -/
theorem witness_reduces_to_native_cutoff (gain : ℝ) (hg : 0 < gain)
    (hmatch : ∀ (j : Fin 3) i, i ∈ witnessScan →
      |gain * detector witnessDt witnessPacket (j.val * witnessStride) i -
        ‖freeTruncation 65536 (-(airyCadence * j.val)) (markerCoordinate 0 witnessScale i)‖| ≤
        1 / 32) :
    ∃ peaks : Fin 3 → CubicSite,
      (∀ j, peaks j ∈ witnessScan) ∧
      (∀ (j : Fin 3) i, i ∈ witnessScan →
        detector witnessDt witnessPacket (j.val * witnessStride) i ≤
        detector witnessDt witnessPacket (j.val * witnessStride) (peaks j)) ∧
      0 < ((peaks 2 (0 : Fin 3) : ℝ) - 2 * (peaks 1 (0 : Fin 3) : ℝ) +
        (peaks 0 (0 : Fin 3) : ℝ)) / ((witnessStride : ℝ) * witnessDt) ^ 2 := by
  have hw : ∀ (j : Fin 3) i, i ∈ witnessScan →
      |gain * detector witnessDt witnessPacket (j.val * witnessStride) i -
        ‖airyProfile (markerCoordinate 0 witnessScale i - (airyCadence * j.val) ^ 2)‖| ≤ 1
            / 16 := by
    intro j i hi
    have ht : 0 ≤ airyCadence * (j.val : ℝ) := by unfold airyCadence; positivity
    have ht' : airyCadence * (j.val : ℝ) ≤ 8192 := by fin_cases j <;> norm_num [airyCadence]
    have hcut := explicit_cutoff_readout ht ht' (witness_scan_bound i hi)
    have h := abs_sub_le (gain * detector witnessDt witnessPacket (j.val * witnessStride) i)
      ‖freeTruncation 65536 (-(airyCadence * j.val)) (markerCoordinate 0 witnessScale i)‖
      ‖airyProfile (markerCoordinate 0 witnessScale i - (airyCadence * j.val) ^ 2)‖
    linarith [hmatch j i hi]
  exact (three_airy_measurements witnessDt witness_stable 0 _ witnessRadius witnessEdge
    (by norm_num [witnessScale]) (by norm_num [witnessStride, witnessScale])
    witnessScan witness_scan_site gain hg hw).2

end
end C19Airy
