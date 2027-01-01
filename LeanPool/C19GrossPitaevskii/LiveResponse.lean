/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19GrossPitaevskii.FrequencyShift
public import LeanPool.C19JeansInstability.TimeModes

/-! # Eliminating the live regulator from the two linear matter equations -/

@[expose] public section
namespace C19GrossPitaevskii

open C19Jeans C19Bogoliubov C19Core.CoarseGraining Complex
noncomputable section

/-- Radial matter coefficient after solving the live radial regulator row. -/
def radialSchur (b k d : ℝ) : ℝ := radialMinor b k d / radialDiagonal b k d

/-- Phase matter coefficient after solving the live angular regulator row. -/
def phaseSchur (b k d : ℝ) : ℝ := phaseMinor b k d / phaseDiagonal b k d

theorem radial_schur_from_row {b k d : ℝ} (hb : Background b)
    (hd : radialDiagonal b k d ≠ 0) :
    radialSchur b k d = carrierCos b * d + matterSpatial b k + 2 * occupation b -
      realMix b k ^ 2 / radialDiagonal b k d := by
  unfold radialSchur
  rw [realMix_sq hb]
  unfold radialMinor
  field_simp [hd]

theorem phase_schur_from_row {b k d : ℝ} (hb : Background b)
    (hd : phaseDiagonal b k d ≠ 0) :
    phaseSchur b k d = carrierCos b * d + matterSpatial b k -
      phaseMix b k ^ 2 / phaseDiagonal b k d := by
  unfold phaseSchur
  rw [phaseMix_sq hb]
  unfold phaseMinor
  field_simp [hd]

/-- The exact reduced matter rows, still using the native centered time parameter. -/
def matterRows (b k d : ℝ) (oddRate amplitude phase : ℂ) : Prop :=
  (radialSchur b k d : ℂ) * amplitude -
      ((carrier b).im : ℂ) * oddRate * phase = 0 ∧
    ((carrier b).im : ℂ) * oddRate * amplitude +
      (phaseSchur b k d : ℂ) * phase = 0

/-- Restore the two χ components by their native radial and angular equations. -/
def restoreRegulator (b k d : ℝ) (amplitude phase : ℂ) : Components ℂ :=
  ⟨amplitude, phase, -(realMix b k : ℂ) * amplitude / (radialDiagonal b k d : ℂ),
    -(phaseMix b k : ℂ) * phase / (phaseDiagonal b k d : ℂ)⟩

theorem modal_rows_regulator_values {b k d : ℝ} {oddRate : ℂ} {u : Components ℂ}
    (hr : radialDiagonal b k d ≠ 0) (hp : phaseDiagonal b k d ≠ 0)
    (hu : ModalRows b k d oddRate u) :
    u.chiRadial = (restoreRegulator b k d u.matterRadial u.matterAngular).chiRadial ∧
    u.chiAngular = (restoreRegulator b k d u.matterRadial u.matterAngular).chiAngular := by
  have hr' : (radialDiagonal b k d : ℂ) ≠ 0 := by exact_mod_cast hr
  have hp' : (phaseDiagonal b k d : ℂ) ≠ 0 := by exact_mod_cast hp
  unfold ModalRows at hu
  dsimp only at hu
  constructor
  · simp only [restoreRegulator]
    apply (eq_div_iff hr').mpr
    linear_combination hu.2.2.1
  · simp only [restoreRegulator]
    apply (eq_div_iff hp').mpr
    linear_combination hu.2.2.2

theorem restored_rows_iff_matter_rows {b k d : ℝ} {oddRate amplitude phase : ℂ}
    (hb : Background b) (hr : radialDiagonal b k d ≠ 0) (hp : phaseDiagonal b k d ≠ 0) :
    ModalRows b k d oddRate (restoreRegulator b k d amplitude phase) ↔
      matterRows b k d oddRate amplitude phase := by
  have hr' : (radialDiagonal b k d : ℂ) ≠ 0 := by exact_mod_cast hr
  have hp' : (phaseDiagonal b k d : ℂ) ≠ 0 := by exact_mod_cast hp
  have hrad := congrArg (fun x : ℝ => (x : ℂ)) (radial_schur_from_row hb hr)
  have hphase := congrArg (fun x : ℝ => (x : ℂ)) (phase_schur_from_row hb hp)
  push_cast at hrad hphase
  unfold ModalRows matterRows restoreRegulator
  dsimp only
  have hR : (realMix b k : ℂ) * amplitude + (radialDiagonal b k d : ℂ) *
      (-(realMix b k : ℂ) * amplitude / (radialDiagonal b k d : ℂ)) = 0 := by
    field_simp [hr']
    ring
  have hP : (phaseMix b k : ℂ) * phase + (phaseDiagonal b k d : ℂ) *
      (-(phaseMix b k : ℂ) * phase / (phaseDiagonal b k d : ℂ)) = 0 := by
    field_simp [hp']
    ring
  simp only [hR, hP, and_true, hrad, hphase]
  push_cast
  ring_nf

theorem modal_rows_reduce {b k d : ℝ} {oddRate : ℂ} {u : Components ℂ} (hb : Background b)
    (hr : radialDiagonal b k d ≠ 0) (hp : phaseDiagonal b k d ≠ 0)
    (hu : ModalRows b k d oddRate u) :
    matterRows b k d oddRate u.matterRadial u.matterAngular := by
  obtain ⟨hrc, hpc⟩ := modal_rows_regulator_values hr hp hu
  have he : restoreRegulator b k d u.matterRadial u.matterAngular = u := by
    cases u
    simp only [restoreRegulator] at hrc hpc ⊢
    rw [← hrc, ← hpc]
  exact (restored_rows_iff_matter_rows hb hr hp).mp (he.symm ▸ hu)

theorem reduced_native_determinant {b k d : ℝ}
    (hr : radialDiagonal b k d ≠ 0) (hp : phaseDiagonal b k d ≠ 0) :
    determinant b k d / (radialDiagonal b k d * phaseDiagonal b k d) =
      radialSchur b k d * phaseSchur b k d + carrierSinSq b * d * (timeFactor + d) := by
  unfold determinant radialSchur phaseSchur timeFactor
  field_simp [hr, hp]

/-- The reduction applies to the original native modal witness at each nonsingular root. -/
theorem native_mode_has_reduced_rows {b k d : ℝ} {z : ℂ} (hb : Background b)
    (hz : MultiplierLaw d z) (hdet : determinant b k d = 0)
    (hr : radialDiagonal b k d ≠ 0) (hp : phaseDiagonal b k d ≠ 0) (hm : phaseMinor b k d ≠ 0) :
    let u := eigenComponents b k d (temporalOdd d z)
    matterRows b k d (temporalOdd d z) u.matterRadial u.matterAngular ∧
    u = restoreRegulator b k d u.matterRadial u.matterAngular := by
  let u := eigenComponents b k d (temporalOdd d z)
  have h : ModalRows b k d (temporalOdd d z) u := modal_rows_of_det hb hz hdet hr hp hm
  obtain ⟨ha, hs⟩ := modal_rows_regulator_values hr hp h
  refine ⟨modal_rows_reduce hb hr hp h, ?_⟩
  cases u
  simp only [restoreRegulator] at ha hs ⊢
  rw [← ha, ← hs]

end
end C19GrossPitaevskii
