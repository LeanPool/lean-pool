/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.SpatialTrialMaps
public import LeanPool.C182DirectionalRank.U22P.ThreePocketExterior

/-! Norm error of three actual linear maps into the same exterior Hilbert
space, not independent choices for each coefficient vector. -/

@[expose] public section
noncomputable section
namespace U22P
open C182Rank MeasureTheory Set
open scoped FourierTransform
/-- The transverse orthonormal tensor family at frequency scale `1 / t^6`. -/
abbrev capFamily (d M : ℕ) {t : ℝ} (ht : 0 < t) :=
  tensorOrthonormalFamily (inv_pos.mpr (pow_pos ht 6)) M (M+1) (d+1)
/-- The product of volume measures on the transverse and normal coordinates. -/
abbrev capMeasure (d : ℕ) := (volume : Measure (TensorSpace (d+1))).prod (volume : Measure ℝ)
/-- The common exterior target map on the triad's coefficient arrays, restricted to `B`. -/
abbrev trialTarget (d M : ℕ) {t : ℝ} (ht : 0 < t) (δ C : ℝ) {R : ℝ} (hR : 0 < R)
    (B : Set (TensorSpace (d + 1) × ℝ)) :=
  commonTargetMap (capFamily d M ht) ⌊δ*R⌋₊ hR (pow_pos ht 4) (C*t^12) B
/-- The spatial trial map centered at physical normal frequency `R * p`. -/
abbrev trialWave (d M : ℕ) {t : ℝ} (ht : 0 < t) (δ C : ℝ) {R : ℝ} (hR : 0 < R) (p H : ℝ) :=
  spatialApprox (capFamily d M ht) ⌊δ*R⌋₊ ⌊t^7*R⌋₊ hR (pow_pos ht 4) (C*t^12) (p/(2*t^4)) H

theorem linear_triad_error {d M : ℕ} {t δ C R H κ : ℝ} (ht : 0 < t) (hR : 0 < R)
    {p : Fin 3 → ℝ} {B : Set (TensorSpace (d + 1) × ℝ)}
    (triad : triadRowApprox d M t δ ht C R p H B κ)
    (X : rowIndex (d + 1) M → Fin (⌊δ * R⌋₊ + 1) → ℂ) (i : Fin 3) :
    ‖restrictL2 (capMeasure d) B (trialWave d M ht δ C hR (p i) H X) -
      trialTarget d M ht δ C hR B X‖ ≤ Real.sqrt (8*Real.exp
          (-κ*R))*‖trialTarget d M ht δ C hR B X‖ := by
  let b := t^4
  let η := C*t^12
  let u := capFamily d M ht
  have hb : 0<b := pow_pos ht _
  have center : 2*b*R*(p i/(2*b))=R*p i := by field_simp
  obtain ⟨v, hv, herr⟩ := triad X i
  have ve : v = fun j => normalCropMap ⌊δ*R⌋₊ ⌊t^7*R⌋₊ hR hb η (p i/(2*b)) H (X j) := by
    funext j; apply normalCrop_unique; rw [center]; exact hv j
  rw [ve] at herr
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  rw [exterior_sq_error]
  have he := normSq_of_rep (trialTarget d M ht δ C hR B X) (f:=productTarget u X R b η)
    ((((rowField_memLp u (fun j => normalTarget_memLp (X j) hR hb η)).indicator
      (MeasurableSet.univ.prod measurableSet_Ioi).nullMeasurableSet).restrict B).coeFn_toLp)
  rw [he]; exact herr

theorem trialTarget_injective {d M : ℕ} {t δ C R S : ℝ} (ht : 0 < t) (hC : 0 ≤ C) (hR : 0 < R)
    {B : Set (TensorSpace (d + 1) × ℝ)} (cap : capExterior (d + 1) (t ^ 6) (C * t ^ 12) S B) :
    Function.Injective (trialTarget d M ht δ C hR B) :=
  target_injective _ (tensor_family_orthonormal _ _ _ _) _ hR (pow_pos ht
      4) (by positivity) B cap.2.1

end U22P
