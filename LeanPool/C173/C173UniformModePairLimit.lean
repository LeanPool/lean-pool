/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173UniformModeNoiseLimit
public import LeanPool.C173.C173StationaryModeCovariance

/-! # Stationary modal covariance from the native Gaussian rows -/

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped NNReal Topology

namespace C173

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Distinct real eigenrates of the native symmetric stiffness have
orthogonal physical coefficient vectors. -/
theorem harmonic_modes_orthogonal {K : Matrix ι ι ℝ} (hK : K.IsSymm)
    {v w : ι → ℝ} {a b : ℝ} (ha : K *ᵥ v = a • v) (hb : K *ᵥ w = b • w)
    (hne : a ≠ b) : v ⬝ᵥ w = 0 := by
  have h := Matrix.dotProduct_transpose_mulVec K v w
  rw [hK.eq, ha, hb, dotProduct_smul, dotProduct_smul, dotProduct_comm w v] at h
  simp only [smul_eq_mul] at h
  have hx : (a - b) * (v ⬝ᵥ w) = 0 := by
    linarith only [h]
  exact (mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hne)

/-- The mesh covariance between two native mode evaluations has the
stationary limit, at repeated or different dates and rates. -/
theorem uniformMode_pair_covariance_tendsto {H : ℝ≥0} (hH : 0 < H)
    {K : Matrix ι ι ℝ} (hK : K.PosDef) {T : ℝ} (hT : 0 ≤ T)
    {v w : ι → ℝ} {a b : ℝ} (hv : K *ᵥ v = a • v)
    (hw : K *ᵥ w = b • w) (hb : 0 < b)
    {s t : ℝ} (hs : s ∈ Icc 0 (H : ℝ)) (ht : t ∈ Icc 0 (H : ℝ)) :
    Tendsto (fun m ↦
      T * (v ⬝ᵥ (K⁻¹ *ᵥ w)) * (Real.exp (-a * s) * Real.exp (-b * t)) +
      ∑ j : Fin (m + 1) × ι,
        uniformModeCoeff (T := T) hH v a hs m j * uniformModeCoeff (T := T) hH w b ht m j *
        uniformStopMesh H m) atTop
      (𝓝 ((T / b) * (v ⬝ᵥ w) * Real.exp (-b * |t - s|))) := by
  have h := (tendsto_const_nhds
    (x := T * (v ⬝ᵥ (K⁻¹ *ᵥ w)) * (Real.exp (-a * s) * Real.exp (-b * t)))).add
    (uniformMode_noise_covariance_tendsto hH hT v w a b hs ht)
  convert h using 3
  rw [harmonic_inverse_eigenmode K hK w hb.ne' hw, dotProduct_smul, smul_eq_mul]
  by_cases he : a = b
  · subst a
    rw [← Real.exp_add, show -b * s + -b * t = -b * (s + t) by ring]
    symm
    calc
      _ = (v ⬝ᵥ w) * ((T / b) * Real.exp (-b * (s + t)) +
          (2 * T) * (∫ u in 0..min s t, Call27.sourceKernel b s u *
            Call27.sourceKernel b t u)) := by
          rw [div_eq_mul_inv]
          ring
      _ = _ := by rw [harmonic_stationary_mode_covariance hb]; ring
  · simp only [harmonic_modes_orthogonal hK.isHermitian.isSymm hv hw he, mul_zero, zero_mul,
    add_zero]

end
end C173
