/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

/-! Affine sections of ellipsoids, in the Euclidean coordinates of Section 2. -/

@[expose] public section

namespace OpaqueSets

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem scaleSectionSublevel (T : E ≃ₗ[ℝ] E) (P : Submodule ℝ E)
    (r : ℝ) (hr : 0 ≤ r) :
    {v : E | v ∈ P ∧ ‖T v‖ ≤ r} =
      (fun v : E => r • v) '' {v : E | v ∈ P ∧ ‖T v‖ ≤ 1} := by
  ext v
  constructor
  · rintro ⟨hv, hle⟩
    rcases eq_or_lt_of_le hr with heq | hpos
    · subst r
      have hz : T v = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      have hv0 : v = 0 := T.injective (by simpa using hz)
      exact ⟨0, ⟨P.zero_mem, by simp⟩, by simp [hv0]⟩
    · refine ⟨r⁻¹ • v, ⟨P.smul_mem _ hv, ?_⟩, by simp [smul_smul, hpos.ne']⟩
      rw [T.map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
      calc
        r⁻¹ * ‖T v‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hr)
        _ = 1 := inv_mul_cancel₀ hpos.ne'
  · rintro ⟨w, ⟨hw, hle⟩, rfl⟩
    refine ⟨P.smul_mem _ hw, ?_⟩
    rw [T.map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
    simpa using mul_le_mul_of_nonneg_left hle hr

/-- The affine section of `{x | ‖T x‖ ≤ 1}` by `y + P` has a canonical
center in this affine plane. In coordinates relative to this center the
section is the central section scaled by `sqrt (1 - ‖T c‖²)` whenever the
center lies in the ellipsoid. Radius zero covers a tangent section. The
Pythagorean identity also shows why this center minimizes the ellipsoid
norm in the whole affine plane. -/
theorem ellipsoid_section_homothety [FiniteDimensional ℝ E]
    (T : E ≃ₗ[ℝ] E) (P : Submodule ℝ E) (y : E) :
    ∃ c : E, y - c ∈ P ∧
      (∀ v ∈ P, ‖T (c + v)‖ ^ 2 = ‖T c‖ ^ 2 + ‖T v‖ ^ 2) ∧
      (‖T c‖ ≤ 1 → {v : E | v ∈ P ∧ ‖T (c + v)‖ ≤ 1} =
        (fun v : E => Real.sqrt (1-‖T c‖ ^ 2) • v) '' {v : E | v ∈ P ∧ ‖T v‖ ≤ 1}) := by
  let U := P.map T.toLinearMap
  have hp : U.starProjection (T y) ∈ U := U.starProjection_apply_mem _
  obtain ⟨d, hd, hTd⟩ := hp
  change T d = U.starProjection (T y) at hTd
  let c := y - d
  have horth (v : E) (hv : v ∈ P) : ⟪T c, T v⟫_ℝ = 0 := by
    change ⟪T (y - d), T v⟫_ℝ = 0
    rw [map_sub, hTd]
    exact Submodule.starProjection_inner_eq_zero (K := U) _ _ (Submodule.mem_map_of_mem hv)
  have hpyth (v : E) (hv : v ∈ P) : ‖T (c + v)‖ ^ 2 = ‖T c‖ ^ 2 + ‖T v‖ ^ 2 := by
    simpa only [map_add, pow_two] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth v hv)
  refine ⟨c, by simpa [c] using hd, hpyth, ?_⟩
  intro hc
  have hc2 := (sq_le_sq₀ (norm_nonneg (T c)) (zero_le_one' ℝ)).mpr hc
  have hnonneg : 0 ≤ 1 - ‖T c‖ ^ 2 := by nlinarith
  have hsqrt := Real.sq_sqrt hnonneg
  rw [← scaleSectionSublevel T P _ (Real.sqrt_nonneg _)]
  ext v
  change (v ∈ P ∧ ‖T (c + v)‖ ≤ 1) ↔ (v ∈ P ∧ ‖T v‖ ≤ Real.sqrt (1-‖T c‖ ^ 2))
  apply and_congr_right
  intro hv
  have h1 := sq_le_sq₀ (norm_nonneg (T (c + v))) (zero_le_one' ℝ)
  have h2 := sq_le_sq₀ (norm_nonneg (T v)) (Real.sqrt_nonneg (1-‖T c‖ ^ 2))
  rw [← h1, ← h2, hpyth v hv, hsqrt]
  constructor <;> intro h <;> linarith

end OpaqueSets
