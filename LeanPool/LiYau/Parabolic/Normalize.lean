/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.Principal

/-! # Normalizing a space-time covector by parabolic dilations -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
namespace LiYau.VectorForm.Parabolic
noncomputable section
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => ℝ × X
local notation "J" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "Q" => ModelWithCorners.prod S J
variable {Y : ι → Field 𝓘(ℝ, X) X}
local notation "P" => ℝ × (X →L[ℝ] ℝ)
variable {f g : (ℝ × X) → ℂ} {p : ℝ × (X →L[ℝ] ℝ)} {r : ℝ}

/-- The time and space components of a space-time covector. -/
def split (l : (D) →L[ℝ] ℝ) : P :=
  (l (1,0),l.comp (ContinuousLinearMap.inr ℝ ℝ X))

/-- The parabolic radius with weight two on the time frequency and weight one on spatial
frequencies. -/
def radius (l : (D) →L[ℝ] ℝ) : ℝ := √(|(split l).1| + ‖(split l).2‖^2)

/-- The frequency direction obtained by dividing out the parabolic radius with the matching
weights. -/
def normalize (l : (D) →L[ℝ] ℝ) : P :=
  ((split l).1 / (radius l)^2,(radius l)⁻¹ • (split l).2)

theorem radius_sq (l : (D) →L[ℝ] ℝ) :
    radius l ^ 2 = |(split l).1| + ‖(split l).2‖^2 :=
  Real.sq_sqrt (by positivity)

theorem normalized {l : (D) →L[ℝ] ℝ} (h : 0 < radius l) :
    normalize l ∈ directions X := by
  change |(split l).1 / (radius l)^2| + ‖(radius l)⁻¹ • (split l).2‖^2 = 1
  rw [abs_div,abs_of_pos (by positivity : 0 < radius l ^ 2),norm_smul,
    Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (radius l)⁻¹),mul_pow,inv_pow,← div_eq_inv_mul,
    ← add_div,radius_sq,div_self (by rw [← radius_sq];positivity)]

theorem recover {l : (D) →L[ℝ] ℝ} (h : 0 < radius l) :
    phase (normalize l) (radius l) = l := by
  apply ContinuousLinearMap.ext
  intro z
  have t : z.1 * (split l).1 + (split l).2 z.2 = l z := by
    change z.1 • l (1,0) + l (0,z.2) = l z
    rw [← map_smul,← map_add]
    simp
  rw [← t]
  simp [phase,normalize,smul_eq_mul]
  field_simp

theorem norm_split (l : (D) →L[ℝ] ℝ) :
    ‖l‖ ≤ 2 * (1 + radius l ^ 2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have a : l z = z.1 • (split l).1 + (split l).2 z.2 := by
    change l z = z.1 • l (1,0) + l (0,z.2)
    rw [← map_smul,← map_add]
    simp
  rw [a,radius_sq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  calc
    _ ≤ ‖z‖ * ‖(split l).1‖ + ‖(split l).2‖ * ‖z‖ :=
      add_le_add (by gcongr; exact norm_fst_le z)
        (((split l).2.le_opNorm _).trans (by gcongr; exact norm_snd_le z))
    _ = (|(split l).1| + ‖(split l).2‖) * ‖z‖ := by rw [Real.norm_eq_abs]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      nlinarith [abs_nonneg (split l).1,sq_nonneg (‖(split l).2‖ - 1)]

end
end LiYau.VectorForm.Parabolic
