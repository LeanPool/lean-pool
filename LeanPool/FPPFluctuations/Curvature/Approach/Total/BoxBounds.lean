/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Total.Grid
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Move

/-! Bounds placing each shifted box in the region covered by the layer-end estimate. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem encounter_shifted_box_bounds (μ : PtNorm 1) (t : ℝ) (ht : |t| ≤ 5 / 4)
    {L ρ D : ℕ} (hρ : 0 < ρ) (hD : 0 < D) (i h : ℤ)
    (X Y : ℝ) (hi : |((i * L : ℤ) : ℝ)| ≤ X) (hh : |(h : ℝ)| ≤ Y)
    (hD' : (D : ℝ) ≤ scaleW μ (ρ * L) t) (v : Vertex 1)
    (hv : v ∈ approachBox μ t L ρ (encounterGridPoint t L ρ D i h).1
      (encounterGridPoint t L ρ D i h).2) :
    |(v.1 : ℝ)| ≤ X + 4 * (ρ * L) ∧
      |(v.2 0 : ℝ)| ≤ Y + 5 * (ρ * L) + 5 * scaleW μ (ρ * L) t := by
  let z := encounterGridPoint t L ρ D i h
  let o := cutSite L i h
  let r : ℝ := ρ * L
  let W := scaleW μ r t
  have hc : z.1 = encounterGridCut ρ i := rfl
  have hh' := encounterGridCut_bounds hρ i
  rw [← hc] at hh'
  obtain ⟨hl, hu, hoff⟩ := hv
  change z.1 * (L : ℤ) ≤ v.1 at hl
  change v.1 ≤ (z.1 + (ρ : ℤ)) * L at hu
  have h₁ : i * (L : ℤ) ≤ v.1 :=
    (mul_le_mul_of_nonneg_right (by omega : i ≤ z.1) (Int.natCast_nonneg L)).trans hl
  have h₂ : v.1 ≤ (i + 4 * (ρ : ℤ)) * L := hu.trans
    (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg L))
  have hcol : |((v.1 : ℝ) - o.1)| ≤ 4 * r := by
    have hl' : ((i * (L : ℤ) : ℤ) : ℝ) ≤ v.1 := by exact_mod_cast h₁
    have hu' : (v.1 : ℝ) ≤ (((i + 4 * (ρ : ℤ)) * L : ℤ) : ℝ) := by exact_mod_cast h₂
    change |(v.1 : ℝ) - (((i * L : ℤ)) : ℝ)| ≤ _
    dsimp [r]
    push_cast at hl' hu' ⊢
    have hr : 0 ≤ (ρ : ℝ) * L := by positivity
    exact abs_le.mpr ⟨by linarith only [hl', hr], by linarith only [hu']⟩
  have hround := encounterGridPoint_rounding t L ρ hD i h
  have hwin : |lineOffset t 0 (v - o)| ≤ 5 * W :=
    (encounter_abs_lineOffset_le t hoff hround).trans (by linarith only [hD', sq_nonneg (scaleR μ r
      t)])
  have htilt : |t * ((v.1 : ℝ) - o.1)| ≤ 5 * r := by
    rw [abs_mul]
    exact (mul_le_mul ht hcol (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  refine ⟨?_, ?_⟩
  · have H := (abs_add_le ((v.1 : ℝ) - o.1) (o.1 : ℝ)).trans (add_le_add hcol hi)
    rwa [sub_add_cancel, add_comm] at H
  · have hrep : (v.2 0 : ℝ) = lineOffset t 0 (v - o) + (t * ((v.1 : ℝ) - o.1) + h) := by
      simp only [lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub, o, cutSite,
        vtx]
      ring
    rw [hrep]
    exact (abs_add_le ..).trans ((add_le_add hwin
      ((abs_add_le ..).trans (add_le_add htilt hh))).trans_eq (by ring))

end FPPCurvature
