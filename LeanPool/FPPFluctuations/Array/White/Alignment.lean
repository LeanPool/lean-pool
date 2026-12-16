/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Array.White.Regroup
public import LeanPool.FPPFluctuations.Array.Defs
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Alignment with the planar unit squares

Align the chosen orthonormal basis with the longitudinal and transverse
axes. A half-cube bump can extend by one eighth in each coordinate, so its
nonzero set lies within the closed quarter-thickening of its unit square.
-/

@[expose] public section

open IsotropicVariance IsotropicVariance.Paper Infra.WhiteNoise Set

namespace FPPFluctuations.Array

private theorem white_pt_norm_sq (x : Pt 1) :
    ‖x‖ ^ 2 = (Pt.lon x) ^ 2 + (Pt.tr x 0) ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖Pt.lon x‖ ^ 2 + ‖Pt.tr x‖ ^ 2 = _
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

/-- Interpret the two Euclidean coordinates as the paper’s planar point. -/
noncomputable def whitePlaneIso : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] Pt 1 where
  toLinearEquiv :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans <|
      (LinearEquiv.finTwoArrow ℝ ℝ).trans <|
        (LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ)
          ((PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm.toLinearEquiv)).trans <|
            (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin 1))).symm
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [white_pt_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl

/-- Move the chosen coordinate axes to the paper's longitudinal and transverse axes. -/
noncomputable def whiteAlignLinear : Pt 1 ≃ₗᵢ[ℝ] Pt 1 :=
  (coordBasis (Pt 1)).repr.trans <|
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ whiteCoordEquiv).trans whitePlaneIso

/-- The alignment as a rigid motion. -/
noncomputable def whiteAlign : Pt 1 ≃ᵃⁱ[ℝ] Pt 1 :=
  whiteAlignLinear.toAffineIsometryEquiv

theorem whiteAlign_lon (x : Pt 1) :
    Pt.lon (whiteAlign x) = coord x (whiteCoordEquiv.symm 0) := rfl

theorem whiteAlign_tr (x : Pt 1) :
    Pt.tr (whiteAlign x) 0 = coord x (whiteCoordEquiv.symm 1) := rfl

theorem whiteAlign_gridShift (v : ℤ × ℤ) (x : Pt 1) :
    whiteAlign (whiteGridShift (whiteIndexPair.symm v) x) = latticeShift v (whiteAlign x) := by
  have hv := whiteIndexPair.apply_symm_apply v
  have hv₁ := congrArg Prod.fst hv
  have hv₂ := congrArg Prod.snd hv
  simp only [whiteIndexPair_apply] at hv₁ hv₂
  change whiteAlign (whiteGridShift (whiteIndexPair.symm v) x) =
    Pt.mk (v.1 : ℝ) (EuclideanSpace.single 0 (v.2 : ℝ)) + whiteAlign x
  have hl : ∀ a b : Pt 1, Pt.lon (a + b) = Pt.lon a + Pt.lon b := fun _ _ => rfl
  have ht : ∀ a b : Pt 1, Pt.tr (a + b) 0 = Pt.tr a 0 + Pt.tr b 0 := fun _ _ => rfl
  have hext (a b : Pt 1) (ha : Pt.lon a = Pt.lon b) (hb : Pt.tr a 0 = Pt.tr b 0) :
      a = b := by
    apply (WithLp.ofLp_injective 2)
    apply Prod.ext ha
    apply (WithLp.ofLp_injective 2)
    funext j
    rw [Subsingleton.elim j 0]
    exact hb
  apply hext
  · rw [whiteAlign_lon, whiteGridShift_apply, coord_add_whiteGridVector,
      hl, whiteAlign_lon, hv₁]
    exact add_comm _ _
  · rw [whiteAlign_tr, whiteGridShift_apply, coord_add_whiteGridVector,
      ht, whiteAlign_tr, hv₂]
    simp [Pt.mk, Pt.tr, add_comm]

private theorem white_clamp_bounds {a t : ℝ} (h₁ : a - 1 / 8 ≤ t)
    (h₂ : t ≤ a + 1 + 1 / 8) :
    let s := max a (min (a + 1 - 1 / 32) t)
    s ∈ Ico a (a + 1) ∧ |t - s| ≤ 5 / 32 := by
  dsimp only
  constructor
  · exact ⟨le_max_left .., max_lt (by linarith) ((min_le_left ..).trans_lt (by linarith))⟩
  · rw [abs_le]
    constructor
    · have h : max a (min (a + 1 - 1 / 32) t) ≤ t + 5 / 32 :=
        max_le (by linarith) ((min_le_right ..).trans (by linarith))
      linarith
    · have h : t - 5 / 32 ≤ min (a + 1 - 1 / 32) t := le_min (by linarith) (by linarith)
      linarith [h.trans (le_max_right a (min (a + 1 - 1 / 32) t))]

theorem whiteAlign_mem_cthickening_of_cubeBump_ne_zero {z : Coord (Pt 1) → ℤ}
    {x : Pt 1} (h : cubeBump z x ≠ 0) :
    whiteAlign x ∈ Metric.cthickening (1 / 4) (cell (whiteCubeEquiv z).1) := by
  let i := (whiteCubeEquiv z).1
  let r := (whiteCubeEquiv z).2
  have hz := whiteIndexPair_cube_symm i r
  change whiteIndexPair (whiteCubeEquiv.symm (whiteCubeEquiv z)) = _ at hz
  rw [Equiv.symm_apply_apply, whiteIndexPair_apply, Prod.mk.injEq] at hz
  have h₁ := cubeBump_ne_zero_bounds h (whiteCoordEquiv.symm 0)
  have h₂ := cubeBump_ne_zero_bounds h (whiteCoordEquiv.symm 1)
  rw [hz.1] at h₁
  rw [hz.2] at h₂
  push_cast at h₁ h₂
  have hr₁ : (r.1 : ℝ) ≤ 1 := by exact_mod_cast (show r.1.val ≤ 1 by omega)
  have hr₂ : (r.2 : ℝ) ≤ 1 := by exact_mod_cast (show r.2.val ≤ 1 by omega)
  have hc₁ := white_clamp_bounds (a := (i.1 : ℝ)) (t := Pt.lon (whiteAlign x))
    (by rw [whiteAlign_lon]; linarith [h₁.1, show 0 ≤ (r.1 : ℝ) by positivity])
    (by rw [whiteAlign_lon]; linarith [h₁.2])
  have hc₂ := white_clamp_bounds (a := (i.2 : ℝ)) (t := Pt.tr (whiteAlign x) 0)
    (by rw [whiteAlign_tr]; linarith [h₂.1, show 0 ≤ (r.2 : ℝ) by positivity])
    (by rw [whiteAlign_tr]; linarith [h₂.2])
  let a := max (i.1 : ℝ) (min (i.1 + 1 - 1 / 32) (Pt.lon (whiteAlign x)))
  let b := max (i.2 : ℝ) (min (i.2 + 1 - 1 / 32) (Pt.tr (whiteAlign x) 0))
  let p : Pt 1 := Pt.mk a (EuclideanSpace.single 0 b)
  have hpa : Pt.lon p = a := rfl
  have hpb : Pt.tr p 0 = b := by simp [p, Pt.tr, Pt.mk]
  have hp : p ∈ cell i := by
    change Pt.lon p ∈ _ ∧ Pt.tr p 0 ∈ _
    rw [hpa, hpb]
    exact ⟨hc₁.1, hc₂.1⟩
  apply Metric.mem_cthickening_of_dist_le _ _ _ _ hp
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num), white_pt_norm_sq]
  change (Pt.lon (whiteAlign x) - Pt.lon p) ^ 2 +
    (Pt.tr (whiteAlign x) 0 - Pt.tr p 0) ^ 2 ≤ _
  rw [hpa, hpb]
  have hm₁ := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5 / 32)).2 hc₁.2
  have hm₂ := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5 / 32)).2 hc₂.2
  rw [sq_abs] at hm₁ hm₂
  linarith

end FPPFluctuations.Array
