/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.StripLongWordAuxCount
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Geometry

/-! Transverse geometry of long strip crossings. -/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.Improvement.StripLongWordAux

variable {μ : PlaneNorm} {f : FlatFace μ}

theorem s_bounds (g : RoadGeometry f) : 0 < (g.s : ℝ) ∧ (g.s : ℝ) < 1 / 4 := by
  constructor
  · exact_mod_cast g.s_pos
  · have h := (Rat.cast_lt (K := ℝ)).mpr g.s_lt
    push_cast at h
    exact h

/-- Longitudinal oblique coordinate associated with the road geometry. -/
def xi (g : RoadGeometry f) : Plane →L[ℝ] ℝ :=
  (1 - (g.s : ℝ) ^ 2)⁻¹ •
    ((ContinuousLinearMap.proj 0).comp g.frame.toContinuousLinearMap -
      (g.s : ℝ) • (ContinuousLinearMap.proj 1).comp g.frame.toContinuousLinearMap)

theorem xi_apply (g : RoadGeometry f) (x : Plane) : xi g x = abCoord g x 0 := by
  simp only [xi, smul_apply, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    ContinuousLinearEquiv.coe_coe, abCoord, Matrix.cons_val_zero, div_eq_mul_inv]
  ring

/-- Reconstruction in the wall coordinates. -/
theorem eq_uv (g : RoadGeometry f) (x : Plane) :
    x = ((1 - (g.s : ℝ) ^ 2) * abCoord g x 0) • frameV g + uyCoord g x 1 • directionB g := by
  have hs := s_bounds g
  have hd : 1 - (g.s : ℝ) ^ 2 ≠ 0 := by nlinarith only [hs.1, hs.2]
  have hy : uyCoord g x 1 = g.frame x 1 := by
    simp only [uyCoord, abCoord, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  have hx : (1 - (g.s : ℝ) ^ 2) * abCoord g x 0 = g.frame x 0 - (g.s : ℝ) * g.frame x 1 := by
    simp only [abCoord, Matrix.cons_val_zero]
    exact mul_div_cancel₀ _ hd
  rw [hy, hx, directionB]
  conv_lhs => rw [eq_frame_coords g x]
  module

/-- Bounds on the supporting form hold in either orientation of the endpoint neighborhood. -/
theorem form_bounds {δ : ℝ} {g : RoadGeometry f} (hg : NearFaceEndpoints δ g)
    (hδ : ‖f.h‖ * δ ≤ 1 / 4) :
    (3 / 4 ≤ f.h (frameV g) ∧ f.h (frameV g) ≤ 5 / 4) ∧
    (3 / 4 ≤ f.h (frameW g) ∧ f.h (frameW g) ≤ 5 / 4) := by
  have hend := Roads.face_form_endpoints f
  have key : ∀ v a : Plane, f.h a = 1 → ‖v - a‖ ≤ δ →
      3 / 4 ≤ f.h v ∧ f.h v ≤ 5 / 4 := by
    intro v a ha hv
    have hh := (f.h.le_opNorm (v - a)).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    rw [map_sub, ha, Real.norm_eq_abs] at hh
    have hh' := abs_le.mp hh
    constructor <;> linarith only [hh'.1, hh'.2, hδ]
  rcases hg with h | h
  · exact ⟨key _ _ hend.1 h.1, key _ _ hend.2 h.2⟩
  · exact ⟨key _ _ hend.2 h.1, key _ _ hend.1 h.2⟩

/-- The strip count, with constants independent of its slope and translation. -/
theorem geometry_count (g : RoadGeometry f) {δ K : ℝ} (hg : NearFaceEndpoints δ g)
    (hK : 1 ≤ K) (hcols : ‖f.a‖ + ‖f.b‖ + 2 * δ ≤ K / 2)
    (n : ℕ+) (hn : 1 ≤ (g.s : ℝ) * (n : ℝ)) (j : ℤ) (R : ℤ × ℤ → Prop)
    (hR : ∀ v, R v ↔
      (1 / 8 ≤ abCoord g ((1 / (n : ℝ)) • toPlane v) 0 - (j : ℝ) ∧
        abCoord g ((1 / (n : ℝ)) • toPlane v) 0 - (j : ℝ) ≤ 1 / 4 ∧
        |uyCoord g ((1 / (n : ℝ)) • toPlane v) 1 - ((j : ℝ) + 7 / 16) * (g.s : ℝ)| ≤
          (g.s : ℝ) / 40)) :
    ∃ V : Finset (ℤ × ℤ), (∀ v, v ∈ V ↔ R v) ∧
      (V.card : ℝ) ≤ 3 * (4 * K + 2) ^ 2 * ((g.s : ℝ) * (n : ℝ) ^ 2 + (n : ℝ)) := by
  have hs := s_bounds g
  have hnorm := (frameV_norm_add_frameW_norm_le hg).trans hcols
  have hv : ‖frameV g‖ ≤ K := by linarith only [hnorm, norm_nonneg (frameW g), hK]
  have hw : ‖directionB g‖ ≤ K := by
    rw [directionB]
    calc
      _ ≤ ‖frameW g‖ + ‖(g.s : ℝ) • frameV g‖ := norm_add_le _ _
      _ = ‖frameW g‖ + (g.s : ℝ) * ‖frameV g‖ := by rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos hs.1]
      _ ≤ K := by nlinarith only [hnorm, hs.2, norm_nonneg (frameV g), norm_nonneg (frameW g), hK]
  let d : ℝ := 1 - (g.s : ℝ) ^ 2
  have hd : 0 < d ∧ d ≤ 1 := by
    dsimp only [d]
    constructor <;> nlinarith only [hs.1, hs.2, sq_nonneg (g.s : ℝ)]
  have hv' : ‖d • frameV g‖ ≤ K := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd.1]
    exact (mul_le_mul_of_nonneg_right hd.2 (norm_nonneg _)).trans (by simpa using hv)
  let z : Plane := ((n : ℝ) * (j : ℝ) * d) • frameV g +
    ((n : ℝ) * (((j : ℝ) + 7 / 16) * (g.s : ℝ))) • directionB g
  apply count_strip (d • frameV g) (directionB g) z K (g.s : ℝ) (n : ℝ)
    hK hv' hw hs.1 (by linarith only [hs.2]) hn R
  intro a ha
  have ha' := (hR a).mp ha
  let x : Plane := (1 / (n : ℝ)) • toPlane a
  refine ⟨abCoord g x 0 - (j : ℝ), uyCoord g x 1 - ((j : ℝ) + 7 / 16) * (g.s : ℝ),
    by linarith only [ha'.1], by linarith only [ha'.2.1],
    ha'.2.2.trans (by linarith only [hs.1]), ?_⟩
  have heq : toPlane a = (n : ℝ) • x := by
    dsimp only [x]
    rw [smul_smul, mul_one_div_cancel (show (n : ℝ) ≠ 0 by positivity), one_smul]
  conv_lhs => rw [heq, eq_uv g x]
  dsimp only [z, d]
  module

end AhlbergHoffman.Strict.Improvement.StripLongWordAux
