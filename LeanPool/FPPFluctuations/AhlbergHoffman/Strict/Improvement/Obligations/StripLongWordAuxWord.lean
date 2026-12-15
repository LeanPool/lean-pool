/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.StripLongWordAuxGeometry

/-! Long strip word decomposition and costs. -/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.Improvement.StripLongWordAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- A microscopic edge has small abscissa increment once the scale is large. -/
theorem step_bound (g : RoadGeometry f) (n : ℕ+)
    (hn : 128 * ‖xi g‖ ≤ (n : ℝ)) (j : ℤ) (a b : ℤ × ℤ) (hab : grid.Adj a b) :
    |(xi g ((1 / (n : ℝ)) • toPlane b) - (j : ℝ)) -
      (xi g ((1 / (n : ℝ)) • toPlane a) - (j : ℝ))| ≤ 1 / 128 := by
  have heq : (xi g ((1 / (n : ℝ)) • toPlane b) - (j : ℝ)) -
      (xi g ((1 / (n : ℝ)) • toPlane a) - (j : ℝ)) =
      xi g ((1 / (n : ℝ)) • (toPlane b - toPlane a)) := by
    simp only [map_smul, map_sub, smul_eq_mul]
    ring
  rw [heq]
  have hh := (xi g).le_opNorm ((1 / (n : ℝ)) • (toPlane b - toPlane a))
  rw [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
    abs_of_pos (show 0 < 1 / (n : ℝ) by positivity), Roads.norm_toPlane_sub_of_adj hab,
    mul_one] at hh
  apply hh.trans
  have hn0 : 0 < (n : ℝ) := by positivity
  have h := (div_le_iff₀ hn0).mpr (show ‖xi g‖ ≤ (1 / 128) * (n : ℝ) by linarith only [hn])
  simpa only [div_eq_mul_inv, one_mul] using h

/-- The supporting form separates the endpoints of a trimmed word by a fixed positive amount. -/
theorem form_displacement (g : RoadGeometry f) {δ : ℝ} (hg : NearFaceEndpoints δ g)
    (hδ : ‖f.h‖ * δ ≤ 1 / 4) (a b : Plane) (j : ℤ)
    (hab : 7 / 128 ≤ abCoord g b 0 - abCoord g a 0)
    (ha : |uyCoord g a 1 - ((j : ℝ) + 7 / 16) * (g.s : ℝ)| ≤ (g.s : ℝ) / 50)
    (hb : |uyCoord g b 1 - ((j : ℝ) + 7 / 16) * (g.s : ℝ)| ≤ (g.s : ℝ) / 50) :
    1 / 50 ≤ f.h (b - a) := by
  have hs := s_bounds g
  obtain ⟨hv, hw⟩ := form_bounds hg hδ
  have hB : 0 ≤ f.h (directionB g) ∧ f.h (directionB g) ≤ 25 / 16 := by
    rw [directionB, map_add, map_smul, smul_eq_mul]
    constructor <;> nlinarith only [hv.1, hv.2, hw.1, hw.2, hs.1, hs.2]
  have hd : 15 / 16 ≤ 1 - (g.s : ℝ) ^ 2 := by nlinarith only [hs.1, hs.2]
  have hmain : (15 / 16) * (7 / 128) * (3 / 4) ≤
      ((1 - (g.s : ℝ) ^ 2) * (abCoord g b 0 - abCoord g a 0)) * f.h (frameV g) := by
    apply mul_le_mul _ hv.1 (by norm_num) (by positivity)
    exact mul_le_mul hd hab (by norm_num) (by linarith only [hd])
  have hy : -(g.s : ℝ) / 25 ≤ uyCoord g b 1 - uyCoord g a 1 := by
    have ha' := (abs_le.mp ha).2
    have hb' := (abs_le.mp hb).1
    linarith only [ha', hb']
  have herr : -(1 / 64 : ℝ) ≤ (uyCoord g b 1 - uyCoord g a 1) * f.h (directionB g) := by
    have h1 := mul_le_mul_of_nonneg_right hy hB.1
    have h2 := mul_le_mul_of_nonpos_left hB.2 (show -(g.s : ℝ) / 25 ≤ 0 by linarith only [hs.1])
    nlinarith only [h1, h2, hs.2]
  have heq : f.h (b - a) =
      ((1 - (g.s : ℝ) ^ 2) * (abCoord g b 0 - abCoord g a 0)) * f.h (frameV g) +
        (uyCoord g b 1 - uyCoord g a 1) * f.h (directionB g) := by
    rw [map_sub]
    conv_lhs =>
      arg 1
      rw [eq_uv g b, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    conv_lhs =>
      arg 2
      rw [eq_uv g a, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [heq]
  linarith only [hmain, herr]

theorem geometry_word (g : RoadGeometry f) {δ : ℝ} (hg : NearFaceEndpoints δ g)
    (hδ : ‖f.h‖ * δ ≤ 1 / 4) (n : ℕ+) (hn : 128 * ‖xi g‖ ≤ (n : ℝ))
    (φ : ℝ) (j : ℤ) (R : ℤ × ℤ → Prop)
    (hR : ∀ v, R v ↔
      (1 / 8 ≤ abCoord g ((1 / (n : ℝ)) • toPlane v) 0 - (j : ℝ) ∧
        abCoord g ((1 / (n : ℝ)) • toPlane v) 0 - (j : ℝ) ≤ 1 / 4 ∧
        |uyCoord g ((1 / (n : ℝ)) • toPlane v) 1 - ((j : ℝ) + 7 / 16) * (g.s : ℝ)| ≤
          (g.s : ℝ) / 40))
    (x y : ℤ × ℤ) (γ : grid.Walk x y)
    (hγ : IsAdmissibleCrossing g n φ j (primaryRow j false) γ)
    (hx : abCoord g ((1 / (n : ℝ)) • toPlane x) 0 ≤ (j : ℝ) + 1 / 16)
    (hy : (j : ℝ) + 15 / 16 ≤ abCoord g ((1 / (n : ℝ)) • toPlane y) 0) :
    ∃ (a b : ℤ × ℤ) (γ' : grid.Walk a b), γ'.IsPath ∧ (∀ v ∈ γ'.support, R v) ∧
      (1 / (50 * (‖f.h‖ + 1))) * (n : ℝ) ≤ (γ'.length : ℝ) ∧
        ∀ e ∈ γ'.edges, e ∈ γ.edges := by
  let q : ℤ × ℤ → ℝ := fun v => xi g ((1 / (n : ℝ)) • toPlane v) - (j : ℝ)
  have hqx : q x ≤ 5 / 32 := by dsimp only [q]; rw [xi_apply]; linarith only [hx]
  have hqy : 7 / 32 ≤ q y := by dsimp only [q]; rw [xi_apply]; linarith only [hy]
  obtain ⟨a, b, r, hr, ha, hb, hs, hsup, hed⟩ := middle_word q (5 / 32) (7 / 32) (1 / 128)
    (by norm_num) (by norm_num) (step_bound g n hn j) γ hqx hqy
  have hband : ∀ v ∈ r.support,
      |uyCoord g ((1 / (n : ℝ)) • toPlane v) 1 - ((j : ℝ) + 7 / 16) * (g.s : ℝ)| ≤ (g.s : ℝ) / 50
        := by
    intro v hv
    have hh := (hγ.1 v (hsup hv)).1
    rw [rowHeight_primaryRow] at hh
    simpa only [Bool.false_eq_true, ↓reduceIte, bandWidth] using hh
  refine ⟨a, b, r, hr, ?_, ?_, hed⟩
  · intro v hv
    apply (hR v).mpr
    have hh := hs v hv
    dsimp only [q] at hh
    rw [xi_apply] at hh
    have hpos := (s_bounds g).1
    exact ⟨by linarith only [hh.1], by linarith only [hh.2],
      (hband v hv).trans (by linarith only [hpos])⟩
  · have hd : 1 / 50 ≤ f.h (((1 / (n : ℝ)) • toPlane b) - ((1 / (n : ℝ)) • toPlane a)) := by
      apply form_displacement g hg hδ _ _ j
        (by dsimp only [q] at ha hb; rw [xi_apply] at ha hb; linarith only [ha, hb])
        (hband a r.start_mem_support) (hband b r.end_mem_support)
    have hlen := Roads.norm_toPlane_sub_le_length r b r.end_mem_support
    have hnorm := f.h.le_opNorm (((1 / (n : ℝ)) • toPlane b) - ((1 / (n : ℝ)) • toPlane a))
    have hn0 : 0 < (n : ℝ) := by positivity
    rw [← smul_sub] at hd
    rw [← smul_sub, norm_smul] at hnorm
    simp only [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (n : ℝ))] at hnorm
    have hbound : 1 / 50 ≤ ‖f.h‖ * ((1 / (n : ℝ)) * (r.length : ℝ)) := by
      apply hd.trans
      apply (le_abs_self _).trans (hnorm.trans _)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlen (by positivity)) (norm_nonneg
        _)
    have hh : (n : ℝ) ≤ 50 * ‖f.h‖ * (r.length : ℝ) := by
      have hh := mul_le_mul_of_nonneg_right hbound hn0.le
      field_simp at hh
      nlinarith only [hh]
    rw [one_div_mul_eq_div]
    apply (div_le_iff₀ (by positivity : 0 < 50 * (‖f.h‖ + 1))).mpr
    nlinarith only [hh, show (0 : ℝ) ≤ r.length by positivity]

end AhlbergHoffman.Strict.Improvement.StripLongWordAux
