/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLtTopAuxWord

/-! # Prepared walls in scaled horizontal coordinates -/

@[expose] public noncomputable section

open MeasureTheory Filter Set

namespace AhlbergHoffman.Strict.Improvement.LinkLtTopAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- Road-frame coordinates normalized by the lattice spacing factor `n`. -/
def scaledCoords (g : RoadGeometry f) (n : ℕ+) : Plane ≃L[ℝ] (Fin 2 → ℝ) :=
  (Units.mk0 (1 / (n : ℝ)) (by positivity)) • coords g

theorem scaledCoords_apply (g : RoadGeometry f) (n : ℕ+) (X : Plane) :
    scaledCoords g n X = coords g ((1 / (n : ℝ)) • X) := by
  simp only [scaledCoords, ContinuousLinearEquiv.smul_apply, Units.val_mk0, map_smul]

theorem scaledCoords_vertex (g : RoadGeometry f) (n : ℕ+) (v : ℤ × ℤ) (i : Fin 2) :
    scaledCoords g n (toPlane v) i = coordHom g n i v := by
  rw [scaledCoords_apply]; rfl

/-- A tracked vertical road spans every transverse interval. -/
theorem tracked_wall (g : RoadGeometry f) (n : ℕ+) (j : ℤ) (φ : ℝ) (p : ParametrizedWalk)
    (hn : 2 * ‖(coords g : Plane →L[ℝ] (Fin 2 → ℝ))‖ / n ≤ (g.s : ℝ) / 1000)
    (ht : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint p u -
      (1 / (n : ℝ)) • toPlane (gridRoad g n φ (true, j)).shift - p.val.2 u • directionB g)‖ ≤
        (g.s : ℝ) / 1000) :
    (∀ u : ℝ, |scaledCoords g n (walkPoint p u) 0 - (j : ℝ) * (1 - (g.s : ℝ)^2)| ≤
      3 * ((g.s : ℝ) / 1000)) ∧
    ∀ lo hi : ℝ, ∃ uLo uHi : ℝ,
      scaledCoords g n (walkPoint p uLo) 1 ≤ lo ∧ hi ≤ scaledCoords g n (walkPoint p uHi) 1 := by
  let shift := (gridRoad g n φ (true, j)).shift
  let X := (j : ℝ) • directionA g + φ • directionB g
  have hshift : shift = latticeFloor ((n : ℝ) • X) := by simp [shift, X, gridRoad]
  have hX : coords g X 0 = (j : ℝ) * (1 - (g.s : ℝ)^2) := by
    simp only [X, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      coords_directionA, coords_directionB, Matrix.cons_val_zero, mul_zero, add_zero]
  have hround : |coordHom g n 0 shift - (j : ℝ) * (1 - (g.s : ℝ)^2)| ≤ (g.s : ℝ) / 1000 := by
    rw [hshift]
    have h := rounding_bound g n X 0
    rw [hX] at h
    exact h.trans hn
  have herr (u : ℝ) (i : Fin 2) :
      |scaledCoords g n (walkPoint p u) i - coordHom g n i shift -
        (p.val.2 u) * (![0, 1] : Fin 2 → ℝ) i| ≤ 2 * ((g.s : ℝ) / 1000) := by
    have h := (coords_bound g ((1 / (n : ℝ)) • walkPoint p u -
      (1 / (n : ℝ)) • toPlane shift - p.val.2 u • directionB g) i).trans
        (mul_le_mul_of_nonneg_left (ht u) (by norm_num : (0 : ℝ) ≤ 2))
    rw [scaledCoords_apply]
    change |coords g ((1 / (n : ℝ)) • walkPoint p u) i -
      coords g ((1 / (n : ℝ)) • toPlane shift) i - p.val.2 u * (![0, 1] : Fin 2 → ℝ) i| ≤ _
    simpa only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      coords_directionB] using h
  constructor
  · intro u
    have h := herr u 0
    simp only [Matrix.cons_val_zero, mul_zero, sub_zero] at h
    calc _ ≤ |scaledCoords g n (walkPoint p u) 0 - coordHom g n 0 shift| +
        |coordHom g n 0 shift - (j : ℝ) * (1 - (g.s : ℝ)^2)| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  · intro lo hi
    obtain ⟨uLo, huLo⟩ := ((tendsto_atBot.1 p.property.2.2.1)
      (lo - coordHom g n 1 shift - 2 * ((g.s : ℝ) / 1000))).exists
    obtain ⟨uHi, huHi⟩ := ((tendsto_atTop.1 p.property.2.2.2.1)
      (hi - coordHom g n 1 shift + 2 * ((g.s : ℝ) / 1000))).exists
    have hLo := abs_le.1 (herr uLo 1)
    have hHi := abs_le.1 (herr uHi 1)
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_one] at hLo hHi
    exact ⟨uLo, uHi, by linarith, by linarith⟩

end AhlbergHoffman.Strict.Improvement.LinkLtTopAux
