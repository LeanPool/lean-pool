/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferBlockWalkGeometryAuxPieces

/-!
Extension of vertex band and drawdown bounds to the affine interpolation `AnyWalk.pos`.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.OfferBlockWalkGeometryAux

open WallStripAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- Affine interpolation between the real values `a` and `b` at parameter `t`. -/
noncomputable def blend (t a b : ℝ) : ℝ := (1 - t) * a + t * b

theorem blend_le {t a b c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : a ≤ c) (hb : b ≤ c) :
    blend t a b ≤ c := by
  have h1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.2 ht1)
  have h2 := mul_le_mul_of_nonneg_left hb ht0
  unfold blend
  nlinarith only [h1, h2]

theorem le_blend {t a b c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : c ≤ a) (hb : c ≤ b) :
    c ≤ blend t a b := by
  have h1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.2 ht1)
  have h2 := mul_le_mul_of_nonneg_left hb ht0
  unfold blend
  nlinarith only [h1, h2]

theorem blend_draw_same {t u a b B : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ 1)
    (hB : 0 ≤ B) (hab : a ≤ b + B) : blend t a b ≤ blend u a b + B := by
  have h1 := mul_le_mul_of_nonneg_left hab (sub_nonneg.2 htu)
  have h2 := mul_le_mul_of_nonneg_right (show u - t ≤ 1 by linarith) hB
  unfold blend
  nlinarith only [h1, h2]

theorem pos_coord (g : RoadGeometry f) (n : ℕ+) (w : AnyWalk) (y : ℝ) (i : Fin 2) :
    abCoord g ((1 / (n : ℝ)) • w.pos y) i =
      blend (y - ⌊y⌋₊) (coord g n i (w.2.2.getVert ⌊y⌋₊))
        (coord g n i (w.2.2.getVert (⌊y⌋₊ + 1))) := by
  simp only [AnyWalk.pos, smul_add, smul_smul, abCoord_add, abCoord_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, coord, blend]
  ring

theorem bounds_real (g : RoadGeometry f) (n : ℕ+) {B : ℝ} {w : AnyWalk}
    (hB : 0 ≤ B) (hw : Bounds (coord g n 0) (coord g n 1) B w) :
    (∀ y : ℝ, 0 ≤ y → |abCoord g ((1 / (n : ℝ)) • w.pos y) 1| ≤ B) ∧
    (∀ y z : ℝ, 0 ≤ y → y ≤ z →
      abCoord g ((1 / (n : ℝ)) • w.pos y) 0 ≤ abCoord g ((1 / (n : ℝ)) • w.pos z) 0 + B) := by
  constructor
  · intro y hy
    rw [pos_coord, abs_le]
    have ht0 := sub_nonneg.2 (Nat.floor_le hy)
    have ht1 : y - (⌊y⌋₊ : ℝ) ≤ 1 := by have := Nat.lt_floor_add_one y; linarith
    have h1 := abs_le.1 (hw.1 ⌊y⌋₊)
    have h2 := abs_le.1 (hw.1 (⌊y⌋₊ + 1))
    exact ⟨le_blend ht0 ht1 h1.1 h2.1, blend_le ht0 ht1 h1.2 h2.2⟩
  · intro y z hy hyz
    rw [pos_coord, pos_coord]
    have hz := hy.trans hyz
    have ht0 := sub_nonneg.2 (Nat.floor_le hy)
    have ht1 : y - (⌊y⌋₊ : ℝ) ≤ 1 := by have := Nat.lt_floor_add_one y; linarith
    have hu0 := sub_nonneg.2 (Nat.floor_le hz)
    have hu1 : z - (⌊z⌋₊ : ℝ) ≤ 1 := by have := Nat.lt_floor_add_one z; linarith
    have hfl := Nat.floor_mono hyz
    by_cases he : ⌊y⌋₊ = ⌊z⌋₊
    · rw [← he]
      exact blend_draw_same ht0 (by linarith) (by simpa only [he] using hu1) hB (hw.2 _ _
        (Nat.le_succ _))
    · have hij : ⌊y⌋₊ + 1 ≤ ⌊z⌋₊ := by omega
      have hfirst : coord g n 0 (w.2.2.getVert ⌊y⌋₊) ≤
          blend (z - ⌊z⌋₊) (coord g n 0 (w.2.2.getVert ⌊z⌋₊))
            (coord g n 0 (w.2.2.getVert (⌊z⌋₊ + 1))) + B := by
        have h := le_blend hu0 hu1 (hw.2 _ _ hfl) (hw.2 _ _ (by omega : ⌊y⌋₊ ≤ ⌊z⌋₊ + 1))
        dsimp only [blend] at h ⊢
        nlinarith only [h]
      have hsecond : coord g n 0 (w.2.2.getVert (⌊y⌋₊ + 1)) ≤
          blend (z - ⌊z⌋₊) (coord g n 0 (w.2.2.getVert ⌊z⌋₊))
            (coord g n 0 (w.2.2.getVert (⌊z⌋₊ + 1))) + B := by
        have h := le_blend hu0 hu1 (hw.2 _ _ hij) (hw.2 _ _ (by omega : ⌊y⌋₊ + 1 ≤ ⌊z⌋₊ + 1))
        dsimp only [blend] at h ⊢
        nlinarith only [h]
      exact blend_le ht0 ht1 hfirst hsecond

theorem pos_zero (w : AnyWalk) : w.pos 0 = toPlane w.start := by
  simp [AnyWalk.pos, AnyWalk.start]

theorem pos_length (w : AnyWalk) : w.pos (w.length : ℝ) = toPlane w.finish := by
  simp [AnyWalk.pos, AnyWalk.length, AnyWalk.finish]

end AhlbergHoffman.Strict.Improvement.OfferBlockWalkGeometryAux
