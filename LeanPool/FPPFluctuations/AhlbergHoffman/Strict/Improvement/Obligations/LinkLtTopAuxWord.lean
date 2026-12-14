/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLtTopAuxBasic

/-! # A periodic lattice approximation to any horizontal segment -/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.Improvement.LinkLtTopAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- One sheared coordinate of the rescaled lattice point, as an additive homomorphism. -/
def coordHom (g : RoadGeometry f) (n : ℕ+) (i : Fin 2) : (ℤ × ℤ) →+ ℝ where
  toFun v := (coords g ((1 / (n : ℝ)) • toPlane v)) i
  map_zero' := by
    have h0 : toPlane (0 : ℤ × ℤ) = 0 := by ext j; fin_cases j <;> simp [toPlane]
    simp only [h0, smul_zero, map_zero, Pi.zero_apply]
  map_add' v w := by simp [toPlane_add_lattice]

theorem coordHom_apply (g : RoadGeometry f) (n : ℕ+) (i : Fin 2) (v : ℤ × ℤ) :
    coordHom g n i v = coords g (toPlane v) i / n := by
  simp [coordHom, div_eq_mul_inv, mul_comm]

/-- Rounding a macroscopic point costs at most two lattice units in Euclidean norm. -/
theorem rounding_bound (g : RoadGeometry f) (n : ℕ+) (X : Plane) (i : Fin 2) :
    |coordHom g n i (latticeFloor ((n : ℝ) • X)) - coords g X i| ≤
      2 * ‖(coords g : Plane →L[ℝ] (Fin 2 → ℝ))‖ / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have he : (1 / (n : ℝ)) • toPlane (latticeFloor ((n : ℝ) • X)) - X =
      (1 / (n : ℝ)) • (toPlane (latticeFloor ((n : ℝ) • X)) - (n : ℝ) • X) := by
    rw [smul_sub, smul_smul, one_div, inv_mul_cancel₀ hn.ne', one_smul]
  change |coords g ((1 / (n : ℝ)) • toPlane (latticeFloor ((n : ℝ) • X))) i - coords g X i| ≤ _
  rw [← Pi.sub_apply, ← map_sub, he, map_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos (one_div_pos.2 hn)]
  have h := (coords g : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm
    (toPlane (latticeFloor ((n : ℝ) • X)) - (n : ℝ) • X)
  have h' : |coords g (toPlane (latticeFloor ((n : ℝ) • X)) - (n : ℝ) • X) i| ≤
      2 * ‖(coords g : Plane →L[ℝ] (Fin 2 → ℝ))‖ := by
    calc _ ≤ ‖coords g (toPlane (latticeFloor ((n : ℝ) • X)) - (n : ℝ) • X)‖ := by
              simpa using norm_le_pi_norm (coords g (toPlane (latticeFloor ((n : ℝ) • X)) - (n : ℝ)
                • X)) i
      _ ≤ _ := h.trans (by
        have hc := norm_nonneg (coords g : Plane →L[ℝ] (Fin 2 → ℝ))
        nlinarith [WallStripAux.norm_toPlane_latticeFloor_sub_le ((n : ℝ) • X)])
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using mul_le_mul_of_nonneg_left h' (one_div_pos.2
    hn).le

/-- One constant works for every translate and every length of horizontal segment. -/
theorem horizontal_word (g : RoadGeometry f) :
    ∃ R : ℝ, 0 < R ∧ ∀ (n : ℕ+) (L H y : ℝ), L ≤ H →
      ∃ (a b : ℤ × ℤ) (γ : grid.Walk a b),
        WordBounds (coordHom g n 0) L H (R / n) γ ∧
        (∀ v ∈ γ.support, |coordHom g n 1 v - y| ≤ R / n) ∧
        coordHom g n 0 a ≤ L + R / n ∧ H - R / n ≤ coordHom g n 0 b := by
  obtain ⟨q, z, hz⟩ := Strict.Roads.exists_lattice_multiple (g.rational_basis 0)
  obtain ⟨δ, _⟩ := exists_walk_length_eq (0 : ℤ × ℤ) z
  let C := ‖(coords g : Plane →L[ℝ] (Fin 2 → ℝ))‖
  let E := C * δ.length
  let R := E + 2 * C + q + 1
  have hC : 0 ≤ C := norm_nonneg _
  have hE : 0 ≤ E := mul_nonneg hC (Nat.cast_nonneg _)
  have hq : (0 : ℝ) < q := by exact_mod_cast q.pos
  have hR : 0 < R := by dsimp [R]; linarith
  refine ⟨R, hR, ?_⟩
  intro n L H y hLH
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  let X := (coords g).symm ![L, y]
  let a := latticeFloor ((n : ℝ) • X)
  let m := ⌈(H - L) * (n : ℝ) / q⌉₊
  have hround (i : Fin 2) : |coordHom g n i a - (![L, y] : Fin 2 → ℝ) i| ≤ 2 * C / n := by
    simpa only [a, X, ContinuousLinearEquiv.apply_symm_apply] using rounding_bound g n X i
  have hUa : L - 2 * C / n ≤ coordHom g n 0 a ∧ coordHom g n 0 a ≤ L + 2 * C / n := by
    have h := abs_le.1 (hround 0)
    simp only [Matrix.cons_val_zero] at h
    constructor <;> linarith
  have hYa : |coordHom g n 1 a - y| ≤ 2 * C / n := by
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using hround 1
  have hm0 : 0 ≤ (H - L) * (n : ℝ) / q := by positivity
  have hm1 : (H - L) ≤ (m : ℝ) * ((q : ℝ) / n) := by
    have h := Nat.le_ceil ((H - L) * (n : ℝ) / q)
    change (H - L) ≤ (m : ℝ) * ((q : ℝ) / n)
    rw [div_le_iff₀ hq] at h
    rw [← mul_div_assoc, le_div_iff₀ hn]
    linarith
  have hm2 : (m : ℝ) * ((q : ℝ) / n) ≤ H - L + (q : ℝ) / n := by
    have h := (Nat.ceil_lt_add_one hm0).le
    change (m : ℝ) ≤ _ at h
    have h' := mul_le_mul_of_nonneg_right h hq.le
    have hc : ((H - L) * (n : ℝ) / q + 1) * q = (H - L) * (n : ℝ) + q := by field_simp
    rw [hc] at h'
    rw [← mul_div_assoc, div_le_iff₀ hn]
    nlinarith [div_mul_cancel₀ (q : ℝ) hn.ne']
  have hUz : coordHom g n 0 z = (q : ℝ) / n := by
    rw [coordHom_apply, hz]
    rw [map_smul]
    change ((q : ℝ) * coords g (frameV g) 0) / n = _
    rw [coords_frameV]; simp
  have hYz : coordHom g n 1 z = 0 := by
    rw [coordHom_apply, hz, map_smul]
    change ((q : ℝ) * coords g (frameV g) 1) / n = _
    rw [coords_frameV]; simp
  have hδ : ∀ v ∈ δ.support, |coordHom g n 0 v| ≤ E / n ∧ |coordHom g n 1 v| ≤ E / n := by
    intro v hv
    have hvn := Strict.Roads.norm_toPlane_sub_le_length δ v hv
    have h0 : toPlane (0 : ℤ × ℤ) = 0 := by ext i; fin_cases i <;> simp [toPlane]
    rw [h0, sub_zero] at hvn
    have hb (i : Fin 2) : |coordHom g n i v| ≤ E / n := by
      rw [coordHom_apply, abs_div, abs_of_pos hn]
      apply div_le_div_of_nonneg_right _ hn.le
      calc
        |coords g (toPlane v) i| ≤ ‖coords g (toPlane v)‖ := by
          simpa using norm_le_pi_norm (coords g (toPlane v)) i
        _ ≤ C * ‖toPlane v‖ := (coords g : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm _
        _ ≤ E := mul_le_mul_of_nonneg_left hvn hC
    exact ⟨hb 0, hb 1⟩
  obtain ⟨γ, hγ, hY⟩ := repeat_word (coordHom g n 0) (coordHom g n 1) z a δ
    ((q : ℝ) / n) (E / n) (by positivity) (by positivity) hUz hYz hδ m
  have hER : E / n ≤ R / n := div_le_div_of_nonneg_right (by dsimp [R]; linarith) hn.le
  have hR0 : E / n + 2 * C / n + (q : ℝ) / n ≤ R / n := by
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hn.le
    dsimp [R]; linarith
  refine ⟨a, a + m • z, γ, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro v hv
      have h := hγ.1 v hv
      constructor <;> linarith
    · exact hγ.2.imp (by intro v w h; linarith)
  · intro v hv
    calc |coordHom g n 1 v - y| ≤ |coordHom g n 1 v - coordHom g n 1 a| +
        |coordHom g n 1 a - y| := by
          have he : coordHom g n 1 v - y =
              (coordHom g n 1 v - coordHom g n 1 a) + (coordHom g n 1 a - y) := by ring
          rw [he]
          exact abs_add_le _ _
      _ ≤ R / n := by have := hY v hv; linarith [div_nonneg hq.le hn.le]
  · linarith [div_nonneg hE hn.le, div_nonneg hq.le hn.le]
  · have hb : coordHom g n 0 (a + m • z) = coordHom g n 0 a + (m : ℝ) * ((q : ℝ) / n) := by
      rw [map_add, map_nsmul, hUz]; simp only [nsmul_eq_mul]
    rw [hb]
    linarith [div_nonneg hE hn.le, div_nonneg hq.le hn.le]

end AhlbergHoffman.Strict.Improvement.LinkLtTopAux
