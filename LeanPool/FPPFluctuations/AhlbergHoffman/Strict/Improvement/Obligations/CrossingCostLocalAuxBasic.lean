/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWindowLocalAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryNodeSpecAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CommonPointExistsAux

/-!
# Helpers for `crossingCost_local`: the radii of the read set lie in a longitudinal strip

Source: Part V, Section 9.2 (the cost `Z_i` reads only inputs with `|ξ₁ - i| ≤ L`).

All the regions that the locality statements need (the radius-`11` tubes of the windows of the
longitudinal road `G`
and of the two walls `W_i, W_{i+1}`, the gauge windows of radius `40` of the walls, and the square
of the link) are
contained in the strip `{z | |ξ₁(z/n) - i| ≤ L}` once `L` exceeds a constant. The coordinate `ξ₁ =
abCoord g · 0` of a
vector of oblique norm `ρ` is at most `2ρ` (`abs_abCoord_zero_le`, `s < 1/4`); the nominal `ξ₁` of
`G` at the parameter
`t` is `t` and that of a wall `W_j` with an exact origin is `j`.
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal

namespace AhlbergHoffman.Strict.Improvement.CrossingCostLocalAux

variable {μ : PlaneNorm} {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- The parameter `s` is below `1/4`. -/
theorem s_lt_quarter (g : RoadGeometry f) : (g.s : ℝ) < 1 / 4 := by
  have := (Rat.cast_lt (K := ℝ)).mpr g.s_lt
  simpa using this

/-- The parameter `s` is positive. -/
theorem s_pos' (g : RoadGeometry f) : (0 : ℝ) < g.s := by
  exact_mod_cast g.s_pos

/-- `ξ` coordinates are additive. -/
theorem abCoord_add (g : RoadGeometry f) (a b : Plane) (i : Fin 2) :
    abCoord g (a + b) i = abCoord g a i + abCoord g b i := by
  fin_cases i <;> simp [abCoord] <;> ring

/-- `ξ` coordinates are additive. -/
theorem abCoord_sub (g : RoadGeometry f) (a b : Plane) (i : Fin 2) :
    abCoord g (a - b) i = abCoord g a i - abCoord g b i := by
  fin_cases i <;> simp [abCoord] <;> ring

/-- The first `ξ`-coordinate of a vector of oblique norm `ρ` is at most `2ρ`. -/
theorem abs_abCoord_zero_le (g : RoadGeometry f) (e : Plane) :
    |abCoord g e 0| ≤ 2 * ‖g.frame e‖ := by
  have hs := s_lt_quarter g
  have hs0 := s_pos' g
  have hd : 0 < 1 - (g.s : ℝ) ^ 2 := by nlinarith
  have h0 : |g.frame e 0| ≤ ‖g.frame e‖ := by
    simpa using norm_le_pi_norm (g.frame e) 0
  have h1 : |g.frame e 1| ≤ ‖g.frame e‖ := by
    simpa using norm_le_pi_norm (g.frame e) 1
  simp only [abCoord, Matrix.cons_val_zero]
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
  have h2 : |g.frame e 0 - (g.s : ℝ) * g.frame e 1| ≤ |g.frame e 0| + (g.s : ℝ) * |g.frame e 1| :=
    by
    calc |g.frame e 0 - (g.s : ℝ) * g.frame e 1| ≤ |g.frame e 0| + |(g.s : ℝ) * g.frame e 1| :=
      abs_sub _ _
      _ = |g.frame e 0| + (g.s : ℝ) * |g.frame e 1| := by rw [abs_mul, abs_of_pos hs0]
  have h3 : 0 ≤ ‖g.frame e‖ * (1 - (g.s : ℝ) - 2 * (g.s : ℝ) ^ 2) :=
    mul_nonneg (norm_nonneg _) (by nlinarith)
  have h4 : (g.s : ℝ) * |g.frame e 1| ≤ (g.s : ℝ) * ‖g.frame e‖ := mul_le_mul_of_nonneg_left h1
    hs0.le
  nlinarith

/-- The nominal line of a copy is affine in its parameter. -/
theorem copyNominal_add (c : RoadCopy Λ) (t t' : ℝ) :
    copyNominal g n c t = copyNominal g n c t' + (t - t') • copyDirection g c := by
  unfold copyNominal
  rw [sub_smul]
  abel

/-- The nominal `ξ₁` of the longitudinal road at the parameter `t` is `t`. -/
theorem abCoord_copyNominal_long (t : ℝ) :
    abCoord g (copyNominal g n (longRoad g n) t) 0 = t := by
  rw [PrimaryNodeSpecAux.longRoad_nominal, CommonPointExistsAux.coord_smul,
    CommonPointExistsAux.coord_A]
  simp

/-- The nominal `ξ₁` of the wall `W_j` is `j`, when its origin is exact. -/
theorem abCoord_copyNominal_wall (φ : ℝ) (j : ℤ)
    (h : ∀ i : Fin 2, ∃ z : ℤ, ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) i =
      z) (t : ℝ) :
    abCoord g (copyNominal g n (wall g n φ j) t) 0 = j := by
  have hdir : copyDirection g (wall g n φ j) = directionB g := by
    simp [copyDirection, wall, gridRoad]
  rw [copyNominal_add _ t (-φ), PrimaryNodeSpecAux.wall_nominal φ j h, hdir, abCoord_add,
    CommonPointExistsAux.coord_smul, CommonPointExistsAux.coord_smul, CommonPointExistsAux.coord_A,
    CommonPointExistsAux.coord_B]
  simp

/-- The crossing parameter of the wall `W_j` at `j A` is `-φ`, when its origin is exact. -/
theorem wall_param (φ : ℝ) (j : ℤ)
    (h : ∀ i : Fin 2, ∃ z : ℤ, ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) i = z) :
    copyParameterAt g n (wall g n φ j) ((j : ℝ) • directionA g) = -φ := by
  rw [← PrimaryNodeSpecAux.wall_nominal φ j h]
  exact CrossingVertexSpecAux.parameter_nominal (g := g) (n := n) _ _

/-- The tube of a window of a copy lies in the strip about `i` once the nominal `ξ₁` of the window
is within `L - 22`
of `i`. -/
theorem copyTube_subset_strip (c : RoadCopy Λ) {A B : ℝ} {i : ℤ} {L : ℝ}
    (h : ∀ t ∈ Icc A B, |abCoord g (copyNominal g n c t) 0 - i| + 22 ≤ L) :
    copyTube g n c A B ⊆ {z : Plane | |abCoord g ((1 / (n : ℝ)) • z) 0 - (i : ℝ)| ≤ L} := by
  rintro z ⟨t, ht, hz⟩
  have h1 := abs_abCoord_zero_le g ((1 / (n : ℝ)) • z - copyNominal g n c t)
  have h2 := h t ht
  have e : abCoord g ((1 / (n : ℝ)) • z) 0 =
      abCoord g (copyNominal g n c t) 0 + abCoord g ((1 / (n : ℝ)) • z - copyNominal g n c t) 0 :=
      by
    rw [abCoord_sub]; ring
  have h3 : |abCoord g ((1 / (n : ℝ)) • z - copyNominal g n c t) 0| ≤ 22 := by linarith
  change |abCoord g ((1 / (n : ℝ)) • z) 0 - (i : ℝ)| ≤ L
  rw [e]
  have h4 := abs_le.mp h3
  have h5 := abs_le.mp (show |abCoord g (copyNominal g n c t) 0 - i| ≤ L - 22 by
    have := abs_nonneg (abCoord g (copyNominal g n c t) 0 - i); linarith)
  rw [abs_le]
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

/-- The gauge window of a copy at the level `k` lies in the strip about `i` once the nominal `ξ₁` is
within `L - 40`
of `i`. -/
theorem gaugeWindow_subset_strip (c : RoadCopy Λ) {i : ℤ} (k : ℤ) {L : ℝ}
    (h : |abCoord g (copyNominal g n c k) 0 - i| + 40 ≤ L) :
    gaugeWindow g n c k ⊆ {z : Plane | |abCoord g ((1 / (n : ℝ)) • z) 0 - (i : ℝ)| ≤ L} := by
  intro z hz
  have h1 : |abCoord g ((1 / (n : ℝ)) • z - copyNominal g n c k) 0| ≤ 40 := by
    have := norm_le_pi_norm (abCoord g ((1 / (n : ℝ)) • z - copyNominal g n c k)) 0
    simp only [Real.norm_eq_abs] at this
    exact this.trans hz
  have e : abCoord g ((1 / (n : ℝ)) • z) 0 =
      abCoord g (copyNominal g n c k) 0 + abCoord g ((1 / (n : ℝ)) • z - copyNominal g n c k) 0 :=
      by
    rw [abCoord_sub]; ring
  change |abCoord g ((1 / (n : ℝ)) • z) 0 - (i : ℝ)| ≤ L
  rw [e]
  have h4 := abs_le.mp h1
  have h5 := abs_le.mp (show |abCoord g (copyNominal g n c k) 0 - i| ≤ L - 40 by
    have := abs_nonneg (abCoord g (copyNominal g n c k) 0 - i); linarith)
  rw [abs_le]
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

/-- The square of the link (`link_locality`) lies in the strip about `i` when its column is within
one of `i` and `L`
is at least `1 + 2 R₀`. -/
theorem linkSquare_subset_strip {R₀ L : ℝ} (i j k : ℤ) (hj : |(j : ℝ) - i| ≤ 1)
    (hL : 1 + 2 * R₀ ≤ L) :
    {pt : Plane | |uyCoord g ((1 / (n : ℝ)) • pt) 0 - (j : ℝ) * (1 - (g.s : ℝ) ^ 2)| ≤ R₀ ∧
        |uyCoord g ((1 / (n : ℝ)) • pt) 1 - rowHeight g k| ≤ R₀} ⊆
      {z : Plane | |abCoord g ((1 / (n : ℝ)) • z) 0 - (i : ℝ)| ≤ L} := by
  rintro z ⟨h1, -⟩
  have hs := s_lt_quarter g
  have hs0 := s_pos' g
  have hd : 1 / 2 ≤ 1 - (g.s : ℝ) ^ 2 := by nlinarith
  have e : uyCoord g ((1 / (n : ℝ)) • z) 0 - (j : ℝ) * (1 - (g.s : ℝ) ^ 2) =
      (1 - (g.s : ℝ) ^ 2) * (abCoord g ((1 / (n : ℝ)) • z) 0 - j) := by
    simp [uyCoord]; ring
  rw [e, abs_mul, abs_of_pos (by linarith : 0 < 1 - (g.s : ℝ) ^ 2)] at h1
  have h2 : |abCoord g ((1 / (n : ℝ)) • z) 0 - j| ≤ 2 * R₀ := by
    have := abs_nonneg (abCoord g ((1 / (n : ℝ)) • z) 0 - j)
    nlinarith
  change |abCoord g ((1 / (n : ℝ)) • z) 0 - (i : ℝ)| ≤ L
  have h3 := abs_le.mp h2
  have h4 := abs_le.mp hj
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

end AhlbergHoffman.Strict.Improvement.CrossingCostLocalAux
