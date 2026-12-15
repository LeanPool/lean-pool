/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap

/-!
# Helpers for `windowInBox`

Plane coordinates are controlled by oblique coordinates uniformly on the neighborhoods of the face
endpoints:

* `frameV_norm_add_frameW_norm_le`: on `NearFaceEndpoints δ`, the plane norms of the frame vectors
`v, w` add up to at
  most `‖a‖ + ‖b‖ + 2δ`.
* `coord_le_of_frame`: a plane coordinate of `y` is at most `‖a‖ + ‖b‖ + 2δ` times the oblique norm
`‖[v w]⁻¹ y‖`.
* `frame_norm_le_of_abCoord`: the oblique norm is at most `2 ‖(ξ₁, ξ₂)‖` for the `(A, B)`
coordinates (`s < 1`).
* `coord_add_le`: the combined bound for a point `y + e` with `(A, B)` coordinates of `y` bounded by
`ρ` and oblique norm
  of `e` at most one.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- On the neighborhoods of the face endpoints the plane norms of the two frame vectors add up to at
most
`‖a‖ + ‖b‖ + 2δ`. -/
theorem frameV_norm_add_frameW_norm_le {δ : ℝ} {g : RoadGeometry f} (h : NearFaceEndpoints δ g) :
    ‖frameV g‖ + ‖frameW g‖ ≤ ‖f.a‖ + ‖f.b‖ + 2 * δ := by
  have key : ∀ x y : Plane, ∀ x' y' : Plane, ‖x - x'‖ ≤ δ → ‖y - y'‖ ≤ δ →
      ‖x‖ + ‖y‖ ≤ ‖x'‖ + ‖y'‖ + 2 * δ := by
    intro x y x' y' hx hy
    have h1 : ‖x‖ ≤ ‖x'‖ + ‖x - x'‖ := by
      simpa using norm_le_insert' x x'
    have h2 : ‖y‖ ≤ ‖y'‖ + ‖y - y'‖ := by
      simpa using norm_le_insert' y y'
    linarith
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact key _ _ _ _ h₁ h₂
  · have := key _ _ _ _ h₁ h₂
    linarith

/-- A plane vector is the combination of the frame vectors with its frame coordinates. -/
theorem eq_frame_coords (g : RoadGeometry f) (y : Plane) :
    y = g.frame y 0 • frameV g + g.frame y 1 • frameW g := by
  have h : g.frame y = g.frame y 0 • (Pi.single 0 1 : Fin 2 → ℝ) + g.frame y 1 • (Pi.single 1 1 :
  Fin 2 → ℝ) := by
    ext j; fin_cases j <;> simp
  conv_lhs => rw [← g.frame.symm_apply_apply y, h]
  simp only [map_add, map_smul, frameV, frameW]

/-- A plane coordinate of `y` is bounded by the oblique norm of `y`, uniformly on the neighborhoods
of the face
endpoints. -/
theorem coord_le_of_frame {δ : ℝ} {g : RoadGeometry f} (hg : NearFaceEndpoints δ g) (y : Plane) (i :
Fin 2) :
    |y i| ≤ (‖f.a‖ + ‖f.b‖ + 2 * δ) * ‖g.frame y‖ := by
  have hK := frameV_norm_add_frameW_norm_le hg
  have h0 : |g.frame y 0| ≤ ‖g.frame y‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (g.frame y) 0
  have h1 : |g.frame y 1| ≤ ‖g.frame y‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (g.frame y) 1
  have hy : ‖y‖ ≤ (‖f.a‖ + ‖f.b‖ + 2 * δ) * ‖g.frame y‖ := by
    calc ‖y‖ = ‖g.frame y 0 • frameV g + g.frame y 1 • frameW g‖ := by rw [← eq_frame_coords]
      _ ≤ ‖g.frame y 0 • frameV g‖ + ‖g.frame y 1 • frameW g‖ := norm_add_le _ _
      _ = |g.frame y 0| * ‖frameV g‖ + |g.frame y 1| * ‖frameW g‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖g.frame y‖ * ‖frameV g‖ + ‖g.frame y‖ * ‖frameW g‖ := by
          gcongr
      _ ≤ (‖f.a‖ + ‖f.b‖ + 2 * δ) * ‖g.frame y‖ := by
          nlinarith [norm_nonneg (g.frame y)]
  calc |y i| = ‖y i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖y‖ := PiLp.norm_apply_le y i
    _ ≤ _ := hy

/-- The oblique norm is at most twice the sup norm of the `(A, B)` coordinates (`s < 1`). -/
theorem frame_norm_le_of_abCoord (g : RoadGeometry f) (y : Plane) {ρ : ℝ} (h : ‖abCoord g y‖ ≤ ρ) :
    ‖g.frame y‖ ≤ 2 * ρ := by
  have hs0 : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
  have hs1 : (g.s : ℝ) < 1 / 4 := by
    have h := (Rat.cast_lt (K := ℝ)).2 g.s_lt
    push_cast at h
    exact h
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans h
  have h0 : |(g.frame y 0 - (g.s : ℝ) * g.frame y 1) / (1 - (g.s : ℝ) ^ 2)| ≤ ρ := by
    have := (norm_le_pi_norm (abCoord g y) 0).trans h
    rw [Real.norm_eq_abs] at this
    exact this
  have h1 : |(g.frame y 1 - (g.s : ℝ) * g.frame y 0) / (1 - (g.s : ℝ) ^ 2)| ≤ ρ := by
    have := (norm_le_pi_norm (abCoord g y) 1).trans h
    rw [Real.norm_eq_abs] at this
    exact this
  have hd : (1 - (g.s : ℝ) ^ 2) ≠ 0 := by nlinarith
  have e0 : g.frame y 0 = (g.frame y 0 - (g.s : ℝ) * g.frame y 1) / (1 - (g.s : ℝ) ^ 2) +
      (g.s : ℝ) * ((g.frame y 1 - (g.s : ℝ) * g.frame y 0) / (1 - (g.s : ℝ) ^ 2)) := by
    field_simp
    ring
  have e1 : g.frame y 1 = (g.frame y 1 - (g.s : ℝ) * g.frame y 0) / (1 - (g.s : ℝ) ^ 2) +
      (g.s : ℝ) * ((g.frame y 0 - (g.s : ℝ) * g.frame y 1) / (1 - (g.s : ℝ) ^ 2)) := by
    field_simp
    ring
  have hb : ∀ a b : ℝ, |a| ≤ ρ → |b| ≤ ρ → |a + (g.s : ℝ) * b| ≤ 2 * ρ := by
    intro a b ha hb
    calc |a + (g.s : ℝ) * b| ≤ |a| + |(g.s : ℝ) * b| := abs_add_le _ _
      _ = |a| + (g.s : ℝ) * |b| := by rw [abs_mul, abs_of_pos hs0]
      _ ≤ 2 * ρ := by nlinarith [abs_nonneg b]
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => ?_
  rw [Real.norm_eq_abs]
  fin_cases j
  · simpa using (e0 ▸ hb _ _ h0 h1 : |g.frame y 0| ≤ 2 * ρ)
  · simpa using (e1 ▸ hb _ _ h1 h0 : |g.frame y 1| ≤ 2 * ρ)

/-- A plane coordinate of `y + e` is at most `K (2ρ + 1)`, with `K = ‖a‖ + ‖b‖ + 2δ`, when the `(A,
B)` coordinates
of `y` are bounded by `ρ` and the oblique norm of `e` by one, uniformly on the neighborhoods of the
  face endpoints. -/
theorem coord_add_le {δ : ℝ} {g : RoadGeometry f} (hg : NearFaceEndpoints δ g) {y e : Plane} {ρ : ℝ}
    (hy : ‖abCoord g y‖ ≤ ρ) (he : ‖g.frame e‖ ≤ 1) (i : Fin 2) :
    |(y + e) i| ≤ (‖f.a‖ + ‖f.b‖ + 2 * δ) * (2 * ρ + 1) := by
  have hK0 : 0 ≤ ‖f.a‖ + ‖f.b‖ + 2 * δ := by
    have := frameV_norm_add_frameW_norm_le hg
    linarith [norm_nonneg (frameV g), norm_nonneg (frameW g)]
  have h1 := coord_le_of_frame hg y i
  have h2 := coord_le_of_frame hg e i
  have h3 := frame_norm_le_of_abCoord g y hy
  calc |(y + e) i| = |y i + e i| := rfl
    _ ≤ |y i| + |e i| := abs_add_le _ _
    _ ≤ (‖f.a‖ + ‖f.b‖ + 2 * δ) * (2 * ρ) + (‖f.a‖ + ‖f.b‖ + 2 * δ) * 1 := by
        gcongr
        · exact h1.trans (by gcongr)
        · exact h2.trans (by gcongr)
    _ = _ := by ring

end AhlbergHoffman.Strict.Improvement
