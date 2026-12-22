/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Helper lemmas for `directionNeighborhood`

For a road geometry `g` with frame vectors `v, w`, the coordinates of `x` in the basis `(v, w)` are
`(x̂₀, x̂₁) = g.frame x`, and `u = x̂₀ - s x̂₁`, `y = x̂₁` (`uyCoord`), `ξ₁ = u / d`, `ξ₂ = y - s
ξ₁` (`abCoord`),
with `d = 1 - s²`.

* `exists_coord_bound`: the endpoints `e ≠ e'` of the face lie on the line `h = 1` and are
independent, so
  `max (|α|, |β|) ≤ K ‖α e + β e'‖` for a constant `K ≥ 1`.
* `coord_estimate`: if `v, w, z` are within `ρ` of `e, e', e` and `z = p v + q w`, then `|p - 1|,
|q| ≤ 4 K ρ`
  once `2 K ρ ≤ 1/2`.
* `uy_unit`: the three estimates in the `(u, y)` coordinates of a unit vector close to `e`, for
every geometry whose
  frame vectors are close to `(e, e')`.
* `main`: the statement of `directionNeighborhood`, with `δ₀ = 1`, `ε_f = min (1/4) (η σ / 4)`,
`δ_dir = ε_f / (16 K)`
  and `U` the open ball of radius `δ_dir` about `e` intersected with the unit sphere.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement.DirectionNeighborhoodAux

/-- The linear map `(α, β) ↦ α e + β e'`. -/
noncomputable def pairMap (e e' : Plane) : (Fin 2 → ℝ) →ₗ[ℝ] Plane :=
  (LinearMap.proj (0 : Fin 2)).smulRight e + (LinearMap.proj (1 : Fin 2)).smulRight e'

theorem pairMap_apply (e e' : Plane) (α : Fin 2 → ℝ) : pairMap e e' α = α 0 • e + α 1 • e' := rfl

/-- Two distinct points of an affine line `h = 1` not through the origin are linearly independent.
-/
theorem pairMap_ker_eq_bot {h : Plane →L[ℝ] ℝ} {e e' : Plane} (hne : e ≠ e') (he : h e = 1)
    (he' : h e' = 1) : LinearMap.ker (pairMap e e') = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro α hα
  rw [pairMap_apply] at hα
  have h1 : α 0 + α 1 = 0 := by
    have := congrArg h hα
    simpa [he, he'] using this
  have h0 : α 0 = -α 1 := by linarith
  have h2 : α 1 • (e' - e) = 0 := by
    rw [h0] at hα
    calc α 1 • (e' - e) = (-α 1) • e + α 1 • e' := by rw [smul_sub, neg_smul]; abel
      _ = 0 := hα
  rcases smul_eq_zero.mp h2 with h3 | h3
  · have h4 : α 0 = 0 := by rw [h0, h3]; simp
    funext i
    fin_cases i
    · exact h4
    · exact h3
  · exact absurd (sub_eq_zero.mp h3).symm hne

/-- The coordinates of a vector in the pair `(e, e')` of distinct points of the line `h = 1` are
bounded by its
norm. -/
theorem exists_coord_bound {h : Plane →L[ℝ] ℝ} {e e' : Plane} (hne : e ≠ e') (he : h e = 1)
    (he' : h e' = 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ α β : ℝ, |α| ≤ K * ‖α • e + β • e'‖ ∧ |β| ≤ K * ‖α • e + β • e'‖ := by
  obtain ⟨K, -, hK⟩ := (pairMap e e').exists_antilipschitzWith (pairMap_ker_eq_bot hne he he')
  refine ⟨max 1 (K : ℝ), le_max_left _ _, fun α β => ?_⟩
  have h1 := hK.le_mul_norm (map_zero _) ![α, β]
  rw [pairMap_apply] at h1
  have hn : 0 ≤ ‖α • e + β • e'‖ := norm_nonneg _
  have hKK : (K : ℝ) * ‖α • e + β • e'‖ ≤ max 1 (K : ℝ) * ‖α • e + β • e'‖ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hn
  have h2 : ‖(![α, β] : Fin 2 → ℝ)‖ ≤ max 1 (K : ℝ) * ‖α • e + β • e'‖ := by
    simpa using h1.trans hKK
  constructor
  · calc |α| = ‖(![α, β] : Fin 2 → ℝ) 0‖ := by simp
      _ ≤ ‖(![α, β] : Fin 2 → ℝ)‖ := norm_le_pi_norm _ _
      _ ≤ _ := h2
  · calc |β| = ‖(![α, β] : Fin 2 → ℝ) 1‖ := by simp
      _ ≤ ‖(![α, β] : Fin 2 → ℝ)‖ := norm_le_pi_norm _ _
      _ ≤ _ := h2

/-- The coordinates `(p, q)` of a vector `z` near `e` in a basis `(v, w)` near `(e, e')` are near
`(1, 0)`.
-/
theorem coord_estimate {e e' v w z : Plane} {K ρ p q : ℝ} (hK : 1 ≤ K)
    (hKb : ∀ α β : ℝ, |α| ≤ K * ‖α • e + β • e'‖ ∧ |β| ≤ K * ‖α • e + β • e'‖)
    (hρ : 0 ≤ ρ) (hKρ : 2 * K * ρ ≤ 1 / 2)
    (hv : ‖v - e‖ ≤ ρ) (hw : ‖w - e'‖ ≤ ρ) (hz : ‖z - e‖ ≤ ρ) (hpq : z = p • v + q • w) :
    |p - 1| ≤ 4 * K * ρ ∧ |q| ≤ 4 * K * ρ := by
  have hK0 : 0 ≤ K := by linarith
  have key : (p - 1) • e + q • e' = (z - e) - p • (v - e) - q • (w - e') := by
    rw [hpq]; module
  have hn : ‖(p - 1) • e + q • e'‖ ≤ (1 + |p| + |q|) * ρ := by
    rw [key]
    calc ‖(z - e) - p • (v - e) - q • (w - e')‖
        ≤ ‖(z - e) - p • (v - e)‖ + ‖q • (w - e')‖ := norm_sub_le _ _
      _ ≤ ‖z - e‖ + ‖p • (v - e)‖ + ‖q • (w - e')‖ := by
          gcongr; exact norm_sub_le _ _
      _ = ‖z - e‖ + |p| * ‖v - e‖ + |q| * ‖w - e'‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ρ + |p| * ρ + |q| * ρ := by gcongr
      _ = (1 + |p| + |q|) * ρ := by ring
  obtain ⟨hb1, hb2⟩ := hKb (p - 1) q
  set N := ‖(p - 1) • e + q • e'‖ with hN
  have hp : |p| ≤ |p - 1| + 1 := by
    have := abs_sub_abs_le_abs_sub p 1
    simp only [abs_one] at this
    linarith
  set a := |p - 1| with ha
  set b := |q| with hb
  have hX : K * N ≤ K * ρ * (2 + a + b) := by
    calc K * N ≤ K * ((1 + |p| + |q|) * ρ) := mul_le_mul_of_nonneg_left hn hK0
      _ ≤ K * ((1 + (a + 1) + b) * ρ) := by gcongr
      _ = K * ρ * (2 + a + b) := by ring
  have hKN : 0 ≤ K * N := mul_nonneg hK0 (norm_nonneg _)
  have ha0 : 0 ≤ a := abs_nonneg _
  have hb0 : 0 ≤ b := abs_nonneg _
  have hKρ0 : 0 ≤ K * ρ := mul_nonneg hK0 hρ
  have hX2 : K * N ≤ 4 * K * ρ := by
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) hKρ0]
  exact ⟨hb1.trans hX2, hb2.trans hX2⟩

variable {μ : PlaneNorm} {f : FlatFace μ}

theorem s_pos (g : RoadGeometry f) : (0 : ℝ) < (g.s : ℝ) := by exact_mod_cast g.s_pos

theorem s_lt (g : RoadGeometry f) : (g.s : ℝ) < 1 / 4 := by
  have h := (Rat.cast_lt (K := ℝ)).mpr g.s_lt
  push_cast at h
  exact h

theorem d_pos (g : RoadGeometry f) : 0 < 1 - (g.s : ℝ) ^ 2 := by
  have h0 := s_pos g
  have h1 := s_lt g
  nlinarith

theorem uyCoord_zero (g : RoadGeometry f) (x : Plane) :
    uyCoord g x 0 = g.frame x 0 - (g.s : ℝ) * g.frame x 1 := by
  have hd := (d_pos g).ne'
  simp only [uyCoord, abCoord, Matrix.cons_val_zero]
  field_simp

theorem uyCoord_one (g : RoadGeometry f) (x : Plane) : uyCoord g x 1 = g.frame x 1 := by
  have hd := (d_pos g).ne'
  simp only [uyCoord, abCoord, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

theorem abCoord_zero (g : RoadGeometry f) (x : Plane) :
    abCoord g x 0 = uyCoord g x 0 / (1 - (g.s : ℝ) ^ 2) := by
  have hd := (d_pos g).ne'
  simp only [uyCoord, abCoord, Matrix.cons_val_zero]
  field_simp

theorem abCoord_one (g : RoadGeometry f) (x : Plane) :
    abCoord g x 1 = uyCoord g x 1 - (g.s : ℝ) * abCoord g x 0 := by
  have hd := (d_pos g).ne'
  simp only [uyCoord, abCoord, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

theorem uyCoord_smul (g : RoadGeometry f) (c : ℝ) (x : Plane) (i : Fin 2) :
    uyCoord g (c • x) i = c * uyCoord g x i := by
  fin_cases i
  · change uyCoord g (c • x) 0 = c * uyCoord g x 0
    rw [uyCoord_zero, uyCoord_zero, map_smul]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  · change uyCoord g (c • x) 1 = c * uyCoord g x 1
    rw [uyCoord_one, uyCoord_one, map_smul]
    simp

/-- A vector is the combination of the frame vectors with its frame coordinates. -/
theorem eq_frame_comb (g : RoadGeometry f) (x : Plane) :
    x = (g.frame x 0) • frameV g + (g.frame x 1) • frameW g := by
  have h : g.frame x = (g.frame x 0) • (Pi.single 0 1 : Fin 2 → ℝ) +
      (g.frame x 1) • (Pi.single 1 1 : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [← g.frame.symm_apply_apply x, h]
  simp [frameV, frameW]

/-- The inequalities `0 ≤ u`, `|y| ≤ ε u` imply the two inequalities of `𝒢_κ` in the `(A, B)`
coordinates.
-/
theorem ab_of_uy (g : RoadGeometry f) (ε : ℝ) (x : Plane) (h0 : 0 ≤ uyCoord g x 0)
    (h1 : |uyCoord g x 1| ≤ ε * uyCoord g x 0) :
    0 ≤ abCoord g x 0 ∧
      |abCoord g x 1| ≤ ((g.s : ℝ) + (1 - (g.s : ℝ) ^ 2) * ε) * abCoord g x 0 := by
  have hd := d_pos g
  have hs := s_pos g
  have hu : uyCoord g x 0 = (1 - (g.s : ℝ) ^ 2) * abCoord g x 0 := by
    rw [abCoord_zero]; field_simp
  have hξ : 0 ≤ abCoord g x 0 := by
    rw [abCoord_zero]; exact div_nonneg h0 hd.le
  refine ⟨hξ, ?_⟩
  rw [abCoord_one]
  have hsx : 0 ≤ (g.s : ℝ) * abCoord g x 0 := mul_nonneg hs.le hξ
  rw [abs_le] at h1 ⊢
  rw [hu] at h1
  constructor <;> nlinarith [h1.1, h1.2]

/-- The three `(u, y)` estimates for a unit vector close to `e`, for a geometry with frame vectors
close to `(e, e')`.
Here `ρ` and `ε` satisfy `4 K ρ = ε / 4`. -/
theorem uy_unit {e e' : Plane} {K ρ ε η σ : ℝ} (hK : 1 ≤ K)
    (hKb : ∀ α β : ℝ, |α| ≤ K * ‖α • e + β • e'‖ ∧ |β| ≤ K * ‖α • e + β • e'‖)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hεσ : ε ≤ η * σ / 4) (hρ : ρ = ε / (16 * K))
    (g : RoadGeometry f) (hv : ‖frameV g - e‖ ≤ ρ) (hw : ‖frameW g - e'‖ ≤ ρ)
    (z : Plane) (hz : ‖z - e‖ ≤ ρ) :
    0 ≤ uyCoord g z 0 ∧ |uyCoord g z 1| ≤ ε * uyCoord g z 0 ∧ ε * uyCoord g z 0 ≤ (1 / 2) * η * σ :=
    by
  have hK0 : 0 < K := by linarith
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have h4 : 4 * K * ρ = ε / 4 := by rw [hρ]; field_simp; ring
  have h2 : 2 * K * ρ ≤ 1 / 2 := by nlinarith
  obtain ⟨hp, hq⟩ := coord_estimate hK hKb hρ0 h2 hv hw hz (eq_frame_comb g z)
  rw [h4] at hp hq
  rw [abs_le] at hp hq
  have hs0 := s_pos g
  have hs1 := s_lt g
  rw [uyCoord_zero, uyCoord_one]
  set p := g.frame z 0 with hpdef
  set q := g.frame z 1 with hqdef
  have hsq1 : (g.s : ℝ) * q ≤ (g.s : ℝ) * (ε / 4) := mul_le_mul_of_nonneg_left hq.2 hs0.le
  have hsq2 : (g.s : ℝ) * (-(ε / 4)) ≤ (g.s : ℝ) * q := mul_le_mul_of_nonneg_left hq.1 hs0.le
  have hsε : (g.s : ℝ) * (ε / 4) ≤ ε / 16 := by nlinarith
  have hu_lo : 1 / 4 ≤ p - (g.s : ℝ) * q := by nlinarith
  have hu_hi : p - (g.s : ℝ) * q ≤ 2 := by nlinarith
  refine ⟨by linarith, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> nlinarith
  · nlinarith

/-- The two endpoints of a flat face lie on the line `h = 1`. -/
theorem h_a (μ : PlaneNorm) (f : FlatFace μ) : f.h f.a = 1 := by
  have : f.a ∈ {x : Plane | μ.val x ≤ 1 ∧ f.h x = 1} := by
    rw [f.contact_eq]; exact left_mem_segment ℝ f.a f.b
  exact this.2

theorem h_b (μ : PlaneNorm) (f : FlatFace μ) : f.h f.b = 1 := by
  have : f.b ∈ {x : Plane | μ.val x ≤ 1 ∧ f.h x = 1} := by
    rw [f.contact_eq]; exact right_mem_segment ℝ f.a f.b
  exact this.2

/-- The neighborhood of the extreme endpoint, with `δ₀ = 1` (`directionNeighborhood`). -/
theorem main (μ : PlaneNorm) (f : FlatFace μ) (e e' : Plane)
    (hee : (e = f.a ∧ e' = f.b) ∨ (e = f.b ∧ e' = f.a)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ q_s : ℕ, q_s % 8000 = 1 → ∀ η : ℝ, 0 < η →
      ∃ (ε_f δ_dir : ℝ) (U : Set Plane), 0 < ε_f ∧ ε_f ≤ 1 / 4 ∧ 0 < δ_dir ∧ δ_dir ≤ δ₀ ∧
        (∃ V : Set Plane, IsOpen V ∧ U = V ∩ {z : Plane | μ.val z = 1}) ∧ e ∈ U ∧
        ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) → ‖frameV g - e‖ ≤ δ_dir →
          ‖frameW g - e'‖ ≤ δ_dir →
          ∀ z : Plane, z ≠ 0 → (μ.val z)⁻¹ • z ∈ U →
            0 ≤ uyCoord g z 0 ∧ |uyCoord g z 1| ≤ ε_f * uyCoord g z 0 ∧
            ε_f * uyCoord g z 0 ≤ (1 / 2) * η * rowSpacing g * μ.val z ∧
            0 ≤ abCoord g z 0 ∧
            |abCoord g z 1| ≤ ((g.s : ℝ) + (1 - (g.s : ℝ) ^ 2) * ε_f) * abCoord g z 0 := by
  obtain ⟨hne, he, he', hμe⟩ : e ≠ e' ∧ f.h e = 1 ∧ f.h e' = 1 ∧ μ.val e = 1 := by
    rcases hee with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨f.a_ne_b, h_a μ f, h_b μ f, f.norm_a⟩
    · exact ⟨f.a_ne_b.symm, h_b μ f, h_a μ f, f.norm_b⟩
  obtain ⟨K, hK, hKb⟩ := exists_coord_bound hne he he'
  refine ⟨1, one_pos, ?_⟩
  intro q_s hq η hη
  have hq0 : (0 : ℝ) < q_s := by
    have : q_s ≠ 0 := by rintro rfl; simp at hq
    exact_mod_cast Nat.pos_of_ne_zero this
  set σ : ℝ := 1 / q_s with hσ
  have hσ0 : 0 < σ := by positivity
  set ε : ℝ := min (1 / 4 : ℝ) (η * σ / 4) with hεdef
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 4 := min_le_left _ _
  have hεσ : ε ≤ η * σ / 4 := min_le_right _ _
  set ρ : ℝ := ε / (16 * K) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one (by positivity)]; linarith
  refine ⟨ε, ρ, Metric.ball e ρ ∩ {z : Plane | μ.val z = 1}, hε0, hε1, hρ0, hρ1,
    ⟨Metric.ball e ρ, Metric.isOpen_ball, rfl⟩, ⟨Metric.mem_ball_self hρ0, hμe⟩, ?_⟩
  intro g hgs hv hw z hz0 hzU
  have hσg : rowSpacing g = σ := by
    unfold rowSpacing; rw [hgs, hσ]; field_simp
  have hμz : 0 < μ.val z := lt_of_le_of_ne (apply_nonneg _ _) (fun h => hz0 (μ.property z h.symm))
  have hzb : ‖(μ.val z)⁻¹ • z - e‖ ≤ ρ := by
    have := hzU.1
    rw [Metric.mem_ball, dist_eq_norm] at this
    exact this.le
  obtain ⟨h1, h2, h3⟩ := uy_unit hK hKb hε0 hε1 hεσ hρ g hv hw _ hzb
  have key : ∀ i, uyCoord g z i = μ.val z * uyCoord g ((μ.val z)⁻¹ • z) i := fun i => by
    rw [← uyCoord_smul, smul_inv_smul₀ hμz.ne']
  have hu0 : 0 ≤ uyCoord g z 0 := by rw [key]; exact mul_nonneg hμz.le h1
  have hy : |uyCoord g z 1| ≤ ε * uyCoord g z 0 := by
    rw [key, key, abs_mul, abs_of_pos hμz]
    nlinarith [mul_le_mul_of_nonneg_left h2 hμz.le]
  have hfin : ε * uyCoord g z 0 ≤ (1 / 2) * η * rowSpacing g * μ.val z := by
    rw [key, hσg]
    nlinarith [mul_le_mul_of_nonneg_left h3 hμz.le]
  obtain ⟨hab1, hab2⟩ := ab_of_uy g ε z hu0 hy
  exact ⟨hu0, hy, hfin, hab1, hab2⟩

end AhlbergHoffman.Strict.Improvement.DirectionNeighborhoodAux
