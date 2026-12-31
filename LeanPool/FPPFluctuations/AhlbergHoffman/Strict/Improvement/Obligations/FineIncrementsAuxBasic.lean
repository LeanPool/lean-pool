/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Excess
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarksOnPathAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowInBoxAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AdmissibleSubwalkAux
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Convex.Basic

/-!
# Basic geometry for `fineIncrements`

* `exists_mu_le_abCoord`, `exists_abCoord_le_mu`: the norm `μ` and the maximum norm of the `(A,B)`
coordinates are
  comparable.
* `FlatFace` endpoints: `h e = 1 = μ e` for `e = a` or `e = b`.
* `abDist_le_of_forall_lt`, `inWindow_of_abDist_le`: a piece of the fine partition lies in the
enlargement of its starting
  cell.
* `sum_segmentCost_range`, `sum_sub_range`: the costs and the displacements of the pieces telescope.
-/

@[expose] public section

open AhlbergHoffman SimpleGraph

namespace AhlbergHoffman.Strict.Improvement.FineIncrementsAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-! ### Comparison of the norms -/

/-- The maximum norm of the `(A,B)` coordinates is at most twice the oblique norm. -/
theorem abCoord_norm_le_frame (g : RoadGeometry f) (x : Plane) : ‖abCoord g x‖ ≤ 2 * ‖g.frame x‖ :=
  by
  have hs0 : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
  have hs1 : (g.s : ℝ) < 1 / 4 := MarksOnPathAux.s_lt' g
  have hd : (15 / 16 : ℝ) ≤ 1 - (g.s : ℝ) ^ 2 := by nlinarith
  have hF0 : |g.frame x 0| ≤ ‖g.frame x‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (g.frame x) 0
  have hF1 : |g.frame x 1| ≤ ‖g.frame x‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (g.frame x) 1
  have hFn := norm_nonneg (g.frame x)
  have key : ∀ a b : ℝ, |a| ≤ ‖g.frame x‖ → |b| ≤ ‖g.frame x‖ →
      |(a - (g.s : ℝ) * b) / (1 - (g.s : ℝ) ^ 2)| ≤ 2 * ‖g.frame x‖ := by
    intro a b ha hb
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 - (g.s : ℝ) ^ 2), div_le_iff₀ (by linarith)]
    have h1 : |a - (g.s : ℝ) * b| ≤ |a| + (g.s : ℝ) * |b| := by
      calc |a - (g.s : ℝ) * b| ≤ |a| + |(g.s : ℝ) * b| := abs_sub _ _
        _ = |a| + (g.s : ℝ) * |b| := by rw [abs_mul, abs_of_pos hs0]
    nlinarith [abs_nonneg b, abs_nonneg a]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  rw [Real.norm_eq_abs]
  fin_cases j
  · simpa [abCoord] using key _ _ hF0 hF1
  · simpa [abCoord] using key _ _ hF1 hF0

/-- The norm `μ` is bounded by a constant times the maximum norm of the `(A,B)` coordinates. -/
theorem exists_mu_le_abCoord (μ : PlaneNorm) (g : RoadGeometry f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Plane, μ.val x ≤ C * ‖abCoord g x‖ := by
  obtain ⟨c, hc0, hc⟩ := Convex.exists_le_mul_norm μ.val
  set Λ := MarksOnPathAux.frameInvNorm g with hΛ
  have hΛ0 : 0 ≤ Λ := norm_nonneg _
  refine ⟨c * (Λ * 2), by positivity, fun x => ?_⟩
  have hx : ‖x‖ ≤ Λ * (2 * ‖abCoord g x‖) := by
    have h1 : ‖g.frame x‖ ≤ 2 * ‖abCoord g x‖ := frame_norm_le_of_abCoord g x le_rfl
    have h2 : x = (g.frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane) (g.frame x) := by simp
    calc ‖x‖ = ‖(g.frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane) (g.frame x)‖ := by rw [← h2]
      _ ≤ Λ * ‖g.frame x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Λ * (2 * ‖abCoord g x‖) := by gcongr
  calc μ.val x ≤ c * ‖x‖ := hc x
    _ ≤ c * (Λ * (2 * ‖abCoord g x‖)) := by gcongr
    _ = c * (Λ * 2) * ‖abCoord g x‖ := by ring

/-- The maximum norm of the `(A,B)` coordinates is bounded by a constant times `μ`. -/
theorem exists_abCoord_le_mu (μ : PlaneNorm) (g : RoadGeometry f) :
    ∃ L : ℝ, 0 < L ∧ ∀ x : Plane, ‖abCoord g x‖ ≤ L * μ.val x := by
  obtain ⟨c, hc0, hc⟩ := Convex.exists_pos_mul_norm_le (μ := μ.val) μ.property
  set F : ℝ := ‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ with hF
  have hF0 : 0 ≤ F := norm_nonneg _
  refine ⟨2 * (F + 1) / c, by positivity, fun x => ?_⟩
  have h1 : ‖g.frame x‖ ≤ F * ‖x‖ := ContinuousLinearMap.le_opNorm (g.frame : Plane →L[ℝ] (Fin 2 →
    ℝ)) x
  have h2 : ‖x‖ ≤ μ.val x / c := by rw [le_div_iff₀ hc0]; linarith [hc x]
  calc ‖abCoord g x‖ ≤ 2 * ‖g.frame x‖ := abCoord_norm_le_frame g x
    _ ≤ 2 * (F * ‖x‖) := by gcongr
    _ ≤ 2 * ((F + 1) * (μ.val x / c)) := by
        have : 0 ≤ μ.val x / c := (norm_nonneg x).trans h2
        gcongr
        · linarith
    _ = 2 * (F + 1) / c * μ.val x := by ring

/-! ### The endpoints of the flat face -/

/-- At an endpoint `e` of the flat face, `h e = 1` and `μ e = 1`. -/
theorem h_eq_one_of_endpoint (f : FlatFace μ) {e : Plane} (he : e = f.a ∨ e = f.b) :
    f.h e = 1 ∧ μ.val e = 1 := by
  rcases he with he | he
  · have : e ∈ {x : Plane | μ.val x ≤ 1 ∧ f.h x = 1} := by
      rw [f.contact_eq, he]; exact left_mem_segment ℝ _ _
    exact ⟨this.2, he ▸ f.norm_a⟩
  · have : e ∈ {x : Plane | μ.val x ≤ 1 ∧ f.h x = 1} := by
      rw [f.contact_eq, he]; exact right_mem_segment ℝ _ _
    exact ⟨this.2, he ▸ f.norm_b⟩

/-! ### The tilt -/

theorem tilt_nonneg' (n : ℕ+) : 0 ≤ tilt n := by
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
  have h2 : 1 / (2 * (n : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact h1
  unfold tilt
  linarith

theorem tilt_le_one' (n : ℕ+) : tilt n ≤ 1 := by
  have h : 0 ≤ 1 / (2 * (n : ℝ) ^ 2) := by positivity
  unfold tilt
  linarith

/-! ### Vertices of a walk -/

theorem getD_zero {s₁ : ℤ × ℤ} (γ : grid.Walk 0 s₁) : γ.support.getD 0 0 = 0 := by
  cases γ <;> simp

theorem getD_length {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) : γ.support.getD γ.length s₀ = s₁ := by
  rw [← MarksOnPathAux.getVert_eq_getD γ (by simp), γ.getVert_length]

end AhlbergHoffman.Strict.Improvement.FineIncrementsAux
