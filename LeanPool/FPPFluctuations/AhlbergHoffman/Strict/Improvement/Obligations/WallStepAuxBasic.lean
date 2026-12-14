/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Basic helpers for `wallStep`

* `exists_slice`: the vertices of the slice `γ[i, k]` of a lattice walk are the vertices `γ(m)` with
  `i ≤ m ≤ k`, and the slice is itself a lattice walk between the endpoints.
* `tEquiv`: the coordinates `(ξ₁, y)` of the scaled plane as a continuous linear equivalence of the
plane,
  with `ξ₁ = abCoord g (n⁻¹ x) 0` and `y = uyCoord g (n⁻¹ x) 1`, so that the planar separation lemma
  `wall_crossing` applies to the `(A,B)` coordinates of scaled space.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement.WallStepAux

/-! ### Slices of a walk -/

theorem getVert_eq_getD {s₁ : ℤ × ℤ} (γ : grid.Walk 0 s₁) {i : ℕ} (hi : i < γ.support.length) :
    γ.getVert i = γ.support.getD i 0 := by
  rw [SimpleGraph.Walk.getVert_eq_getD_support, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- The slice `γ[i, k]` is a lattice walk whose vertices are the vertices `γ(m)`, `i ≤ m ≤ k`. -/
theorem exists_slice {s₁ : ℤ × ℤ} (γ : grid.Walk 0 s₁) {i k : ℕ} (hik : i ≤ k)
    (hk : k < γ.support.length) :
    ∃ γ' : grid.Walk (γ.support.getD i 0) (γ.support.getD k 0),
      ∀ y ∈ γ'.support, ∃ m, i ≤ m ∧ m ≤ k ∧ y = γ.support.getD m 0 := by
  have hlen : k ≤ γ.length := by rw [SimpleGraph.Walk.length_support] at hk; omega
  have hi : i < γ.support.length := by omega
  have h1 : γ.getVert i = γ.support.getD i 0 := getVert_eq_getD γ hi
  have h2 : (γ.drop i).getVert (k - i) = γ.support.getD k 0 := by
    rw [SimpleGraph.Walk.drop_getVert, show i + (k - i) = k by omega]
    exact getVert_eq_getD γ hk
  refine ⟨((γ.drop i).take (k - i)).copy h1 h2, ?_⟩
  intro y hy
  rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_take,
    SimpleGraph.Walk.drop_support_eq_support_drop_min, List.mem_iff_getElem] at hy
  obtain ⟨m, hm, rfl⟩ := hy
  rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)] at hm
  refine ⟨i + m, by omega, by omega, ?_⟩
  rw [List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega)]
  simp [Nat.min_eq_left (show i ≤ γ.length by omega)]

/-! ### The coordinates `(ξ₁, y)` as a linear equivalence -/

variable {μ : PlaneNorm} {f : FlatFace μ}

theorem s_pos' (g : RoadGeometry f) : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos

theorem s_lt' (g : RoadGeometry f) : (g.s : ℝ) < 1 / 4 := by
  have h := (Rat.cast_lt (K := ℝ)).2 g.s_lt
  simpa using h

theorem d_pos (g : RoadGeometry f) : 0 < 1 - (g.s : ℝ) ^ 2 := by
  have h0 := s_pos' g
  have h1 := s_lt' g
  nlinarith

/-- The upper triangular linear map `(a, b) ↦ (c₁ a + c₂ b, c₃ b)` of `Fin 2 → ℝ`. -/
noncomputable def shear (c₁ c₂ c₃ : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![c₁ * v 0 + c₂ * v 1, c₃ * v 1]
  map_add' v w := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring

theorem shear_apply (c₁ c₂ c₃ : ℝ) (v : Fin 2 → ℝ) :
    shear c₁ c₂ c₃ v = ![c₁ * v 0 + c₂ * v 1, c₃ * v 1] := rfl

/-- The coordinates `(ξ₁, y)` of the scaled point, as a continuous linear equivalence of the plane.
-/
noncomputable def tEquiv (g : RoadGeometry f) (n : ℕ+) : Plane ≃L[ℝ] (Fin 2 → ℝ) :=
  g.frame.trans
    (LinearEquiv.ofLinearMap
      (shear (1 / ((1 - (g.s : ℝ) ^ 2) * (n : ℝ))) (-(g.s : ℝ) / ((1 - (g.s : ℝ) ^ 2) * (n : ℝ)))
        (1 / (n : ℝ)))
      (shear ((1 - (g.s : ℝ) ^ 2) * (n : ℝ)) ((g.s : ℝ) * (n : ℝ)) (n : ℝ))
      (by
        have hd := (d_pos g).ne'
        have hn : (n : ℝ) ≠ 0 := by positivity
        refine LinearMap.ext fun v => ?_
        ext i
        fin_cases i
        · simp [shear_apply]
          field_simp
          ring
        · simp [shear_apply])
      (by
        have hd := (d_pos g).ne'
        have hn : (n : ℝ) ≠ 0 := by positivity
        refine LinearMap.ext fun v => ?_
        ext i
        fin_cases i
        · simp [shear_apply]
          field_simp
          ring
        · simp [shear_apply])).toContinuousLinearEquiv

theorem tEquiv_apply_zero (g : RoadGeometry f) (n : ℕ+) (x : Plane) :
    tEquiv g n x 0 = abCoord g ((1 / (n : ℝ)) • x) 0 := by
  have hd := (d_pos g).ne'
  have hn : (n : ℝ) ≠ 0 := by positivity
  simp [tEquiv, shear_apply, abCoord]
  field_simp
  ring

theorem tEquiv_apply_one (g : RoadGeometry f) (n : ℕ+) (x : Plane) :
    tEquiv g n x 1 = uyCoord g ((1 / (n : ℝ)) • x) 1 := by
  have hd := (d_pos g).ne'
  have hn : (n : ℝ) ≠ 0 := by positivity
  simp [tEquiv, shear_apply, uyCoord, abCoord]
  field_simp
  ring

end AhlbergHoffman.Strict.Improvement.WallStepAux
