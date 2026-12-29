/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallCrossing
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallStripAux
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Basic helpers for `markCut_exists`

* `abEquiv`: the `(A,B)` coordinates of scaled space as a continuous linear equivalence of the
plane, so that
  `wall_crossing` applies to them.
* `exists_subwalk`: the slice `γ[e, k]` of a lattice walk is a lattice walk through the vertices
`γ(m)`,
  `e ≤ m ≤ k`.
* `abCoord_track`: a point within the tracking radius of the nominal line of a grid road, in the
oblique norm, is
  within `1` of its nominal point in `(A,B)` coordinates, once `n` is large.
* `strip_B`, `strip_A`: the strip of a grid `B`-wall and of a grid `A`-wall in `(A,B)` coordinates,
with the nominal
  clock as longitudinal coordinate.
* `meets_wall_gen`: a slice of a lattice walk in a slab with its two endpoints on the two sides of a
tracked wall
  has a vertex that is a vertex occurrence of the wall.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.MarkCutExistsAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-! ### The `(A,B)` coordinates of scaled space as a linear equivalence -/

/-- The linear map `(a, b) ↦ (c₁ a + c₂ b, c₂ a + c₁ b)` of `Fin 2 → ℝ`. -/
noncomputable def symShear (c₁ c₂ : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![c₁ * v 0 + c₂ * v 1, c₂ * v 0 + c₁ * v 1]
  map_add' v w := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring

theorem symShear_apply (c₁ c₂ : ℝ) (v : Fin 2 → ℝ) :
    symShear c₁ c₂ v = ![c₁ * v 0 + c₂ * v 1, c₂ * v 0 + c₁ * v 1] := rfl

theorem one_sub_sq_pos (g : RoadGeometry f) : 0 < 1 - (g.s : ℝ) ^ 2 := by
  have h0 := WallStripAux.s_pos_real g
  have h1 := WallStripAux.s_lt_real g
  nlinarith

/-- The `(A,B)` coordinates of the scaled point, as a continuous linear equivalence of the plane. -/
noncomputable def abEquiv (g : RoadGeometry f) (n : ℕ+) : Plane ≃L[ℝ] (Fin 2 → ℝ) :=
  g.frame.trans
    (LinearEquiv.ofLinearMap
      (symShear (1 / ((1 - (g.s : ℝ) ^ 2) * (n : ℝ))) (-(g.s : ℝ) / ((1 - (g.s : ℝ) ^ 2) * (n :
        ℝ))))
      (symShear (n : ℝ) ((g.s : ℝ) * (n : ℝ)))
      (by
        have hd := (one_sub_sq_pos g).ne'
        have hn : (n : ℝ) ≠ 0 := by positivity
        refine LinearMap.ext fun v => ?_
        ext i
        fin_cases i
        · simp [symShear_apply]
          field_simp
          ring
        · simp [symShear_apply]
          field_simp
          ring)
      (by
        have hd := (one_sub_sq_pos g).ne'
        have hn : (n : ℝ) ≠ 0 := by positivity
        refine LinearMap.ext fun v => ?_
        ext i
        fin_cases i
        · simp [symShear_apply]
          field_simp
          ring
        · simp [symShear_apply]
          field_simp
          ring)).toContinuousLinearEquiv

theorem abEquiv_apply (g : RoadGeometry f) (n : ℕ+) (x : Plane) (i : Fin 2) :
    abEquiv g n x i = abCoord g ((1 / (n : ℝ)) • x) i := by
  have hd := (one_sub_sq_pos g).ne'
  have hn : (n : ℝ) ≠ 0 := by positivity
  fin_cases i
  · simp [abEquiv, symShear_apply, abCoord]
    field_simp
    ring
  · simp [abEquiv, symShear_apply, abCoord]
    field_simp
    ring

/-! ### Slices of a lattice walk -/

/-- The slice `γ[e, k]` of a lattice walk is a lattice walk whose vertices are the vertices `γ(m)`,
`e ≤ m ≤ k`. -/
theorem exists_subwalk {u v : ℤ × ℤ} (γ : grid.Walk u v) {e k : ℕ} (hek : e ≤ k) :
    ∃ σ : grid.Walk (γ.getVert e) (γ.getVert k),
      ∀ y ∈ σ.support, ∃ m, e ≤ m ∧ m ≤ k ∧ y = γ.getVert m := by
  have h2 : (γ.drop e).getVert (k - e) = γ.getVert k := by
    rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_cancel' hek]
  refine ⟨((γ.drop e).take (k - e)).copy rfl h2, ?_⟩
  intro y hy
  rw [SimpleGraph.Walk.mem_support_iff_exists_getVert] at hy
  obtain ⟨n, hn, hnl⟩ := hy
  rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert,
    SimpleGraph.Walk.drop_getVert] at hn
  refine ⟨e + ((k - e) ⊓ n), by omega, by omega, hn.symm⟩

/-! ### Tracking in `(A,B)` coordinates -/

/-- A point within the tracking radius `r = s/1000` of the nominal line through the lattice rounding
`z` of `n Y`, in
the oblique norm, is within `1` of the nominal point `Y + τ d` in the `(A,B)` coordinates,
  for `n` large (`s < 1/4`,
Part V, (3.4); lattice rounding errors at most `2 K_lat/n`, Part V, Section 8). -/
theorem abCoord_track (g : RoadGeometry f) (n : ℕ+)
    (hn : 8 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1) ≤ (n : ℝ))
    (Y q d : Plane) (τ : ℝ) (z : ℤ × ℤ) (hz : z = latticeFloor ((n : ℝ) • Y))
    (ht : ‖g.frame (q - (1 / (n : ℝ)) • toPlane z - τ • d)‖ ≤ (g.s : ℝ) / 1000) (i : Fin 2) :
    |abCoord g q i - (abCoord g Y i + τ * abCoord g d i)| ≤ 1 := by
  have hs1 := WallStripAux.s_lt_real g
  have hC0 : 0 ≤ ‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ := norm_nonneg _
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  obtain ⟨e, he⟩ : ∃ e : Plane, e = q - (1 / (n : ℝ)) • toPlane z - τ • d := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Plane, w = (1 / (n : ℝ)) • toPlane z - Y := ⟨_, rfl⟩
  rw [← he] at ht
  have hww : w = (1 / (n : ℝ)) • (toPlane (latticeFloor ((n : ℝ) • Y)) - (n : ℝ) • Y) := by
    rw [hw, hz, smul_sub, smul_smul, one_div, inv_mul_cancel₀ hnpos.ne', one_smul]
  have hwn : ‖g.frame w‖ ≤ 1 / 4 := by
    have h1 : ‖g.frame w‖ ≤ (1 / (n : ℝ)) * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ * 2) := by
      rw [hww, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact ((g.frame : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (WallStripAux.norm_toPlane_latticeFloor_sub_le _) hC0)
    have h2 : (1 / (n : ℝ)) * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ * 2) ≤ 1 / 4 := by
      rw [one_div, inv_mul_le_iff₀ hnpos]
      nlinarith
    linarith
  have hy : q = e + w + Y + τ • d := by rw [he, hw]; module
  have key : abCoord g q i - (abCoord g Y i + τ * abCoord g d i) = abCoord g e i + abCoord g w i :=
  by
    have h : abCoord g q = abCoord g e + abCoord g w + abCoord g Y + τ • abCoord g d := by
      rw [hy, WallStripAux.abCoord_add, WallStripAux.abCoord_add, WallStripAux.abCoord_add,
        WallStripAux.abCoord_smul]
    rw [h]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [key]
  have h1 := WallStripAux.abCoord_apply_abs_le g e i
  have h2 := WallStripAux.abCoord_apply_abs_le g w i
  refine (abs_add_le _ _).trans ?_
  have : ‖g.frame e‖ ≤ 1 / 4 := ht.trans (by linarith)
  linarith

theorem gridRoad_true (g : RoadGeometry f) (n : ℕ+) (j : ℤ) :
    gridRoad g n 0 (true, j) =
      ⟨true, latticeFloor ((n : ℝ) • ((j : ℝ) • directionA g + (0 : ℝ) • directionB g)), (true, j)⟩
      := by
  simp [gridRoad]

theorem gridRoad_false (g : RoadGeometry f) (n : ℕ+) (j : ℤ) :
    gridRoad g n 0 (false, j) =
      ⟨false, latticeFloor ((n : ℝ) • ((j : ℝ) • directionB g)), (false, j)⟩ := by
  simp [gridRoad]

/-- The strip of the grid `B`-wall on `ξ₁ = i`: the vertical coordinate `ξ₁` is within `1` of `i`
and the
horizontal coordinate `ξ₂` is within `1` of the nominal clock. -/
theorem strip_B (g : RoadGeometry f) (n : ℕ+)
    (hn : 8 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1) ≤ (n : ℝ)) (i : ℤ) (p : ParametrizedWalk)
    (ht : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint p u -
      (1 / (n : ℝ)) • toPlane (gridRoad g n 0 (true, i)).shift -
      p.val.2 u • copyDirection g (gridRoad g n 0 (true, i)))‖ ≤ (g.s : ℝ) / 1000) (u : ℝ) :
    |abCoord g ((1 / (n : ℝ)) • walkPoint p u) 0 - (i : ℝ)| ≤ 1 ∧
      |abCoord g ((1 / (n : ℝ)) • walkPoint p u) 1 - p.val.2 u| ≤ 1 := by
  have hdir : copyDirection g (gridRoad g n 0 (true, i)) = directionB g := by
    rw [gridRoad_true]; rfl
  have hY : abCoord g ((i : ℝ) • directionA g + (0 : ℝ) • directionB g) = ![(i : ℝ), 0] := by
    rw [WallStripAux.abCoord_add, WallStripAux.abCoord_smul, WallStripAux.abCoord_smul,
      WallStripAux.abCoord_directionA, WallStripAux.abCoord_directionB]
    ext k
    fin_cases k <;> simp
  have hu := ht u
  rw [hdir] at hu
  have h := fun k => abCoord_track g n hn ((i : ℝ) • directionA g + (0 : ℝ) • directionB g)
    ((1 / (n : ℝ)) • walkPoint p u) (directionB g) (p.val.2 u) (gridRoad g n 0 (true, i)).shift
    (by rw [gridRoad_true]) hu k
  rw [hY, WallStripAux.abCoord_directionB] at h
  constructor
  · simpa using h 0
  · simpa using h 1

/-- The strip of the grid `A`-wall on `ξ₂ = i`: the coordinate `ξ₂` is within `1` of `i` and the
coordinate `ξ₁` is
within `1` of the nominal clock. -/
theorem strip_A (g : RoadGeometry f) (n : ℕ+)
    (hn : 8 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1) ≤ (n : ℝ)) (i : ℤ) (p : ParametrizedWalk)
    (ht : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint p u -
      (1 / (n : ℝ)) • toPlane (gridRoad g n 0 (false, i)).shift -
      p.val.2 u • copyDirection g (gridRoad g n 0 (false, i)))‖ ≤ (g.s : ℝ) / 1000) (u : ℝ) :
    |abCoord g ((1 / (n : ℝ)) • walkPoint p u) 1 - (i : ℝ)| ≤ 1 ∧
      |abCoord g ((1 / (n : ℝ)) • walkPoint p u) 0 - p.val.2 u| ≤ 1 := by
  have hdir : copyDirection g (gridRoad g n 0 (false, i)) = directionA g := by
    rw [gridRoad_false]; rfl
  have hY : abCoord g ((i : ℝ) • directionB g) = ![0, (i : ℝ)] := by
    rw [WallStripAux.abCoord_smul, WallStripAux.abCoord_directionB]
    ext k
    fin_cases k <;> simp
  have hu := ht u
  rw [hdir] at hu
  have h := fun k => abCoord_track g n hn ((i : ℝ) • directionB g)
    ((1 / (n : ℝ)) • walkPoint p u) (directionA g) (p.val.2 u) (gridRoad g n 0 (false, i)).shift
    (by rw [gridRoad_false]) hu k
  rw [hY, WallStripAux.abCoord_directionA] at h
  constructor
  · simpa using h 1
  · simpa using h 0

/-! ### Planar separation for a tracked wall -/

/-- A slice of a lattice walk in a slab whose two endpoints lie on the two sides of the strip of a
tracked wall
has a vertex that is a vertex occurrence of the wall (`wall_crossing`). -/
theorem meets_wall_gen (g : RoadGeometry f) (n : ℕ+) (t t' : Fin 2) (htt : t ≠ t') (w lo hi : ℝ)
    (p : ParametrizedWalk)
    (hs : ∀ u : ℝ, |abCoord g ((1 / (n : ℝ)) • walkPoint p u) t - w| ≤ 1 ∧
      |abCoord g ((1 / (n : ℝ)) • walkPoint p u) t' - p.val.2 u| ≤ 1)
    {a b : ℤ × ℤ} (γ : grid.Walk a b)
    (hbox : ∀ y ∈ γ.support, lo < abCoord g ((1 / (n : ℝ)) • toPlane y) t' ∧
      abCoord g ((1 / (n : ℝ)) • toPlane y) t' < hi)
    (hends : (abCoord g ((1 / (n : ℝ)) • toPlane a) t < w - 1 ∧
        w + 1 < abCoord g ((1 / (n : ℝ)) • toPlane b) t) ∨
      (abCoord g ((1 / (n : ℝ)) • toPlane b) t < w - 1 ∧
        w + 1 < abCoord g ((1 / (n : ℝ)) • toPlane a) t)) :
    ∃ y ∈ γ.support, ∃ j : ℤ, p.val.1 j = y := by
  have hT := abEquiv_apply g n
  have hspan : ∃ uLo uHi : ℝ, abEquiv g n (walkPoint p uLo) t' ≤ lo ∧
      hi ≤ abEquiv g n (walkPoint p uHi) t' := by
    obtain ⟨-, -, hbot, htop, -⟩ := p.property
    obtain ⟨uLo, huLo⟩ := ((tendsto_atBot.1 hbot) (lo - 1)).exists
    obtain ⟨uHi, huHi⟩ := ((tendsto_atTop.1 htop) (hi + 1)).exists
    refine ⟨uLo, uHi, ?_, ?_⟩
    · rw [hT]
      have := abs_le.1 (hs uLo).2
      linarith [this.1, this.2]
    · rw [hT]
      have := abs_le.1 (hs uHi).2
      linarith [this.1, this.2]
  have hstrip : ∀ u : ℝ, |abEquiv g n (walkPoint p u) t - w| ≤ 1 := fun u => by
    rw [hT]; exact (hs u).1
  rcases hends with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · exact wall_crossing (abEquiv g n) t t' htt w 1 lo hi p hstrip hspan γ
      (fun y hy => by rw [hT]; exact hbox y hy) (by rw [hT]; exact hl) (by rw [hT]; exact hr)
  · obtain ⟨y, hy, j, hj⟩ := wall_crossing (abEquiv g n) t t' htt w 1 lo hi p hstrip hspan γ.reverse
      (fun y hy => by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy
        rw [hT]; exact hbox y hy)
      (by rw [hT]; exact hr) (by rw [hT]; exact hl)
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy
    exact ⟨y, hy, j, hj⟩

end AhlbergHoffman.Strict.Improvement.MarkCutExistsAux
