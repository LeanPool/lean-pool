/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallStripAux
public import Mathlib.Data.Set.Finite.List

/-!
# Helpers for `crossingMinimizer_spec`: the deterministic facts

* Loop erasure (`SimpleGraph.Walk.bypass`) keeps an admissible crossing admissible (the support of
the bypass is a
  sublist of the support, so the vertex conditions and the drawdown condition are inherited) and
  does not increase `linkCost`
  (the darts of the bypass are a sublist of the darts, and the cost of a link crossing depends on
  the walk only through its
  endpoints and `walkExcess`).
* The vertices of an admissible crossing lie in a finite set of lattice points (`u = x̂₀ - s x̂₁`
and `y = x̂₁` are the frame
  coordinates up to a shear).
* A walk tracking its nominal line has finitely many occurrences in a bounded region.
* Hence the set of simple admissible crossings is finite.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.CrossingMinimizerSpecAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### Loop erasure -/

/-- Loop erasure keeps a crossing admissible. -/
theorem isAdmissibleCrossing_bypass (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (j k : ℤ) {a b : ℤ × ℤ}
    (γ : grid.Walk a b) (h : IsAdmissibleCrossing g n φ j k γ) :
    IsAdmissibleCrossing g n φ j k γ.bypass := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun v hv => h1 v (γ.support_bypass_subset_support hv), ?_⟩
  obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.1
    γ.support_bypass_sublist_support
  intro i₁ i₂ hi
  have e1 : γ.bypass.support[i₁] = γ.support[e i₁] := by simpa using he i₁
  have e2 : γ.bypass.support[i₂] = γ.support[e i₂] := by simpa using he i₂
  rw [e1, e2]
  exact h2 (e i₁) (e i₂) (e.monotone hi)

/-- Loop erasure does not increase the cost of a crossing. -/
theorem linkCost_bypass_le (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (x : World π.U (Bool × ℤ))
    (a a' : ℤ)
    (γ : grid.Walk ((copyWalk π (gridRoad g n φ (true, j)) x).val.1 a)
      ((copyWalk π (gridRoad g n φ (true, j + 1)) x).val.1 a')) :
    linkCost π φ j k x a a' γ.bypass ≤ linkCost π φ j k x a a' γ := by
  have hc : walkCost x.1 γ.bypass ≤ walkCost x.1 γ := by
    unfold walkCost
    exact (γ.darts_bypass_sublist_darts.map
      (fun d => x.1 ⟨d.edge, d.edge_mem⟩)).sum_le_sum (fun _ _ => zero_le)
  have hc' : (walkCost x.1 γ.bypass : ℝ) ≤ walkCost x.1 γ := by exact_mod_cast hc
  unfold linkCost walkExcess
  linarith

/-! ### The region of an admissible crossing -/

/-- The coordinate `u` of the basis `(v, B)` is `x̂₀ - s x̂₁` in frame coordinates. -/
theorem uyCoord_zero_eq (g : RoadGeometry f) (z : Plane) :
    uyCoord g z 0 = g.frame z 0 - (g.s : ℝ) * g.frame z 1 := by
  have hd := WallStripAux.one_sub_sq_ne_zero g
  simp only [uyCoord, abCoord, Matrix.cons_val_zero]
  field_simp

/-- The coordinate `y` of the basis `(v, B)` is the second frame coordinate `x̂₁`. -/
theorem uyCoord_one_eq (g : RoadGeometry f) (z : Plane) : uyCoord g z 1 = g.frame z 1 := by
  have hd := WallStripAux.one_sub_sq_ne_zero g
  simp only [uyCoord, abCoord, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- The bound on the oblique norm of the scaled position of a vertex satisfying the vertex
conditions of an admissible
crossing. -/
noncomputable def regionBound (g : RoadGeometry f) (j k : ℤ) : ℝ :=
  (|(j : ℝ) * (1 - (g.s : ℝ) ^ 2) - backAllowance g| + |((j : ℝ) + 1) * (1 - (g.s : ℝ) ^ 2) +
  backAllowance g| +
      (g.s : ℝ) * (|rowHeight g k| + bandWidth g)) + (|rowHeight g k| + bandWidth g)

/-- A vertex satisfying the vertex conditions of an admissible crossing has bounded oblique norm. -/
theorem norm_frame_le_regionBound (g : RoadGeometry f) (n : ℕ+) (j k : ℤ) (v : ℤ × ℤ)
    (h : |uyCoord g ((1 / (n : ℝ)) • toPlane v) 1 - rowHeight g k| ≤ bandWidth g ∧
      (j : ℝ) * (1 - (g.s : ℝ) ^ 2) - backAllowance g ≤ uyCoord g ((1 / (n : ℝ)) • toPlane v) 0 ∧
      uyCoord g ((1 / (n : ℝ)) • toPlane v) 0 ≤ ((j : ℝ) + 1) * (1 - (g.s : ℝ) ^ 2) + backAllowance
      g) :
    ‖g.frame ((1 / (n : ℝ)) • toPlane v)‖ ≤ regionBound g j k := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [uyCoord_one_eq] at h1
  rw [uyCoord_zero_eq] at h2 h3
  have hs := WallStripAux.s_pos_real g
  set z := g.frame ((1 / (n : ℝ)) • toPlane v) with hz
  set L := (j : ℝ) * (1 - (g.s : ℝ) ^ 2) - backAllowance g
  set H := ((j : ℝ) + 1) * (1 - (g.s : ℝ) ^ 2) + backAllowance g
  have hb : 0 ≤ bandWidth g := by unfold bandWidth; positivity
  have hz1 : |z 1| ≤ |rowHeight g k| + bandWidth g := by
    have := abs_sub_abs_le_abs_sub (z 1) (rowHeight g k)
    linarith
  have hu : |z 0 - (g.s : ℝ) * z 1| ≤ |L| + |H| := by
    rw [abs_le]
    constructor <;> cases abs_cases L <;> cases abs_cases H <;> linarith
  have hz0 : |z 0| ≤ |L| + |H| + (g.s : ℝ) * (|rowHeight g k| + bandWidth g) := by
    have : |z 0| ≤ |z 0 - (g.s : ℝ) * z 1| + (g.s : ℝ) * |z 1| := by
      calc |z 0| = |(z 0 - (g.s : ℝ) * z 1) + (g.s : ℝ) * z 1| := by ring_nf
        _ ≤ |z 0 - (g.s : ℝ) * z 1| + |(g.s : ℝ) * z 1| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_of_pos hs]
    have h2' : (g.s : ℝ) * |z 1| ≤ (g.s : ℝ) * (|rowHeight g k| + bandWidth g) :=
      mul_le_mul_of_nonneg_left hz1 hs.le
    linarith
  have hrb : regionBound g j k = (|L| + |H| + (g.s : ℝ) * (|rowHeight g k| + bandWidth g)) +
      (|rowHeight g k| + bandWidth g) := rfl
  have hr0 := abs_nonneg (rowHeight g k)
  have hL := abs_nonneg L
  have hH := abs_nonneg H
  have hsb : 0 ≤ (g.s : ℝ) * (|rowHeight g k| + bandWidth g) := by positivity
  refine (pi_norm_le_iff_of_nonneg ?_).2 fun i => ?_
  · rw [hrb]; linarith
  · fin_cases i
    · simp only [Fin.zero_eta, Real.norm_eq_abs]
      rw [hrb]; linarith
    · simp only [Fin.mk_one, Real.norm_eq_abs]
      rw [hrb]; linarith

/-- The lattice points of bounded oblique norm (at scale `n`) form a finite set. -/
theorem finite_region (g : RoadGeometry f) (n : ℕ+) (M : ℝ) :
    {v : ℤ × ℤ | ‖g.frame ((1 / (n : ℝ)) • toPlane v)‖ ≤ M}.Finite := by
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  set R : ℝ := (n : ℝ) * (‖(g.frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * M) with hR
  refine ((Set.finite_Icc (-⌈R⌉) ⌈R⌉).prod (Set.finite_Icc (-⌈R⌉) ⌈R⌉)).subset ?_
  intro v hv
  have hv' : ‖g.frame ((1 / (n : ℝ)) • toPlane v)‖ ≤ M := hv
  have h1 : ‖(1 / (n : ℝ)) • toPlane v‖ ≤ ‖(g.frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * M := by
    have := (g.frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane).le_opNorm (g.frame ((1 / (n : ℝ)) • toPlane v))
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at this
    exact this.trans (mul_le_mul_of_nonneg_left hv' (norm_nonneg _))
  have h2 : ‖toPlane v‖ ≤ R := by
    have : ‖(1 / (n : ℝ)) • toPlane v‖ = (1 / (n : ℝ)) * ‖toPlane v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [this] at h1
    have h3 : ‖toPlane v‖ = (n : ℝ) * ((1 / (n : ℝ)) * ‖toPlane v‖) := by field_simp
    rw [h3, hR]
    exact mul_le_mul_of_nonneg_left h1 hn.le
  have hc : ∀ i : Fin 2, |(toPlane v) i| ≤ R := fun i => by
    have := PiLp.norm_apply_le (toPlane v) i
    rw [Real.norm_eq_abs] at this
    exact this.trans h2
  have hc0 := hc 0
  have hc1 := hc 1
  simp only [toPlane] at hc0 hc1
  simp only [Set.mem_prod, Set.mem_Icc]
  have hceil := Int.le_ceil R
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have := (abs_le.1 (by simpa using hc0)).1
    have h' : (-(⌈R⌉ : ℝ)) ≤ (v.1 : ℝ) := by linarith
    exact_mod_cast h'
  · have := (abs_le.1 (by simpa using hc0)).2
    have h' : (v.1 : ℝ) ≤ (⌈R⌉ : ℝ) := by linarith
    exact_mod_cast h'
  · have := (abs_le.1 (by simpa using hc1)).1
    have h' : (-(⌈R⌉ : ℝ)) ≤ (v.2 : ℝ) := by linarith
    exact_mod_cast h'
  · have := (abs_le.1 (by simpa using hc1)).2
    have h' : (v.2 : ℝ) ≤ (⌈R⌉ : ℝ) := by linarith
    exact_mod_cast h'

end AhlbergHoffman.Strict.Improvement.CrossingMinimizerSpecAux
