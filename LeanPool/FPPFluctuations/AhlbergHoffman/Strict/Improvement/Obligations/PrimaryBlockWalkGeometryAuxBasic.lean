/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkChainAuxGeom

/-!
# Helpers for `primaryBlockWalk_geometry`: vertex-level geometry of lattice walks

Source: Part V, Sections 9.1 and 9.5 (every backward displacement of the concatenation is at most
`C_b s`).

Deterministic facts about the walks of `Core/BlockWalk.lean`, in the `(A, B)` coordinates `(ξ₁, ξ₂)`
of the scaled vertices:

* `vx g n w i k` is the coordinate `k` of the scaled `i`-th vertex of the walk `w`;
* `VGood g n lo hi δ B w`: at the vertices of `w` the abscissa lies in `[lo, hi]`, the height in
`[-B, B]`, and every
  backward step of the abscissa between two vertices (in the order of the walk) is at most `δ`;
* `VGood.append`: the concatenation of two such walks is such a walk, if the abscissa range of the
first
  exceeds the range of the second by at most `δ`;
* `VGood.real`: the pointwise (real occurrence coordinate) form: the height is bounded and the
backward displacement is at
  most `δ + ε` between any two points of the walk, where `ε` bounds the abscissa step of one edge.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkGeometryAux

open BlockWalkChainAux WallStripAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The coordinate `k` of the `(A, B)` coordinates of the scaled `i`-th vertex of the walk `w`. -/
noncomputable def vx (g : RoadGeometry f) (n : ℕ+) (w : AnyWalk) (i : ℕ) (k : Fin 2) : ℝ :=
  abCoord g ((1 / (n : ℝ)) • toPlane (w.2.2.getVert i)) k

/-- The vertex-level geometry of a walk: abscissa in `[lo, hi]`, height in `[-B, B]`, backward
drawdown at most `δ`.
-/
structure VGood (g : RoadGeometry f) (n : ℕ+) (lo hi δ B : ℝ) (w : AnyWalk) : Prop where
  range : ∀ i : ℕ, i ≤ w.length → lo ≤ vx g n w i 0 ∧ vx g n w i 0 ≤ hi
  band : ∀ i : ℕ, i ≤ w.length → |vx g n w i 1| ≤ B
  draw : ∀ i i' : ℕ, i ≤ i' → i' ≤ w.length → vx g n w i 0 ≤ vx g n w i' 0 + δ

variable {g : RoadGeometry f} {n : ℕ+}

/-! ### Concatenation -/

theorem getVert_append?_of_le {u v w : AnyWalk} (h : u.append? v = some w) {i : ℕ} (hi : i ≤
  u.length) :
    w.2.2.getVert i = u.2.2.getVert i := by
  unfold AnyWalk.append? at h
  split_ifs at h with he
  cases h
  simp only [SimpleGraph.Walk.getVert_append']
  split_ifs with hh
  · rfl
  · exact absurd hi hh

theorem getVert_append?_of_ge {u v w : AnyWalk} (h : u.append? v = some w) {i : ℕ} (hi : u.length ≤
  i) :
    w.2.2.getVert i = v.2.2.getVert (i - u.length) := by
  unfold AnyWalk.append? at h
  split_ifs at h with he
  cases h
  simp only [SimpleGraph.Walk.getVert_append, SimpleGraph.Walk.getVert_copy]
  split_ifs with hh
  · exact absurd hi (by simpa [AnyWalk.length] using hh)
  · rfl

theorem vx_append_le {u v w : AnyWalk} (h : u.append? v = some w) {i : ℕ} (hi : i ≤ u.length) (k :
  Fin 2) :
    vx g n w i k = vx g n u i k := by
  unfold vx
  rw [getVert_append?_of_le h hi]

theorem vx_append_ge {u v w : AnyWalk} (h : u.append? v = some w) {i : ℕ} (hi : u.length ≤
  i) (k : Fin 2) :
    vx g n w i k = vx g n v (i - u.length) k := by
  unfold vx
  rw [getVert_append?_of_ge h hi]

/-- The concatenation of two walks with vertex-level geometry: the abscissa range of the first
exceeds the range of the
second by at most `δ`. -/
theorem VGood.append {u v w : AnyWalk} (h : u.append? v = some w)
    {lo₁ hi₁ δ₁ B₁ lo₂ hi₂ δ₂ B₂ lo hi δ B : ℝ}
    (hu : VGood g n lo₁ hi₁ δ₁ B₁ u) (hv : VGood g n lo₂ hi₂ δ₂ B₂ v)
    (hlo₁ : lo ≤ lo₁) (hlo₂ : lo ≤ lo₂) (hhi₁ : hi₁ ≤ hi) (hhi₂ : hi₂ ≤ hi)
    (hδ₁ : δ₁ ≤ δ) (hδ₂ : δ₂ ≤ δ) (hδ : hi₁ - lo₂ ≤ δ) (hB₁ : B₁ ≤ B) (hB₂ : B₂ ≤ B) :
    VGood g n lo hi δ B w := by
  have hlen := AnyWalk.append?_length h
  refine ⟨fun i hi' => ?_, fun i hi' => ?_, fun i i' hii' hi'' => ?_⟩
  · by_cases hiu : i ≤ u.length
    · rw [vx_append_le h hiu]
      have := hu.range i hiu
      constructor <;> linarith [this.1, this.2]
    · rw [vx_append_ge h (by omega)]
      have := hv.range (i - u.length) (by omega)
      constructor <;> linarith [this.1, this.2]
  · by_cases hiu : i ≤ u.length
    · rw [vx_append_le h hiu]
      exact (hu.band i hiu).trans hB₁
    · rw [vx_append_ge h (by omega)]
      exact (hv.band (i - u.length) (by omega)).trans hB₂
  · by_cases hi'u : i' ≤ u.length
    · rw [vx_append_le h hi'u, vx_append_le h (hii'.trans hi'u)]
      linarith [hu.draw i i' hii' hi'u]
    · rw [vx_append_ge h (i := i') (by omega)]
      by_cases hiu : u.length ≤ i
      · rw [vx_append_ge h hiu]
        have := hv.draw (i - u.length) (i' - u.length) (by omega) (by omega)
        linarith
      · rw [not_le] at hiu
        rw [vx_append_le h hiu.le]
        have h1 := (hu.range i hiu.le).2
        have h2 := (hv.range (i' - u.length) (by omega)).1
        linarith

/-- Weakening the parameters. -/
theorem VGood.mono {lo hi δ B lo' hi' δ' B' : ℝ} {w : AnyWalk} (hw : VGood g n lo hi δ B w)
    (h1 : lo' ≤ lo) (h2 : hi ≤ hi') (h3 : δ ≤ δ') (h4 : B ≤ B') : VGood g n lo' hi' δ' B' w :=
  ⟨fun i hi => ⟨h1.trans (hw.range i hi).1, (hw.range i hi).2.trans h2⟩,
    fun i hi => (hw.band i hi).trans h4,
    fun i i' h h' => (hw.draw i i' h h').trans (by linarith)⟩

/-! ### The abscissa step of one edge -/

theorem norm_toPlane_sub_le_one {a b : ℤ × ℤ} (h : grid.Adj a b) : ‖toPlane b - toPlane a‖ ≤ 1 := by
  have key : ((b.1 : ℝ) - a.1) ^ 2 + ((b.2 : ℝ) - a.2) ^ 2 ≤ 1 := by
    unfold grid at h
    rw [SimpleGraph.fromRel_adj] at h
    obtain ⟨-, hr⟩ := h
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at hr
    rcases hr with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · subst h1; subst h2; simp
    · subst h1; subst h2; simp
    · subst h1; subst h2; simp
    · subst h1; subst h2; simp
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_one.2 ?_
  simpa [toPlane, sq_abs] using key

/-- The abscissa step of one edge is at most `2 ‖frame‖ / n`. -/
theorem vx_succ_sub_le (g : RoadGeometry f) (n : ℕ+) {w : AnyWalk} {i : ℕ} (hi : i < w.length) :
    |vx g n w (i + 1) 0 - vx g n w i 0| ≤ 2 * ‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ / (n : ℝ) := by
  have hadj := w.2.2.adj_getVert_succ hi
  have hd := norm_toPlane_sub_le_one hadj
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  have e : vx g n w (i + 1) 0 - vx g n w i 0 =
      abCoord g ((1 / (n : ℝ)) • (toPlane (w.2.2.getVert (i + 1)) - toPlane (w.2.2.getVert i))) 0 :=
      by
    unfold vx
    rw [smul_sub, abCoord_sub]
    rfl
  rw [e]
  refine (abCoord_apply_abs_le g _ 0).trans ?_
  have h1 : ‖g.frame ((1 / (n : ℝ)) • (toPlane (w.2.2.getVert (i + 1)) - toPlane (w.2.2.getVert
  i)))‖ ≤
      ‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ((1 / (n : ℝ)) * 1) := by
    refine ((g.frame : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  calc 2 * ‖g.frame ((1 / (n : ℝ)) • (toPlane (w.2.2.getVert (i + 1)) - toPlane (w.2.2.getVert i)))‖
      ≤ 2 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ((1 / (n : ℝ)) * 1)) := by linarith
    _ = 2 * ‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ / (n : ℝ) := by ring

/-! ### From vertices to points of the walk -/

/-- The vertices beyond the end of a walk repeat the last vertex. -/
theorem vx_clamp (g : RoadGeometry f) (n : ℕ+) (w : AnyWalk) (i : ℕ) (k : Fin 2) :
    vx g n w i k = vx g n w (min i w.length) k := by
  unfold vx
  rcases le_total i w.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, SimpleGraph.Walk.getVert_of_length_le _ h,
      show w.2.2.getVert w.length = w.2.2.getVert w.2.2.length from rfl,
      SimpleGraph.Walk.getVert_length]

theorem VGood.band_all {lo hi δ B : ℝ} {w : AnyWalk} (hw : VGood g n lo hi δ B w) (i : ℕ) :
    |vx g n w i 1| ≤ B := by
  rw [vx_clamp g n w i]
  exact hw.band _ (min_le_right _ _)

theorem VGood.draw_all {lo hi δ B : ℝ} {w : AnyWalk} (hw : VGood g n lo hi δ B w) {i i' : ℕ} (h : i
≤ i') :
    vx g n w i 0 ≤ vx g n w i' 0 + δ := by
  rw [vx_clamp g n w i, vx_clamp g n w i']
  exact hw.draw _ _ (min_le_min_right _ h) (min_le_right _ _)

theorem vx_step_all (g : RoadGeometry f) (n : ℕ+) {w : AnyWalk} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ i : ℕ, i < w.length → |vx g n w (i + 1) 0 - vx g n w i 0| ≤ ε) (i : ℕ) :
    |vx g n w (i + 1) 0 - vx g n w i 0| ≤ ε := by
  by_cases hi : i < w.length
  · exact hε i hi
  · rw [not_lt] at hi
    rw [vx_clamp g n w (i + 1), vx_clamp g n w i, min_eq_right hi, min_eq_right (by omega)]
    simpa using hε0

/-- The `(A, B)` coordinates of a point of the walk interpolate those of the two vertices of its
edge.
-/
theorem abCoord_pos (g : RoadGeometry f) (n : ℕ+) (w : AnyWalk) (y : ℝ) (k : Fin 2) :
    abCoord g ((1 / (n : ℝ)) • w.pos y) k =
      (1 - (y - ⌊y⌋₊)) * vx g n w ⌊y⌋₊ k + (y - ⌊y⌋₊) * vx g n w (⌊y⌋₊ + 1) k := by
  have e : (1 / (n : ℝ)) • w.pos y =
      (1 - (y - ⌊y⌋₊)) • ((1 / (n : ℝ)) • toPlane (w.2.2.getVert ⌊y⌋₊)) +
        (y - ⌊y⌋₊) • ((1 / (n : ℝ)) • toPlane (w.2.2.getVert (⌊y⌋₊ + 1))) := by
    unfold AnyWalk.pos
    module
  rw [e, abCoord_add, abCoord_smul g (1 - (y - ⌊y⌋₊)), abCoord_smul g (y - ⌊y⌋₊)]
  simp [vx]

/-- The pointwise form of `VGood`: the height is at most `B` at every point, and the backward
displacement between any two
points in the order of the walk is at most `δ + ε`, where `ε` bounds the abscissa step of one edge.
-/
theorem VGood.real {lo hi δ B ε : ℝ} {w : AnyWalk} (hw : VGood g n lo hi δ B w) (hδ : 0 ≤ δ) (hε0 :
0 ≤ ε)
    (hε : ∀ i : ℕ, i < w.length → |vx g n w (i + 1) 0 - vx g n w i 0| ≤ ε) :
    (∀ y : ℝ, 0 ≤ y → |abCoord g ((1 / (n : ℝ)) • w.pos y) 1| ≤ B) ∧
    (∀ y₁ y₂ : ℝ, 0 ≤ y₁ → y₁ ≤ y₂ →
      abCoord g ((1 / (n : ℝ)) • w.pos y₁) 0 ≤ abCoord g ((1 / (n : ℝ)) • w.pos y₂) 0 + (δ + ε)) :=
      by
  constructor
  · intro y hy
    rw [abCoord_pos]
    have h0 : 0 ≤ y - ⌊y⌋₊ := by linarith [Nat.floor_le hy]
    have h1 : y - ⌊y⌋₊ < 1 := by linarith [Nat.lt_floor_add_one y]
    have b0 := abs_le.1 (hw.band_all ⌊y⌋₊)
    have b1 := abs_le.1 (hw.band_all (⌊y⌋₊ + 1))
    rw [abs_le]
    constructor <;> nlinarith [b0.1, b0.2, b1.1, b1.2]
  · intro y₁ y₂ hy₁ hy₂
    have hy₂0 : 0 ≤ y₂ := hy₁.trans hy₂
    rw [abCoord_pos, abCoord_pos]
    set i₁ := ⌊y₁⌋₊ with hi₁
    set i₂ := ⌊y₂⌋₊ with hi₂
    have t₁0 : 0 ≤ y₁ - i₁ := by linarith [Nat.floor_le hy₁]
    have t₁1 : y₁ - i₁ < 1 := by linarith [Nat.lt_floor_add_one y₁]
    have t₂0 : 0 ≤ y₂ - i₂ := by linarith [Nat.floor_le hy₂0]
    have t₂1 : y₂ - i₂ < 1 := by linarith [Nat.lt_floor_add_one y₂]
    have hii : i₁ ≤ i₂ := Nat.floor_le_floor hy₂
    set θ₁ := y₁ - i₁ with hθ₁
    set θ₂ := y₂ - i₂ with hθ₂
    rcases hii.lt_or_eq with hlt | heq
    · have d1 := hw.draw_all (i := i₁) (i' := i₂) hii
      have d2 := hw.draw_all (i := i₁) (i' := i₂ + 1) (by omega)
      have d3 := hw.draw_all (i := i₁ + 1) (i' := i₂) (by omega)
      have d4 := hw.draw_all (i := i₁ + 1) (i' := i₂ + 1) (by omega)
      set A := vx g n w i₁ 0
      set A' := vx g n w (i₁ + 1) 0
      set C := vx g n w i₂ 0
      set C' := vx g n w (i₂ + 1) 0
      have v2 : (1 - θ₂) * C + θ₂ * C' + δ = (1 - θ₂) * (C + δ) + θ₂ * (C' + δ) := by ring
      have e1 : A ≤ (1 - θ₂) * C + θ₂ * C' + δ := by
        rw [v2]
        nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - θ₂) (by linarith : 0 ≤ C + δ - A),
          mul_nonneg t₂0 (by linarith : 0 ≤ C' + δ - A)]
      have e2 : A' ≤ (1 - θ₂) * C + θ₂ * C' + δ := by
        rw [v2]
        nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - θ₂) (by linarith : 0 ≤ C + δ - A'),
          mul_nonneg t₂0 (by linarith : 0 ≤ C' + δ - A')]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - θ₁) (by linarith : 0 ≤ (1 - θ₂) * C + θ₂ * C' + δ
      - A),
        mul_nonneg t₁0 (by linarith : 0 ≤ (1 - θ₂) * C + θ₂ * C' + δ - A')]
    · have hθ : θ₁ ≤ θ₂ := by
        have : y₁ - i₁ ≤ y₂ - i₂ := by rw [← heq]; linarith
        exact this
      have hst := vx_step_all g n hε0 hε i₁
      have hst' := abs_le.1 hst
      rw [← heq]
      set A := vx g n w i₁ 0
      set A' := vx g n w (i₁ + 1) 0
      have : (1 - θ₁) * A + θ₁ * A' - ((1 - θ₂) * A + θ₂ * A') = (θ₂ - θ₁) * (A - A') := by ring
      have h5 : (θ₂ - θ₁) * (A - A') ≤ (θ₂ - θ₁) * ε :=
        mul_le_mul_of_nonneg_left (by linarith [hst'.1, hst'.2]) (by linarith)
      have h6 : (θ₂ - θ₁) * ε ≤ ε := by nlinarith
      linarith

/-! ### Segments of a parametrized walk -/

theorem occWalk_getVert (p : ParametrizedWalk) (a : ℤ) :
    ∀ (k i : ℕ), i ≤ k → (occWalk p a k).getVert i = p.val.1 (a + i) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst this
    simp [occWalk]
  | succ k ih =>
    intro i hi
    simp only [occWalk, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.concat_eq_append,
      SimpleGraph.Walk.getVert_append']
    by_cases hik : i ≤ k
    · simp only [occWalk_length, hik, ↓reduceIte]
      exact ih i hik
    · have : i = k + 1 := by omega
      subst this
      simp only [occWalk_length, hik, ↓reduceIte]
      rw [show k + 1 - k = 1 by omega]
      exact congrArg p.val.1 (by push_cast; ring)

/-- A segment is a walk through the occurrences of the parametrized walk, in order. -/
theorem occSegment_getVert {p : ParametrizedWalk} {a b : ℤ} {w : AnyWalk} (h : occSegment p a b =
some w) :
    a ≤ b ∧ ∀ i : ℕ, i ≤ w.length → w.2.2.getVert i = p.val.1 (a + i) := by
  have hab : a ≤ b := by
    by_contra hlt
    rw [not_le] at hlt
    rw [occSegment_eq_none_of_lt p hlt] at h
    exact absurd h (by simp)
  refine ⟨hab, fun i hi => ?_⟩
  unfold occSegment at h
  simp only [hab, ↓reduceDIte] at h
  cases h
  simp only [SimpleGraph.Walk.getVert_copy]
  refine occWalk_getVert p a _ i ?_
  simpa [AnyWalk.length, occWalk_length] using hi

end AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkGeometryAux
