/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network

/-!
# Geometry of the strips of parallel grid roads (helpers for `cutTail`)

The physical strips of two parallel grid roads at labels `(b, i)` and `(b, i')` with `|i - i'| ≥ 4`
are disjoint once
`n ≥ 3 K_lat` (Part V, Section 7 and (7.5): "their physical strips are disjoint").  The proof reads
the transverse
coordinate of `(A,B)`-coordinates: the strip of a road on `ξ_k = i` lies in `|ξ_k - i| ≤ 4/3 (s/1000
+ 3 K_lat/n)`.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.CutTailAux

variable {μ : PlaneNorm} {f : FlatFace μ}

theorem s_pos' (g : RoadGeometry f) : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos

theorem s_lt' (g : RoadGeometry f) : (g.s : ℝ) < 1 / 4 := by
  have h := (Rat.cast_lt (K := ℝ)).2 g.s_lt
  push_cast at h
  exact h

theorem abCoord_zero (g : RoadGeometry f) (x : Plane) :
    abCoord g x 0 = (g.frame x 0 - (g.s : ℝ) * g.frame x 1) / (1 - (g.s : ℝ) ^ 2) := rfl

theorem abCoord_one (g : RoadGeometry f) (x : Plane) :
    abCoord g x 1 = (g.frame x 1 - (g.s : ℝ) * g.frame x 0) / (1 - (g.s : ℝ) ^ 2) := rfl

theorem abCoord_sub' (g : RoadGeometry f) (x y : Plane) (k : Fin 2) :
    abCoord g (x - y) k = abCoord g x k - abCoord g y k := by
  fin_cases k
  · simp only [Fin.zero_eta, abCoord_zero, map_sub, Pi.sub_apply]
    ring
  · simp only [Fin.mk_one, abCoord_one, map_sub, Pi.sub_apply]
    ring

theorem abCoord_add' (g : RoadGeometry f) (x y : Plane) (k : Fin 2) :
    abCoord g (x + y) k = abCoord g x k + abCoord g y k := by
  fin_cases k
  · simp only [Fin.zero_eta, abCoord_zero, map_add, Pi.add_apply]
    ring
  · simp only [Fin.mk_one, abCoord_one, map_add, Pi.add_apply]
    ring

theorem abCoord_smul' (g : RoadGeometry f) (a : ℝ) (x : Plane) (k : Fin 2) :
    abCoord g (a • x) k = a * abCoord g x k := by
  fin_cases k
  · simp only [Fin.zero_eta, abCoord_zero, map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [Fin.mk_one, abCoord_one, map_smul, Pi.smul_apply, smul_eq_mul]
    ring

theorem frame_directionA (g : RoadGeometry f) :
    g.frame (directionA g) 0 = 1 ∧ g.frame (directionA g) 1 = g.s := by
  unfold directionA frameV frameW
  simp [map_add, map_smul]

theorem frame_directionB (g : RoadGeometry f) :
    g.frame (directionB g) 0 = g.s ∧ g.frame (directionB g) 1 = 1 := by
  unfold directionB frameV frameW
  simp [map_add, map_smul]

theorem one_sub_sq_pos (g : RoadGeometry f) : 0 < 1 - (g.s : ℝ) ^ 2 := by
  have := s_pos' g
  have := s_lt' g
  nlinarith

theorem abCoord_directionA (g : RoadGeometry f) : abCoord g (directionA g) 0 = 1 ∧
    abCoord g (directionA g) 1 = 0 := by
  obtain ⟨h0, h1⟩ := frame_directionA g
  have hne := (one_sub_sq_pos g).ne'
  rw [abCoord_zero, abCoord_one, h0, h1]
  constructor
  · field_simp
  · ring

theorem abCoord_directionB (g : RoadGeometry f) : abCoord g (directionB g) 0 = 0 ∧
    abCoord g (directionB g) 1 = 1 := by
  obtain ⟨h0, h1⟩ := frame_directionB g
  have hne := (one_sub_sq_pos g).ne'
  rw [abCoord_zero, abCoord_one, h0, h1]
  constructor
  · ring
  · field_simp

/-- A transverse coordinate is controlled by the oblique norm: `|ξ_k(x)| ≤ ‖x‖_* / (1 - s)`. -/
theorem abs_abCoord_le (g : RoadGeometry f) (x : Plane) (k : Fin 2) :
    |abCoord g x k| ≤ ‖g.frame x‖ / (1 - (g.s : ℝ)) := by
  have hs0 := s_pos' g
  have hs1 := s_lt' g
  have hden := one_sub_sq_pos g
  have hden' : 0 < 1 - (g.s : ℝ) := by linarith
  have h0 : |g.frame x 0| ≤ ‖g.frame x‖ := by simpa using norm_le_pi_norm (g.frame x) 0
  have h1 : |g.frame x 1| ≤ ‖g.frame x‖ := by simpa using norm_le_pi_norm (g.frame x) 1
  have key : ∀ a b : ℝ, |a| ≤ ‖g.frame x‖ → |b| ≤ ‖g.frame x‖ →
      |(a - g.s * b) / (1 - (g.s : ℝ) ^ 2)| ≤ ‖g.frame x‖ / (1 - g.s) := by
    intro a b ha hb
    rw [abs_div, abs_of_pos hden, div_le_div_iff₀ hden hden']
    have h2 : |a - g.s * b| ≤ (1 + g.s) * ‖g.frame x‖ := by
      calc |a - g.s * b| ≤ |a| + |(g.s : ℝ) * b| := abs_sub _ _
        _ = |a| + g.s * |b| := by rw [abs_mul, abs_of_pos hs0]
        _ ≤ ‖g.frame x‖ + g.s * ‖g.frame x‖ := add_le_add ha (by gcongr)
        _ = (1 + g.s) * ‖g.frame x‖ := by ring
    calc |a - g.s * b| * (1 - g.s) ≤ (1 + g.s) * ‖g.frame x‖ * (1 - g.s) := by gcongr
      _ = ‖g.frame x‖ * (1 - (g.s : ℝ) ^ 2) := by ring
  fin_cases k
  · simp only [Fin.zero_eta, abCoord_zero]
    exact key _ _ h0 h1
  · simp only [Fin.mk_one, abCoord_one]
    exact key _ _ h1 h0

/-- Rounding an origin to the lattice moves it by at most `2 K_lat` in the oblique norm. -/
theorem norm_frame_latticeFloor_sub (g : RoadGeometry f) (y : Plane) :
    ‖g.frame (toPlane (latticeFloor y) - y)‖ ≤ 2 * latticeConstant g := by
  have hvec : toPlane (latticeFloor y) - y =
      -((y 0 - ⌊y 0⌋) • toPlane (1, 0)) - (y 1 - ⌊y 1⌋) • toPlane (0, 1) := by
    ext i
    fin_cases i
    · simp only [toPlane, latticeFloor, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul]
      simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, Int.self_sub_floor,
        Int.cast_one, Int.cast_zero, mul_one, mul_zero, sub_zero]
      rw [← Int.self_sub_floor]
      ring
    · simp only [toPlane, latticeFloor, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul]
      simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Int.self_sub_floor, Int.cast_one, Int.cast_zero, mul_zero, neg_zero, mul_one, zero_sub]
      rw [← Int.self_sub_floor]
      ring
  have h0 : ‖g.frame (toPlane (1, 0))‖ ≤ latticeConstant g := le_max_left _ _
  have h1 : ‖g.frame (toPlane (0, 1))‖ ≤ latticeConstant g := le_max_right _ _
  have hf0 : 0 ≤ y 0 - ⌊y 0⌋ := sub_nonneg.2 (Int.floor_le _)
  have hf1 : 0 ≤ y 1 - ⌊y 1⌋ := sub_nonneg.2 (Int.floor_le _)
  have hf0' : y 0 - ⌊y 0⌋ ≤ 1 := by linarith [Int.lt_floor_add_one (y 0)]
  have hf1' : y 1 - ⌊y 1⌋ ≤ 1 := by linarith [Int.lt_floor_add_one (y 1)]
  rw [hvec, map_sub, map_neg, map_smul, map_smul]
  calc ‖-((y 0 - ⌊y 0⌋) • g.frame (toPlane (1, 0))) - (y 1 - ⌊y 1⌋) • g.frame (toPlane (0, 1))‖
      ≤ ‖-((y 0 - ⌊y 0⌋) • g.frame (toPlane (1, 0)))‖ +
        ‖(y 1 - ⌊y 1⌋) • g.frame (toPlane (0, 1))‖ := norm_sub_le _ _
    _ = (y 0 - ⌊y 0⌋) * ‖g.frame (toPlane (1, 0))‖ + (y 1 - ⌊y 1⌋) * ‖g.frame (toPlane (0, 1))‖ :=
      by
        rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hf0, Real.norm_of_nonneg hf1]
    _ ≤ 1 * latticeConstant g + 1 * latticeConstant g := by
        gcongr
    _ = 2 * latticeConstant g := by ring

/-- An edge of the strip of the road with origin `⌊y⌋` and direction `d` has transverse coordinate
within
`(s/1000 + 3 K_lat / n)/(1 - s)` of `j`, when `ξ_k(d) = 0` and `ξ_k(y) = n j`. -/
theorem abs_abCoord_strip_le (g : RoadGeometry f) (n : ℕ+) (k : Fin 2) (d y : Plane) (j : ℝ)
    (hd : abCoord g d k = 0) (hy : abCoord g y k = n * j) {e : Edge}
    (he : e ∈ stripEdges g n d (latticeFloor y)) :
    |abCoord g ((1 / (n : ℝ)) • edgeMidpoint e) k - j| ≤
      ((g.s : ℝ) / 1000 + 3 * latticeConstant g / n) / (1 - (g.s : ℝ)) := by
  obtain ⟨t, ht⟩ := he
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hs0 := s_pos' g
  have hs1 := s_lt' g
  have hden' : 0 < 1 - (g.s : ℝ) := by linarith
  set D : Plane := (1 / (n : ℝ)) • edgeMidpoint e - ((1 / (n : ℝ)) • toPlane (latticeFloor y) + t •
  d)
    with hD
  have h1 : |abCoord g D k| ≤ ((g.s : ℝ) / 1000 + latticeConstant g / n) / (1 - (g.s : ℝ)) :=
    (abs_abCoord_le g D k).trans (by gcongr)
  have h2 : |abCoord g (toPlane (latticeFloor y) - y) k| ≤ 2 * latticeConstant g / (1 - (g.s : ℝ))
  :=
    (abs_abCoord_le g _ k).trans (by gcongr; exact norm_frame_latticeFloor_sub g y)
  have hrw : abCoord g ((1 / (n : ℝ)) • edgeMidpoint e) k - j =
      abCoord g D k + (1 / (n : ℝ)) * abCoord g (toPlane (latticeFloor y) - y) k := by
    have hM : (1 / (n : ℝ)) • edgeMidpoint e =
        D + ((1 / (n : ℝ)) • toPlane (latticeFloor y) + t • d) := by rw [hD]; abel
    have habz : abCoord g (toPlane (latticeFloor y)) k =
        abCoord g y k + abCoord g (toPlane (latticeFloor y) - y) k := by
      rw [abCoord_sub']; ring
    rw [hM, abCoord_add', abCoord_add', abCoord_smul', abCoord_smul', hd, habz, hy]
    field_simp
    ring
  rw [hrw]
  calc |abCoord g D k + (1 / (n : ℝ)) * abCoord g (toPlane (latticeFloor y) - y) k|
      ≤ |abCoord g D k| + |(1 / (n : ℝ)) * abCoord g (toPlane (latticeFloor y) - y) k| := abs_add_le
        _ _
    _ ≤ ((g.s : ℝ) / 1000 + latticeConstant g / n) / (1 - (g.s : ℝ)) +
        (1 / (n : ℝ)) * (2 * latticeConstant g / (1 - (g.s : ℝ))) := by
        refine add_le_add h1 ?_
        rw [abs_mul, abs_of_pos (by positivity)]
        gcongr
    _ = ((g.s : ℝ) / 1000 + 3 * latticeConstant g / n) / (1 - (g.s : ℝ)) := by
        field_simp
        ring

/-- The transverse coordinate index of a grid road label: `ξ₁` for a `B`-road, `ξ₂` for an `A`-road.
-/
def transverse (ℓ : Bool × ℤ) : Fin 2 := cond ℓ.1 0 1

theorem abs_abCoord_gridRoad_strip_le (g : RoadGeometry f) (n : ℕ+) (ℓ : Bool × ℤ) {e : Edge}
    (he : e ∈ stripEdges g n (copyDirection g (gridRoad g n 0 ℓ)) (gridRoad g n 0 ℓ).shift) :
    |abCoord g ((1 / (n : ℝ)) • edgeMidpoint e) (transverse ℓ) - ℓ.2| ≤
      ((g.s : ℝ) / 1000 + 3 * latticeConstant g / n) / (1 - (g.s : ℝ)) := by
  obtain ⟨b, i⟩ := ℓ
  cases b
  · simp only [gridRoad, copyDirection, transverse] at he ⊢
    refine abs_abCoord_strip_le g n 1 _ ((n : ℝ) • ((i : ℝ) • directionB g)) i
      (abCoord_directionA g).2 ?_ he
    rw [abCoord_smul', abCoord_smul', (abCoord_directionB g).2]
    ring
  · simp only [gridRoad, copyDirection, transverse] at he ⊢
    refine abs_abCoord_strip_le g n 0 _ ((n : ℝ) • ((i : ℝ) • directionA g + (0 : ℝ) • directionB
    g)) i
      (abCoord_directionB g).1 ?_ he
    rw [abCoord_smul', abCoord_add', abCoord_smul', abCoord_smul', (abCoord_directionA g).1]
    ring

/-- The strips of two parallel grid roads at distance at least `4` are disjoint for `n ≥ 3 K_lat`.
-/
theorem strip_disjoint (g : RoadGeometry f) (n : ℕ+) (hn : 3 * latticeConstant g ≤ (n : ℝ))
    {ℓ ℓ' : Bool × ℤ} (hb : ℓ.1 = ℓ'.1) (hd : (4 : ℝ) ≤ |(ℓ.2 : ℝ) - ℓ'.2|) :
    Disjoint (stripEdges g n (copyDirection g (gridRoad g n 0 ℓ)) (gridRoad g n 0 ℓ).shift)
      (stripEdges g n (copyDirection g (gridRoad g n 0 ℓ')) (gridRoad g n 0 ℓ').shift) := by
  rw [Set.disjoint_left]
  intro e he he'
  have h1 := abs_abCoord_gridRoad_strip_le g n ℓ he
  have h2 := abs_abCoord_gridRoad_strip_le g n ℓ' he'
  have htr : transverse ℓ = transverse ℓ' := by simp [transverse, hb]
  rw [← htr] at h2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hs0 := s_pos' g
  have hs1 := s_lt' g
  have hden' : 0 < 1 - (g.s : ℝ) := by linarith
  have hK : 3 * latticeConstant g / n ≤ 1 := by
    rw [div_le_one hnpos]; exact hn
  have hB : ((g.s : ℝ) / 1000 + 3 * latticeConstant g / n) / (1 - (g.s : ℝ)) < 2 := by
    rw [div_lt_iff₀ hden']
    linarith
  have : |(ℓ.2 : ℝ) - ℓ'.2| < 4 := by
    calc |(ℓ.2 : ℝ) - ℓ'.2| = |(abCoord g ((1 / (n : ℝ)) • edgeMidpoint e) (transverse ℓ) - ℓ'.2) -
          (abCoord g ((1 / (n : ℝ)) • edgeMidpoint e) (transverse ℓ) - ℓ.2)| := by ring_nf
      _ ≤ |abCoord g ((1 / (n : ℝ)) • edgeMidpoint e) (transverse ℓ) - ℓ'.2| +
          |abCoord g ((1 / (n : ℝ)) • edgeMidpoint e) (transverse ℓ) - ℓ.2| := abs_sub _ _
      _ < 4 := by linarith
  linarith

end AhlbergHoffman.Strict.Improvement.CutTailAux
