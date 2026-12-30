/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrepareLaw
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrepareTrackingAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTrackingAux

/-!
# Helpers for `wallStrip`

* `copy_tracking`: the walk of a prepared road copy tracks its nominal line in the oblique norm,
almost surely
  (the input of the copy has the law of an unprepared input by `prepare_law`, and this law is
  invariant under lattice
  translation).
* `abCoord_*`: the `(A,B)` coordinates are linear, send `A` to `(1,0)` and `B` to `(0,1)`, and are
bounded by twice
  the oblique norm when `s < 1/4`.
* `strip_of_tracking`: the deterministic core, a point of the plane within `r` of the nominal line
of the grid
  `B`-road `j` (in the oblique norm) lies within `2r + ε` of its nominal point in `(A,B)`
  coordinates, for `n` large.
* `ae_strip`: the almost sure statement for one grid `B`-road.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.WallStripAux

/-! ### The prepared copy tracks its nominal line -/

/-- The walk of a prepared copy tracks its nominal line almost surely in the oblique norm. -/
theorem copy_tracking
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n) {Λ : Type}
    (c : RoadCopy Λ) :
    letI := worldMeasurableSpace π.U Λ
    ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ u : ℝ,
      ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π c x) u - (1 / (n : ℝ)) • toPlane c.shift -
        (copyWalk π c x).val.2 u • copyDirection g c)‖ ≤ (g.s : ℝ) / 1000 := by
  let := worldMeasurableSpace π.U Λ
  let := π.U.sampleMeasurable
  have hlaw := prepare_law P F hPF p hp hMoment hAtom μ hμ f g n π c
  have hshift := measurePreserving_shiftInput hPF π.U c.shift
  have hcomp := hshift.comp hlaw
  have htrack : ∀ᵐ q ∂(P.prod (Measure.infinitePi π.U.law)), ∀ u : ℝ,
      ‖g.frame ((1 / (n : ℝ)) • walkPoint ((cond c.isB π.roadB.rule π.roadA.rule) q) u -
        ((cond c.isB π.roadB.rule π.roadA.rule) q).val.2 u • copyDirection g c)‖ ≤ (g.s : ℝ) / 1000
          := by
    cases hb : c.isB
    · simpa [copyDirection, hb] using π.roadA.tracking
    · simpa [copyDirection, hb] using π.roadB.tracking
  filter_upwards [hcomp.quasiMeasurePreserving.ae htrack] with x hx u
  have hu := hx u
  rw [← tracking_translateWalk n (copyDirection g c) _ c.shift u] at hu
  exact hu

section

variable {μ : PlaneNorm} {f : FlatFace μ}

/-! ### `(A,B)` coordinates -/

theorem abCoord_add (g : RoadGeometry f) (x y : Plane) :
    abCoord g (x + y) = abCoord g x + abCoord g y := by
  ext i
  fin_cases i <;> simp [abCoord] <;> ring

theorem abCoord_sub (g : RoadGeometry f) (x y : Plane) :
    abCoord g (x - y) = abCoord g x - abCoord g y := by
  ext i
  fin_cases i <;> simp [abCoord] <;> ring

theorem abCoord_smul (g : RoadGeometry f) (c : ℝ) (x : Plane) :
    abCoord g (c • x) = c • abCoord g x := by
  ext i
  fin_cases i <;> simp [abCoord] <;> ring

theorem s_pos_real (g : RoadGeometry f) : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos

theorem s_lt_real (g : RoadGeometry f) : (g.s : ℝ) < 1 / 4 := by
  have h := (Rat.cast_lt (K := ℝ)).2 g.s_lt
  simpa using h

theorem one_sub_sq_ne_zero (g : RoadGeometry f) : 1 - (g.s : ℝ) ^ 2 ≠ 0 := by
  have h0 := s_pos_real g
  have h1 := s_lt_real g
  nlinarith

theorem frame_directionA (g : RoadGeometry f) :
    g.frame (directionA g) = ![1, (g.s : ℝ)] := by
  ext i
  fin_cases i <;> simp [directionA, frameV, frameW]

theorem frame_directionB (g : RoadGeometry f) :
    g.frame (directionB g) = ![(g.s : ℝ), 1] := by
  ext i
  fin_cases i <;> simp [directionB, frameV, frameW]

theorem abCoord_directionA (g : RoadGeometry f) : abCoord g (directionA g) = ![1, 0] := by
  have h := one_sub_sq_ne_zero g
  ext i
  fin_cases i
  · simp [abCoord, frame_directionA]
    field_simp
  · simp [abCoord, frame_directionA]

theorem abCoord_directionB (g : RoadGeometry f) : abCoord g (directionB g) = ![0, 1] := by
  have h := one_sub_sq_ne_zero g
  ext i
  fin_cases i
  · simp [abCoord, frame_directionB]
  · simp [abCoord, frame_directionB]
    field_simp

/-- The `(A,B)` coordinates are bounded by twice the oblique norm (Part V, (3.4), `s < 1/4`). -/
theorem abCoord_apply_abs_le (g : RoadGeometry f) (x : Plane) (i : Fin 2) :
    |abCoord g x i| ≤ 2 * ‖g.frame x‖ := by
  have h0 := s_pos_real g
  have h1 := s_lt_real g
  have ha : |g.frame x 0| ≤ ‖g.frame x‖ := by
    simpa using norm_le_pi_norm (g.frame x) 0
  have hb : |g.frame x 1| ≤ ‖g.frame x‖ := by
    simpa using norm_le_pi_norm (g.frame x) 1
  have hm : 0 ≤ ‖g.frame x‖ := norm_nonneg _
  have hd : 0 < 1 - (g.s : ℝ) ^ 2 := by nlinarith
  rw [abs_le] at ha hb
  have key : ∀ a b : ℝ, -‖g.frame x‖ ≤ a → a ≤ ‖g.frame x‖ → -‖g.frame x‖ ≤ b →
      b ≤ ‖g.frame x‖ → |(a - (g.s : ℝ) * b) / (1 - (g.s : ℝ) ^ 2)| ≤ 2 * ‖g.frame x‖ := by
    intro a b ha1 ha2 hb1 hb2
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
    constructor <;> nlinarith [mul_nonneg h0.le hm, mul_nonneg (sq_nonneg (g.s : ℝ)) hm]
  fin_cases i
  · exact key _ _ ha.1 ha.2 hb.1 hb.2
  · simpa [abCoord] using key _ _ hb.1 hb.2 ha.1 ha.2

/-! ### Lattice rounding -/

theorem toPlane_latticeFloor_sub_apply (x : Plane) (i : Fin 2) :
    -1 < (toPlane (latticeFloor x) - x) i ∧ (toPlane (latticeFloor x) - x) i ≤ 0 := by
  fin_cases i
  · have h := Int.lt_floor_add_one (x 0)
    have h' := Int.floor_le (x 0)
    simp only [toPlane, latticeFloor, PiLp.sub_apply]
    constructor <;> simp <;> linarith
  · have h := Int.lt_floor_add_one (x 1)
    have h' := Int.floor_le (x 1)
    simp only [toPlane, latticeFloor, PiLp.sub_apply]
    constructor <;> simp <;> linarith

theorem norm_toPlane_latticeFloor_sub_le (x : Plane) : ‖toPlane (latticeFloor x) - x‖ ≤ 2 := by
  have h0 := toPlane_latticeFloor_sub_apply x 0
  have h1 := toPlane_latticeFloor_sub_apply x 1
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [h0.1, h0.2, h1.1, h1.2]

/-- The walk point at an integer occurrence coordinate is the vertex. -/
theorem walkPoint_intCast (p : ParametrizedWalk) (u : ℤ) :
    walkPoint p (u : ℝ) = toPlane (p.val.1 u) := by
  simp [walkPoint]

theorem gridRoad_true (g : RoadGeometry f) (n : ℕ+) (j : ℤ) :
    gridRoad g n 0 (true, j) =
      ⟨true, latticeFloor ((n : ℝ) • ((j : ℝ) • directionA g + (0 : ℝ) • directionB g)), (true,
        j)⟩ := by
  simp [gridRoad]

/-! ### The deterministic core -/

/-- A point within `r` of the nominal line of the grid `B`-road `j`, in the oblique norm, lies
within `2r + ε`
of the nominal point in `(A,B)` coordinates, once `n` is large (Part V, Section 8). -/
theorem strip_of_tracking (g : RoadGeometry f) (n : ℕ+) (j : ℤ) (ε : ℝ) (hε : 0 < ε)
    (hn : 4 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1) / ε ≤ (n : ℝ)) (v : ℤ × ℤ) (t : ℝ)
    (ht : ‖g.frame ((1 / (n : ℝ)) • toPlane v -
      (1 / (n : ℝ)) • toPlane (gridRoad g n 0 (true, j)).shift - t • directionB g)‖ ≤ (g.s : ℝ) /
      1000) :
    |abPos g n v 0 - (j : ℝ)| ≤ 2 * ((g.s : ℝ) / 1000) + ε ∧
      |abPos g n v 1 - t| ≤ 2 * ((g.s : ℝ) / 1000) + ε := by
  set C : ℝ := ‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ with hC
  have hC0 : 0 ≤ C := norm_nonneg _
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  set X : Plane := (n : ℝ) • ((j : ℝ) • directionA g + (0 : ℝ) • directionB g) with hX
  set e : Plane := (1 / (n : ℝ)) • toPlane v - (1 / (n : ℝ)) • toPlane (gridRoad g n 0 (true,
  j)).shift -
    t • directionB g with he
  set w : Plane := (1 / (n : ℝ)) • toPlane (gridRoad g n 0 (true, j)).shift - (j : ℝ) • directionA g
    with hw
  have hshift : (gridRoad g n 0 (true, j)).shift = latticeFloor X := by
    rw [gridRoad_true]
  have hww : w = (1 / (n : ℝ)) • (toPlane (latticeFloor X) - X) := by
    rw [hw, hshift, hX, smul_sub, smul_smul, one_div, inv_mul_cancel₀ hnpos.ne']
    module
  have hwn : ‖g.frame w‖ ≤ ε / 2 := by
    have h1 : ‖g.frame w‖ ≤ (1 / (n : ℝ)) * (C * 2) := by
      rw [hww, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact ((g.frame : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_toPlane_latticeFloor_sub_le X) hC0)
    have h2 : (1 / (n : ℝ)) * (4 * (C + 1)) ≤ ε := by
      rw [div_le_iff₀ hε] at hn
      rw [one_div, inv_mul_le_iff₀ hnpos]
      linarith
    nlinarith [mul_nonneg hC0 (one_div_pos.2 hnpos).le]
  have hy : (1 / (n : ℝ)) • toPlane v = e + w + (j : ℝ) • directionA g + t • directionB g := by
    rw [he, hw]
    module
  have habPos : abPos g n v = abCoord g e + abCoord g w + (j : ℝ) • ![1, 0] + t • ![0, 1] := by
    unfold abPos
    rw [hy, abCoord_add, abCoord_add, abCoord_add, abCoord_smul, abCoord_smul, abCoord_directionA,
      abCoord_directionB]
  have hE : ∀ i, |abCoord g e i| ≤ 2 * ((g.s : ℝ) / 1000) := fun i =>
    (abCoord_apply_abs_le g e i).trans (by linarith)
  have hW : ∀ i, |abCoord g w i| ≤ ε := fun i =>
    (abCoord_apply_abs_le g w i).trans (by linarith)
  constructor
  · have : abPos g n v 0 - (j : ℝ) = abCoord g e 0 + abCoord g w 0 := by
      rw [habPos]; simp [Matrix.vecHead, Matrix.vecTail]
    rw [this]
    exact (abs_add_le _ _).trans (add_le_add (hE 0) (hW 0))
  · have : abPos g n v 1 - t = abCoord g e 1 + abCoord g w 1 := by
      rw [habPos]; simp [Matrix.vecHead, Matrix.vecTail]
    rw [this]
    exact (abs_add_le _ _).trans (add_le_add (hE 1) (hW 1))

end

/-! ### The almost sure statement for one grid `B`-road -/

/-- Almost surely in the world, every vertex occurrence of the grid `B`-road `j` lies in its
tracking strip.
-/
theorem ae_strip
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (ε : ℝ) (hε : 0 < ε) (n : ℕ+)
    (hn : 4 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1) / ε ≤ (n : ℝ)) (π : RoadPair P g n) (j :
    ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ (u : ℤ),
      |abPos g n ((copyWalk π (gridRoad g n 0 (true, j)) x).val.1 u) 0 - (j : ℝ)| ≤
          2 * ((g.s : ℝ) / 1000) + ε ∧
      |abPos g n ((copyWalk π (gridRoad g n 0 (true, j)) x).val.1 u) 1 -
          (copyWalk π (gridRoad g n 0 (true, j)) x).val.2 (u : ℝ)| ≤ 2 * ((g.s : ℝ) / 1000) + ε :=
              by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have htrack := copy_tracking P F hPF p hp hMoment hAtom μ hμ f g n π (gridRoad g n 0 (true, j))
  filter_upwards [htrack] with x hx u
  have hu := hx (u : ℝ)
  rw [walkPoint_intCast] at hu
  have hdir : copyDirection g (gridRoad g n 0 (true, j)) = directionB g := by
    rw [gridRoad_true]; rfl
  rw [hdir] at hu
  exact strip_of_tracking g n j ε hε hn _ _ hu

end AhlbergHoffman.Strict.Improvement.WallStripAux
