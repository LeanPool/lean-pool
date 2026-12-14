/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CommonPointExistsAuxBasic

/-!
# The locality region of `gaugeTail`

Geometry of the scaled `(A,B)` coordinates: the ball `{‖abCoord g ((1/n) y - o)‖ ≤ R}` of radius
`R = |ρ| + |L| + 41` about `o` contains the radius-`11` oblique tube of the nominal segment over
`[lo - 1, hi + 2]` and the
gauge windows of the marked cuts `⌊lo⌋ ≤ i ≤ ⌊hi⌋ + 1`, for a copy whose nominal points over `[lo,
hi]` (length at most `L`)
lie within `ρ` of `o`. All constants are uniform in the road geometry (only `0 < s < 1/4` is used).
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement.GaugeTailAux

variable {μ : PlaneNorm} {f : FlatFace μ}

theorem abCoord_sub (g : RoadGeometry f) (x y : Plane) :
    abCoord g (x - y) = abCoord g x - abCoord g y := by
  ext i
  fin_cases i <;> simp [abCoord] <;> ring

theorem abCoord_add (g : RoadGeometry f) (x y : Plane) :
    abCoord g (x + y) = abCoord g x + abCoord g y := by
  ext i
  fin_cases i <;> simp [abCoord] <;> ring

theorem abCoord_smul (g : RoadGeometry f) (r : ℝ) (x : Plane) :
    abCoord g (r • x) = r • abCoord g x := by
  ext i
  fin_cases i <;> simp [abCoord] <;> ring

/-- The `(A, B)` coordinates are at most twice the oblique norm. -/
theorem norm_abCoord_le (g : RoadGeometry f) (w : Plane) : ‖abCoord g w‖ ≤ 2 * ‖g.frame w‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  have := CommonPointExistsAux.abCoord_le g w i
  have h0 := norm_nonneg (g.frame w)
  linarith

/-- The `(A, B)` coordinates of the direction `A`. -/
theorem abCoord_directionA (g : RoadGeometry f) : abCoord g (directionA g) = ![1, 0] := by
  have hd := (CommonPointExistsAux.one_sub_sq_pos g).ne'
  ext i
  fin_cases i
  · simp [abCoord, CommonPointExistsAux.frame_directionA]
    field_simp
  · simp [abCoord, CommonPointExistsAux.frame_directionA]

/-- The `(A, B)` coordinates of the direction `B`. -/
theorem abCoord_directionB (g : RoadGeometry f) : abCoord g (directionB g) = ![0, 1] := by
  have hd := (CommonPointExistsAux.one_sub_sq_pos g).ne'
  ext i
  fin_cases i
  · simp [abCoord, CommonPointExistsAux.frame_directionB]
  · simp [abCoord, CommonPointExistsAux.frame_directionB]
    field_simp

theorem norm_unit_le (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : ‖(![a, b] : Fin 2 → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [Real.norm_eq_abs]
  fin_cases i <;> simpa

/-- The `(A, B)` coordinates of a multiple of the direction of a copy have norm at most the
multiple.
-/
theorem norm_abCoord_smul_direction_le (g : RoadGeometry f) {Λ : Type} (c : RoadCopy Λ) (r : ℝ) :
    ‖abCoord g (r • copyDirection g c)‖ ≤ |r| := by
  have hu : ‖abCoord g (copyDirection g c)‖ ≤ 1 := by
    unfold copyDirection
    cases c.isB
    · simp only [Bool.cond_false, abCoord_directionA]
      exact norm_unit_le _ _ (by simp) (by simp)
    · simp only [Bool.cond_true, abCoord_directionB]
      exact norm_unit_le _ _ (by simp) (by simp)
  rw [abCoord_smul, norm_smul, Real.norm_eq_abs]
  calc |r| * ‖abCoord g (copyDirection g c)‖ ≤ |r| * 1 := by gcongr
    _ = |r| := mul_one _

/-- The `(A, B)` coordinates of the difference of two nominal points of a copy. -/
theorem norm_abCoord_nominal_sub_le (g : RoadGeometry f) (n : ℕ+) {Λ : Type} (c : RoadCopy Λ) (t t₀
  : ℝ) :
    ‖abCoord g (copyNominal g n c t - copyNominal g n c t₀)‖ ≤ |t - t₀| := by
  have h : copyNominal g n c t - copyNominal g n c t₀ = (t - t₀) • copyDirection g c := by
    unfold copyNominal
    rw [sub_smul]
    abel
  rw [h]
  exact norm_abCoord_smul_direction_le g c _

/-- A point within oblique distance `11` of a nominal point of the window is within `|ρ| + |L| + 41`
of `o`.
-/
theorem tube_subset (g : RoadGeometry f) (n : ℕ+) {Λ : Type} (c : RoadCopy Λ) (o : Plane)
    (lo hi L ρ R : ℝ) (hL : hi - lo ≤ L) (ho : ‖abCoord g (copyNominal g n c lo - o)‖ ≤ ρ)
    (hR : |ρ| + |L| + 41 ≤ R) :
    {y : Plane | ∃ t ∈ Icc (lo - 1) (hi + 2),
        ‖g.frame ((1 / (n : ℝ)) • y - copyNominal g n c t)‖ ≤ 11} ⊆
      {y : Plane | ‖abCoord g ((1 / (n : ℝ)) • y - o)‖ ≤ R} := by
  rintro y ⟨t, ht, hy⟩
  have h1 : ‖abCoord g ((1 / (n : ℝ)) • y - copyNominal g n c t)‖ ≤ 22 := by
    have := norm_abCoord_le g ((1 / (n : ℝ)) • y - copyNominal g n c t)
    linarith
  have h2 := norm_abCoord_nominal_sub_le g n c t lo
  have h3 : |t - lo| ≤ |L| + 2 :=
    abs_le.2 ⟨by linarith [neg_abs_le L, abs_nonneg L, ht.1], by linarith [le_abs_self L, ht.2]⟩
  have h4 : (1 / (n : ℝ)) • y - o =
      ((1 / (n : ℝ)) • y - copyNominal g n c t) + (copyNominal g n c t - copyNominal g n c lo) +
        (copyNominal g n c lo - o) := by abel
  change ‖abCoord g ((1 / (n : ℝ)) • y - o)‖ ≤ R
  rw [h4, abCoord_add, abCoord_add]
  calc ‖abCoord g ((1 / (n : ℝ)) • y - copyNominal g n c t) +
          abCoord g (copyNominal g n c t - copyNominal g n c lo) +
          abCoord g (copyNominal g n c lo - o)‖
      ≤ ‖abCoord g ((1 / (n : ℝ)) • y - copyNominal g n c t) +
          abCoord g (copyNominal g n c t - copyNominal g n c lo)‖ +
          ‖abCoord g (copyNominal g n c lo - o)‖ := norm_add_le _ _
    _ ≤ ‖abCoord g ((1 / (n : ℝ)) • y - copyNominal g n c t)‖ +
          ‖abCoord g (copyNominal g n c t - copyNominal g n c lo)‖ +
          ‖abCoord g (copyNominal g n c lo - o)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ R := by linarith [le_abs_self ρ]

/-- The gauge windows of the marked cuts `⌊lo⌋ ≤ i ≤ ⌊hi⌋ + 1` lie in the ball of radius `|ρ| + |L|
+ 41`.
-/
theorem gaugeWindow_subset (g : RoadGeometry f) (n : ℕ+) {Λ : Type} (c : RoadCopy Λ) (o : Plane)
    (lo hi L ρ R : ℝ) (hL : hi - lo ≤ L) (ho : ‖abCoord g (copyNominal g n c lo - o)‖ ≤ ρ)
    (hR : |ρ| + |L| + 41 ≤ R) (i : ℤ) (hi1 : ⌊lo⌋ ≤ i) (hi2 : i ≤ ⌊hi⌋ + 1) :
    gaugeWindow g n c i ⊆ {y : Plane | ‖abCoord g ((1 / (n : ℝ)) • y - o)‖ ≤ R} := by
  intro y hy
  have hy : ‖abCoord g ((1 / (n : ℝ)) • y - copyNominal g n c i)‖ ≤ 40 := hy
  have h2 := norm_abCoord_nominal_sub_le g n c (i : ℝ) lo
  have hfl1 := Int.sub_one_lt_floor lo
  have hfl2 := Int.floor_le hi
  have hi1' : ((⌊lo⌋ : ℤ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have hi2' : (i : ℝ) ≤ ((⌊hi⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast hi2
  have h3 : |(i : ℝ) - lo| ≤ |L| + 1 :=
    abs_le.2 ⟨by linarith [neg_abs_le L, abs_nonneg L], by linarith [le_abs_self L]⟩
  have h4 : (1 / (n : ℝ)) • y - o =
      ((1 / (n : ℝ)) • y - copyNominal g n c i) + (copyNominal g n c i - copyNominal g n c lo) +
        (copyNominal g n c lo - o) := by abel
  change ‖abCoord g ((1 / (n : ℝ)) • y - o)‖ ≤ R
  rw [h4, abCoord_add, abCoord_add]
  calc ‖abCoord g ((1 / (n : ℝ)) • y - copyNominal g n c i) +
          abCoord g (copyNominal g n c i - copyNominal g n c lo) +
          abCoord g (copyNominal g n c lo - o)‖
      ≤ ‖abCoord g ((1 / (n : ℝ)) • y - copyNominal g n c i) +
          abCoord g (copyNominal g n c i - copyNominal g n c lo)‖ +
          ‖abCoord g (copyNominal g n c lo - o)‖ := norm_add_le _ _
    _ ≤ ‖abCoord g ((1 / (n : ℝ)) • y - copyNominal g n c i)‖ +
          ‖abCoord g (copyNominal g n c i - copyNominal g n c lo)‖ +
          ‖abCoord g (copyNominal g n c lo - o)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ R := by linarith [le_abs_self ρ]

/-- The nominal points over `[lo - 1, hi + 1]` are within `|ρ| + |L| + 1` of `o`. -/
theorem nominal_near (g : RoadGeometry f) (n : ℕ+) {Λ : Type} (c : RoadCopy Λ) (o : Plane)
    (lo hi L ρ : ℝ) (hL : hi - lo ≤ L) (ho : ‖abCoord g (copyNominal g n c lo - o)‖ ≤ ρ)
    (t : ℝ) (ht : t ∈ Icc (lo - 1) (hi + 1)) :
    ‖abCoord g (copyNominal g n c t - o)‖ ≤ |ρ| + |L| + 1 := by
  have h2 := norm_abCoord_nominal_sub_le g n c t lo
  have h3 : |t - lo| ≤ |L| + 1 :=
    abs_le.2 ⟨by linarith [neg_abs_le L, abs_nonneg L, ht.1], by linarith [le_abs_self L, ht.2]⟩
  have h4 : copyNominal g n c t - o =
      (copyNominal g n c t - copyNominal g n c lo) + (copyNominal g n c lo - o) := by abel
  rw [h4, abCoord_add]
  calc ‖abCoord g (copyNominal g n c t - copyNominal g n c lo) + abCoord g (copyNominal g n c lo -
    o)‖
      ≤ ‖abCoord g (copyNominal g n c t - copyNominal g n c lo)‖ +
          ‖abCoord g (copyNominal g n c lo - o)‖ := norm_add_le _ _
    _ ≤ |ρ| + |L| + 1 := by linarith [le_abs_self ρ]

end AhlbergHoffman.Strict.Improvement.GaugeTailAux
