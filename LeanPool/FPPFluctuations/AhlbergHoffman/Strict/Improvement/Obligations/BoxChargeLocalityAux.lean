/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BoxChargeLocalityAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CommonPointExistsAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CommonPointExistsAux

/-!
# Helpers for `boxCharge_locality`: the box excess reads only the inputs of the box region

Source: Part V, Section 7.1. In scaled `(A, B)` coordinates, for `n ≥ 2 K_lat` the lattice rounding
of the origins of the
grid roads moves their nominal lines by at most `4/3`, the radius-eleven tube of a copy over its
window of crossing
levels (`crossingVertex` reads clocks within `6r < 1/2` of the crossing parameter, plus one unit of
padding) lies within
`20` of the nominal crossing (`tubes_sub_cornerBall`), and the bonds of the box have their midpoints
in the box
(`edgeMidpoint_mem_boxRegion`).

* `gridCrossingVertex_eq_of_agree`: the canonical corner vertex depends only on the inputs located
within `20` of
  the crossing.
* `boxExcess_eq_of_agree`: the box excess of the site `z` is the same in two worlds that agree at
every input located
  in `boxRegion g n S r₀ z`, the box `z + [-S/2-2-r₀, S/2+2+r₀]²` of `(A, B)` coordinates (`r₀ ≥
  18`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal
open AhlbergHoffman.Strict.Improvement.CommonPointExistsAux (coord_sub coord_smul coord_A coord_B
  abCoord_le s_lt'
  s_pos')

namespace AhlbergHoffman.Strict.Improvement.BoxChargeLocality

variable {μ : PlaneNorm} {f : FlatFace μ} {P : Measure Config} [IsProbabilityMeasure P]

/-! ### The crossing vertex depends only on the inputs near the crossing -/

theorem crossingVertex_vertex_local {g : RoadGeometry f} {n : ℕ+} (hn : latticeConstant g ≤ (n : ℝ))
    (π : RoadPair P g n) {Λ : Type} (cA cB : RoadCopy Λ) (o : Plane) {w w' : World π.U Λ}
    (h : AgreeIn
      (CopyWindowLocal.copyTube g n cA (copyParameterAt g n cA o - 6 * ((g.s : ℝ) / 1000) - 1)
          (copyParameterAt g n cA o + 6 * ((g.s : ℝ) / 1000) + 1) ∪
        CopyWindowLocal.copyTube g n cB (copyParameterAt g n cB o - 6 * ((g.s : ℝ) / 1000) - 1)
          (copyParameterAt g n cB o + 6 * ((g.s : ℝ) / 1000) + 1)) w w') :
    (crossingVertex π cA cB o w').map (fun k => (copyWalk π cA w').val.1 k.1) =
      (crossingVertex π cA cB o w).map (fun k => (copyWalk π cA w).val.1 k.1) := by
  have hR0 : 0 ≤ 6 * ((g.s : ℝ) / 1000) := by
    have := s_pos' g
    positivity
  have hA : copyParameterAt g n cA o - 6 * ((g.s : ℝ) / 1000) - 1 <
      copyParameterAt g n cA o + 6 * ((g.s : ℝ) / 1000) + 1 := by linarith
  have hB : copyParameterAt g n cB o - 6 * ((g.s : ℝ) / 1000) - 1 <
      copyParameterAt g n cB o + 6 * ((g.s : ℝ) / 1000) + 1 := by linarith
  have rA := copyWalk_record_eq_of_agree hn π cA hA.le (h.mono Set.subset_union_left)
  have rB := copyWalk_record_eq_of_agree hn π cB hB.le (h.mono Set.subset_union_right)
  obtain ⟨κ, κ', hκ, hp, hp'⟩ := window_reindex hA rA
  obtain ⟨ν, ν', -, hq, hq'⟩ := window_reindex hB rB
  rw [crossingVertex_eq_crossSearch, crossingVertex_eq_crossSearch]
  refine crossSearch_vertex_eq (κ := κ) (κ' := κ') (ν := ν) (ν' := ν') ?_ ?_ ?_ ?_ hκ
  · intro k hk
    rw [abs_le] at hk
    exact hp k (by linarith [hk.1]) (by linarith [hk.2])
  · intro k hk
    rw [abs_le] at hk
    exact hp' k (by linarith [hk.1]) (by linarith [hk.2])
  · intro k hk
    rw [abs_le] at hk
    exact hq k (by linarith [hk.1]) (by linarith [hk.2])
  · intro k hk
    rw [abs_le] at hk
    exact hq' k (by linarith [hk.1]) (by linarith [hk.2])

/-! ### Coordinates -/

theorem coord_add (g : RoadGeometry f) (x y : Plane) (i : Fin 2) :
    abCoord g (x + y) i = abCoord g x i + abCoord g y i := by
  fin_cases i <;> simp [abCoord] <;> ring

/-- The rounding error of a lattice floor is at most `2 K_lat` in the oblique norm. -/
theorem floor_err_norm (g : RoadGeometry f) (v : Plane) :
    ‖g.frame (toPlane (latticeFloor v) - v)‖ ≤ 2 * latticeConstant g := by
  have hdecomp : toPlane (latticeFloor v) - v =
      ((⌊v 0⌋ : ℝ) - v 0) • toPlane (1, 0) + ((⌊v 1⌋ : ℝ) - v 1) • toPlane (0, 1) := by
    ext i
    fin_cases i <;> simp [toPlane, latticeFloor]
  rw [hdecomp, map_add, map_smul, map_smul]
  have ha : |(⌊v 0⌋ : ℝ) - v 0| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (v 0), Int.lt_floor_add_one (v 0)]
  have hb : |(⌊v 1⌋ : ℝ) - v 1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (v 1), Int.lt_floor_add_one (v 1)]
  have h0 : ‖g.frame (toPlane (1, 0))‖ ≤ latticeConstant g := le_max_left _ _
  have h1 : ‖g.frame (toPlane (0, 1))‖ ≤ latticeConstant g := le_max_right _ _
  calc ‖((⌊v 0⌋ : ℝ) - v 0) • g.frame (toPlane (1, 0)) + ((⌊v 1⌋ : ℝ) - v 1) • g.frame (toPlane (0,
    1))‖
      ≤ ‖((⌊v 0⌋ : ℝ) - v 0) • g.frame (toPlane (1, 0))‖ +
          ‖((⌊v 1⌋ : ℝ) - v 1) • g.frame (toPlane (0, 1))‖ := norm_add_le _ _
    _ = |(⌊v 0⌋ : ℝ) - v 0| * ‖g.frame (toPlane (1, 0))‖ +
          |(⌊v 1⌋ : ℝ) - v 1| * ‖g.frame (toPlane (0, 1))‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * latticeConstant g + 1 * latticeConstant g := by gcongr
    _ = 2 * latticeConstant g := by ring

/-- At scale `n ≥ 2 K_lat` rounding an origin moves its `(A, B)` coordinates by at most `4/3`. -/
theorem floor_coord_le (g : RoadGeometry f) (n : ℕ+) (hn : 2 * latticeConstant g ≤ (n : ℝ)) (v :
  Plane)
    (k : Fin 2) :
    |abCoord g ((1 / (n : ℝ)) • toPlane (latticeFloor v)) k - abCoord g ((1 / (n : ℝ)) • v) k| ≤
      4 / 3 := by
  have e : abCoord g ((1 / (n : ℝ)) • toPlane (latticeFloor v)) k - abCoord g ((1 / (n : ℝ)) • v) k
    =
      abCoord g ((1 / (n : ℝ)) • (toPlane (latticeFloor v) - v)) k := by
    rw [smul_sub, coord_sub]
  rw [e]
  refine (abCoord_le g _ k).trans ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast n.pos
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have := floor_err_norm g v
  calc 4 / 3 * (1 / (n : ℝ) * ‖g.frame (toPlane (latticeFloor v) - v)‖)
      ≤ 4 / 3 * (1 / (n : ℝ) * (2 * latticeConstant g)) := by gcongr
    _ ≤ 4 / 3 * (1 / (n : ℝ) * n) := by gcongr
    _ = 4 / 3 := by field_simp

theorem shift_A (g : RoadGeometry f) (n : ℕ+) (j : ℤ) :
    (gridRoad g n 0 (false, j)).shift = latticeFloor ((n : ℝ) • ((j : ℝ) • directionB g)) := by
  simp [gridRoad]

theorem shift_B (g : RoadGeometry f) (n : ℕ+) (i : ℤ) :
    (gridRoad g n 0 (true, i)).shift = latticeFloor ((n : ℝ) • ((i : ℝ) • directionA g)) := by
  simp [gridRoad]

theorem coord_shift_A (g : RoadGeometry f) (n : ℕ+) (hn : 2 * latticeConstant g ≤ (n : ℝ)) (j : ℤ)
    (k : Fin 2) :
    |abCoord g ((1 / (n : ℝ)) • toPlane (gridRoad g n 0 (false, j)).shift) k - ![0, (j : ℝ)] k| ≤
      4 / 3 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  have h := floor_coord_le g n hn ((n : ℝ) • ((j : ℝ) • directionB g)) k
  rw [shift_A]
  have e : abCoord g ((1 / (n : ℝ)) • ((n : ℝ) • ((j : ℝ) • directionB g))) k = ![0, (j : ℝ)] k :=
    by
    rw [smul_smul, one_div, inv_mul_cancel₀ hn0, one_smul, coord_smul, coord_B]
    fin_cases k <;> simp
  rwa [e] at h

theorem coord_shift_B (g : RoadGeometry f) (n : ℕ+) (hn : 2 * latticeConstant g ≤ (n : ℝ)) (i : ℤ)
    (k : Fin 2) :
    |abCoord g ((1 / (n : ℝ)) • toPlane (gridRoad g n 0 (true, i)).shift) k - ![(i : ℝ), 0] k| ≤
      4 / 3 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  have h := floor_coord_le g n hn ((n : ℝ) • ((i : ℝ) • directionA g)) k
  rw [shift_B]
  have e : abCoord g ((1 / (n : ℝ)) • ((n : ℝ) • ((i : ℝ) • directionA g))) k = ![(i : ℝ), 0] k :=
    by
    rw [smul_smul, one_div, inv_mul_cancel₀ hn0, one_smul, coord_smul, coord_A]
    fin_cases k <;> simp
  rwa [e] at h

/-- The coordinates of a point of the tube of a copy over a window of levels. -/
theorem tube_coord (g : RoadGeometry f) (n : ℕ+) {Λ : Type} (c : RoadCopy Λ) {A B : ℝ} {y : Plane}
    (hy : y ∈ CopyWindowLocal.copyTube g n c A B) :
    ∃ t ∈ Icc A B, ∀ k : Fin 2,
      |abCoord g ((1 / (n : ℝ)) • y) k -
        (abCoord g ((1 / (n : ℝ)) • toPlane c.shift) k + t * abCoord g (copyDirection g c) k)| ≤
          44 / 3 := by
  obtain ⟨t, ht, hnorm⟩ := hy
  refine ⟨t, ht, fun k => ?_⟩
  have h2 : |abCoord g ((1 / (n : ℝ)) • y - copyNominal g n c t) k| ≤ 44 / 3 :=
    (abCoord_le g _ k).trans (by linarith)
  rw [coord_sub, copyNominal, coord_add, coord_smul g t] at h2
  exact h2

/-- The nominal parameter of the `A`-road at the crossing `(i, j)`. -/
theorem copyParameterAt_A (g : RoadGeometry f) (n : ℕ+) (i j : ℤ) :
    copyParameterAt g n (gridRoad g n 0 (false, j)) ((i : ℝ) • directionA g + (j : ℝ) • directionB
      g) =
      (i : ℝ) - abCoord g ((1 / (n : ℝ)) • toPlane (gridRoad g n 0 (false, j)).shift) 0 := by
  have hb : (gridRoad g n 0 (false, j)).isB = false := by simp [gridRoad]
  unfold copyParameterAt
  rw [hb, coord_sub, coord_add, coord_smul, coord_smul, coord_A, coord_B]
  simp

/-- The nominal parameter of the `B`-road at the crossing `(i, j)`. -/
theorem copyParameterAt_B (g : RoadGeometry f) (n : ℕ+) (i j : ℤ) :
    copyParameterAt g n (gridRoad g n 0 (true, i)) ((i : ℝ) • directionA g + (j : ℝ) • directionB
      g) =
      (j : ℝ) - abCoord g ((1 / (n : ℝ)) • toPlane (gridRoad g n 0 (true, i)).shift) 1 := by
  have hb : (gridRoad g n 0 (true, i)).isB = true := by simp [gridRoad]
  unfold copyParameterAt
  rw [hb, coord_sub, coord_add, coord_smul, coord_smul, coord_A, coord_B]
  simp

/-- The points of `(A, B)` coordinates within `ρ` of the lattice point `(i, j)` (scaled space). -/
def cornerBall (g : RoadGeometry f) (n : ℕ+) (i j : ℤ) (ρ : ℝ) : Set Plane :=
  {y | ∀ k : Fin 2, |abCoord g ((1 / (n : ℝ)) • y) k - ![(i : ℝ), (j : ℝ)] k| ≤ ρ}

theorem radius_le (g : RoadGeometry f) : 6 * ((g.s : ℝ) / 1000) ≤ 1 / 2 := by
  have := s_lt' g
  have := s_pos' g
  linarith

theorem tubeA_sub_cornerBall (g : RoadGeometry f) (n : ℕ+) (hn : 2 * latticeConstant g ≤
  (n : ℝ)) (i j : ℤ) :
    CopyWindowLocal.copyTube g n (gridRoad g n 0 (false, j))
        (copyParameterAt g n (gridRoad g n 0 (false, j)) ((i : ℝ) • directionA g + (j : ℝ) •
          directionB g) -
          6 * ((g.s : ℝ) / 1000) - 1)
        (copyParameterAt g n (gridRoad g n 0 (false, j)) ((i : ℝ) • directionA g + (j : ℝ) •
          directionB g) +
          6 * ((g.s : ℝ) / 1000) + 1) ⊆ cornerBall g n i j 20 := by
  have hR := radius_le g
  intro y hy
  obtain ⟨t, ht, hk⟩ := tube_coord g n _ hy
  have hdir : copyDirection g (gridRoad g n 0 (false, j)) = directionA g := by
    simp [copyDirection, gridRoad]
  have hpar := copyParameterAt_A g n i j
  have h0 := hk 0
  have h1 := hk 1
  have s0 := coord_shift_A g n hn j 0
  have s1 := coord_shift_A g n hn j 1
  rw [hdir, coord_A] at h0 h1
  have e0 : (![1, 0] : Fin 2 → ℝ) 0 = 1 := rfl
  have e1 : (![1, 0] : Fin 2 → ℝ) 1 = 0 := rfl
  have f0 : (![0, (j : ℝ)] : Fin 2 → ℝ) 0 = 0 := rfl
  have f1 : (![0, (j : ℝ)] : Fin 2 → ℝ) 1 = j := rfl
  rw [e0] at h0
  rw [e1] at h1
  rw [f0] at s0
  rw [f1] at s1
  rw [abs_le] at h0 h1 s0 s1
  obtain ⟨ht1, ht2⟩ := ht
  rw [hpar] at ht1 ht2
  intro k
  fin_cases k
  · change |abCoord g ((1 / (n : ℝ)) • y) 0 - (i : ℝ)| ≤ 20
    rw [abs_le]
    constructor <;> linarith [h0.1, h0.2, ht1, ht2]
  · change |abCoord g ((1 / (n : ℝ)) • y) 1 - (j : ℝ)| ≤ 20
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, s1.1, s1.2]

theorem tubeB_sub_cornerBall (g : RoadGeometry f) (n : ℕ+) (hn : 2 * latticeConstant g ≤
  (n : ℝ)) (i j : ℤ) :
    CopyWindowLocal.copyTube g n (gridRoad g n 0 (true, i))
        (copyParameterAt g n (gridRoad g n 0 (true, i)) ((i : ℝ) • directionA g + (j : ℝ) •
          directionB g) -
          6 * ((g.s : ℝ) / 1000) - 1)
        (copyParameterAt g n (gridRoad g n 0 (true, i)) ((i : ℝ) • directionA g + (j : ℝ) •
          directionB g) +
          6 * ((g.s : ℝ) / 1000) + 1) ⊆ cornerBall g n i j 20 := by
  have hR := radius_le g
  intro y hy
  obtain ⟨t, ht, hk⟩ := tube_coord g n _ hy
  have hdir : copyDirection g (gridRoad g n 0 (true, i)) = directionB g := by
    simp [copyDirection, gridRoad]
  have hpar := copyParameterAt_B g n i j
  have h0 := hk 0
  have h1 := hk 1
  have s0 := coord_shift_B g n hn i 0
  have s1 := coord_shift_B g n hn i 1
  rw [hdir, coord_B] at h0 h1
  have e0 : (![0, 1] : Fin 2 → ℝ) 0 = 0 := rfl
  have e1 : (![0, 1] : Fin 2 → ℝ) 1 = 1 := rfl
  have f0 : (![(i : ℝ), 0] : Fin 2 → ℝ) 0 = i := rfl
  have f1 : (![(i : ℝ), 0] : Fin 2 → ℝ) 1 = 0 := rfl
  rw [e0] at h0
  rw [e1] at h1
  rw [f0] at s0
  rw [f1] at s1
  rw [abs_le] at h0 h1 s0 s1
  obtain ⟨ht1, ht2⟩ := ht
  rw [hpar] at ht1 ht2
  intro k
  fin_cases k
  · change |abCoord g ((1 / (n : ℝ)) • y) 0 - (i : ℝ)| ≤ 20
    rw [abs_le]
    constructor <;> linarith [h0.1, h0.2, s0.1, s0.2]
  · change |abCoord g ((1 / (n : ℝ)) • y) 1 - (j : ℝ)| ≤ 20
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, ht1, ht2]

theorem gridCrossingVertex_eq_of_agree {g : RoadGeometry f} {n : ℕ+} (hn : 2 * latticeConstant g ≤
  (n : ℝ))
    (π : RoadPair P g n) (i j : ℤ) {w w' : World π.U (Bool × ℤ)}
    (h : AgreeIn (cornerBall g n i j 20) w w') :
    gridCrossingVertex π i j w' = gridCrossingVertex π i j w := by
  have hK : latticeConstant g ≤ (n : ℝ) := by
    have : 0 ≤ latticeConstant g := le_trans (norm_nonneg _) (le_max_left _ _)
    linarith
  exact crossingVertex_vertex_local hK π _ _ _
    (h.mono (Set.union_subset (tubeA_sub_cornerBall g n hn i j) (tubeB_sub_cornerBall g n hn i j)))

/-! ### The box region -/

/-- The inputs located in `z + [-S/2-2-r₀, S/2+2+r₀]²` (`(A, B)` coordinates of scaled space): the
region read by the
box excess (Part V, Section 7.1). -/
def boxRegion (g : RoadGeometry f) (n : ℕ+) (S r₀ : ℕ) (z : ℤ × ℤ) : Set Plane :=
  {y | ∀ k : Fin 2, |abCoord g ((1 / (n : ℝ)) • y) k - cellCoord z k| ≤ ((S / 2 : ℕ) : ℝ) + 2 + r₀}

theorem cornerBall_sub_boxRegion (g : RoadGeometry f) (n : ℕ+) (S r₀ : ℕ) (hr₀ : 18 ≤ r₀) (z : ℤ ×
ℤ)
    (i j : ℤ) (hi : |(i : ℝ) - z.1| ≤ ((S / 2 : ℕ) : ℝ)) (hj : |(j : ℝ) - z.2| ≤ ((S / 2 : ℕ) : ℝ))
    :
    cornerBall g n i j 20 ⊆ boxRegion g n S r₀ z := by
  intro y hy k
  have hr : (18 : ℝ) ≤ r₀ := by exact_mod_cast hr₀
  have h0 := hy k
  fin_cases k
  · have := hy 0
    change |abCoord g ((1 / (n : ℝ)) • y) 0 - (z.1 : ℝ)| ≤ ((S / 2 : ℕ) : ℝ) + 2 + r₀
    change |abCoord g ((1 / (n : ℝ)) • y) 0 - (i : ℝ)| ≤ 20 at this
    rw [abs_le] at this hi ⊢
    constructor <;> linarith [this.1, this.2, hi.1, hi.2]
  · have := hy 1
    change |abCoord g ((1 / (n : ℝ)) • y) 1 - (z.2 : ℝ)| ≤ ((S / 2 : ℕ) : ℝ) + 2 + r₀
    change |abCoord g ((1 / (n : ℝ)) • y) 1 - (j : ℝ)| ≤ 20 at this
    rw [abs_le] at this hj ⊢
    constructor <;> linarith [this.1, this.2, hj.1, hj.2]

theorem abs_corner_sub (a : ℤ) (m : ℕ) : |((a - (m : ℤ) : ℤ) : ℝ) - a| ≤ m := by
  push_cast
  rw [abs_le]
  constructor <;> linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem abs_corner_add (a : ℤ) (m : ℕ) : |((a + (m : ℤ) : ℤ) : ℝ) - a| ≤ m := by
  push_cast
  rw [abs_le]
  constructor <;> linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- The midpoint of a bond of the box lies in the box region. -/
theorem edgeMidpoint_mem_boxRegion {g : RoadGeometry f} {n : ℕ+} {S : ℕ} (r₀ : ℕ) {z : ℤ × ℤ} {e :
Edge}
    (he : e ∈ boxEdges g n S z) : edgeMidpoint e ∈ boxRegion g n S r₀ z := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ × ℤ, e.val = s(a, b) := by
    obtain ⟨⟨a, b⟩, h⟩ := Quot.exists_rep e.val
    exact ⟨a, b, h.symm⟩
  have ha : a ∈ (e : Sym2 (ℤ × ℤ)) := by
    show a ∈ e.val
    rw [hab]
    exact Sym2.mem_mk_left a b
  have hb : b ∈ (e : Sym2 (ℤ × ℤ)) := by
    show b ∈ e.val
    rw [hab]
    exact Sym2.mem_mk_right a b
  intro k
  have h1 := he a ha k
  have h2 := he b hb k
  have hr : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg r₀
  have hmid : (1 / (n : ℝ)) • edgeMidpoint e =
      (1 / 2 : ℝ) • ((1 / (n : ℝ)) • toPlane a + (1 / (n : ℝ)) • toPlane b) := by
    rw [CopyWindowLocal.edgeMidpoint_eq hab, midpoint_eq_smul_add, invOf_eq_inv]
    module
  rw [hmid, coord_smul, coord_add]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The box excess of the site `z` depends only on the inputs located in the box region (Part V,
Section 7.1).
-/
theorem boxExcess_eq_of_agree {g : RoadGeometry f} {n : ℕ+} (hn : 2 * latticeConstant g ≤ (n : ℝ))
    (π : RoadPair P g n) (S r₀ : ℕ) (hr₀ : 18 ≤ r₀) (z : ℤ × ℤ) {w w' : World π.U (Bool × ℤ)}
    (h : AgreeIn (boxRegion g n S r₀ z) w w') : boxExcess π S z w' = boxExcess π S z w := by
  have hsw : southWestCorner π S z w' = southWestCorner π S z w := by
    refine gridCrossingVertex_eq_of_agree hn π _ _ (h.mono (cornerBall_sub_boxRegion g n S r₀ hr₀ z
    _ _ ?_ ?_))
    · exact abs_corner_sub z.1 (S / 2)
    · exact abs_corner_sub z.2 (S / 2)
  have hne : northEastCorner π S z w' = northEastCorner π S z w := by
    refine gridCrossingVertex_eq_of_agree hn π _ _ (h.mono (cornerBall_sub_boxRegion g n S r₀ hr₀ z
    _ _ ?_ ?_))
    · exact abs_corner_add z.1 (S / 2)
    · exact abs_corner_add z.2 (S / 2)
  have hrp : ∀ a b : ℤ × ℤ, restrictedPassage w'.1 (boxEdges g n S z) a b =
      restrictedPassage w.1 (boxEdges g n S z) a b := fun a b =>
    restrictedPassage_congr (fun e he => (h.1 e (edgeMidpoint_mem_boxRegion r₀ he)).symm) a b
  unfold boxExcess
  rw [hsw, hne]
  cases southWestCorner π S z w <;> cases northEastCorner π S z w <;> simp [hrp]

/-! ### Comparison of the two conditionings -/

/-- Inside the box region the central observation regions of the other sites of the translate are
not met.
-/
theorem observation_trace {g : RoadGeometry f} {n : ℕ+} (S r₀ rObs : ℕ) (hr₀ : 20 ≤ r₀)
    (hS : 100 * (rObs + r₀) < S) (c z : ℤ × ℤ) (hz1 : (S : ℤ) ∣ z.1 - c.1) (hz2 : (S : ℤ) ∣ z.2 -
    c.2) :
    ∀ u ∈ boxRegion g n S r₀ z, (u ∈ observationRegion g n rObs z ↔
      u ∈ ⋃ z' ∈ {z' : ℤ × ℤ | (S : ℤ) ∣ z'.1 - c.1 ∧ (S : ℤ) ∣ z'.2 - c.2}, observationRegion g n
      rObs z') := by
  intro u hu
  constructor
  · intro h
    exact Set.mem_iUnion₂.mpr ⟨z, ⟨hz1, hz2⟩, h⟩
  · intro h
    obtain ⟨z', ⟨hz1', hz2'⟩, hu'⟩ := Set.mem_iUnion₂.mp h
    have hr : (20 : ℝ) ≤ r₀ := by exact_mod_cast hr₀
    have hSr : (100 * ((rObs : ℝ) + r₀)) < S := by exact_mod_cast hS
    have hrO : (0 : ℝ) ≤ rObs := Nat.cast_nonneg rObs
    have hh : ((S / 2 : ℕ) : ℝ) ≤ (S : ℝ) / 2 := by
      have := Nat.cast_div_le (α := ℝ) (m := S) (n := 2)
      simpa using this
    have hSpos : (0 : ℝ) < S := by linarith
    have key : ∀ a a' ca : ℤ, (S : ℤ) ∣ a - ca → (S : ℤ) ∣ a' - ca → ∀ ξ : ℝ,
        (a' : ℝ) - rObs ≤ ξ → ξ < (a' : ℝ) + rObs + 1 → |ξ - a| ≤ ((S / 2 : ℕ) : ℝ) + 2 + r₀ → a' =
        a := by
      intro a a' ca d1 d2 ξ h1 h2 h3
      have hd : (S : ℤ) ∣ a' - a := by
        have := dvd_sub d2 d1
        simpa using this
      have hlt : |a' - a| < (S : ℤ) := by
        have : |((a' - a : ℤ) : ℝ)| < (S : ℝ) := by
          push_cast
          rw [abs_lt]
          rw [abs_le] at h3
          constructor <;> linarith [h3.1, h3.2]
        exact_mod_cast this
      have := Int.eq_zero_of_abs_lt_dvd hd hlt
      omega
    have e1 : z'.1 = z.1 := key z.1 z'.1 c.1 hz1 hz1' _ (hu' 0).1 (hu' 0).2 (hu 0)
    have e2 : z'.2 = z.2 := key z.2 z'.2 c.2 hz2 hz2' _ (hu' 1).1 (hu' 1).2 (hu 1)
    have : z' = z := Prod.ext e1 e2
    rw [this] at hu'
    exact hu'

/-- Conditioning on all central observations of the translate gives the same mean excess as
conditioning on those of
the site `z` alone (Part V, Section 7.1). -/
theorem condMean_boxExcess_eq {g : RoadGeometry f} {n : ℕ+} (hn : 2 * latticeConstant g ≤ (n : ℝ))
    (π : RoadPair P g n) (S r₀ rObs : ℕ) (hr₀ : 20 ≤ r₀) (hS : 100 * (rObs + r₀) < S) (c z : ℤ × ℤ)
    (hz1 : (S : ℤ) ∣ z.1 - c.1) (hz2 : (S : ℤ) ∣ z.2 - c.2) (x : World π.U (Bool × ℤ)) :
    condMean P (observationRegion g n rObs z) (fun y => boxExcess π S z y) x =
      condMean P
        (⋃ z' ∈ {z' : ℤ × ℤ | (S : ℤ) ∣ z'.1 - c.1 ∧ (S : ℤ) ∣ z'.2 - c.2}, observationRegion g n
        rObs z')
        (fun y => boxExcess π S z y) x := by
  unfold condMean
  congr 1
  funext y
  exact (boxExcess_eq_of_agree hn π S r₀ (by omega) z
    (agreeIn_merge (observation_trace S r₀ rObs hr₀ hS c z hz1 hz2) x y)).symm

end AhlbergHoffman.Strict.Improvement.BoxChargeLocality
