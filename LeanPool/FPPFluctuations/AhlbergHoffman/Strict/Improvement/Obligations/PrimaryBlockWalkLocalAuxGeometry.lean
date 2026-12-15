/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostLocalAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLocalityAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingMinimizerSpecAuxBasic

/-!
# Helpers for `primaryBlockWalk_local`: the read regions lie in a tube of the nominal line

Source: Part V, Sections 9.2 and 9.5 ("one radius `L_b` about that point covers all inputs read").

`tubeBall g n τ M` is the tube `{z | ‖frame(z/n - τ A)‖ ≤ M}` of radius `M` about the point `τ A` of
the nominal line of `G`.
The regions that the locality of the column `i` reads (the radius-`11` tubes of the windows of `G`
over `[i - 1, i + 3]` and
of the walls `W_i, W_{i+1}` over `[-4, 4]`, the gauge windows of radius `40` of the walls at the
levels `-3, …, 3`, and the
squares of radius `100` of the two links) all lie in `tubeBall g n τ (|i - τ| + 130)`
(`region_of_ball`).
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal

namespace AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkLocalAux

variable {μ : PlaneNorm} {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+}

/-- The tube of radius `M` about the point `τ A` of the nominal line of `G` (scaled coordinates,
oblique norm).
-/
def tubeBall (g : RoadGeometry f) (n : ℕ+) (τ M : ℝ) : Set Plane :=
  {z | ‖g.frame ((1 / (n : ℝ)) • z - τ • directionA g)‖ ≤ M}

/-- `frame (a A + b B) = (a + s b, s a + b)`. -/
theorem frame_AB (g : RoadGeometry f) (a b : ℝ) :
    g.frame (a • directionA g + b • directionB g) = ![a + (g.s : ℝ) * b, (g.s : ℝ) * a + b] := by
  rw [map_add, map_smul, map_smul, WallStripAux.frame_directionA, WallStripAux.frame_directionB]
  ext i
  fin_cases i <;> simp <;> ring

/-- The oblique norm of `a A + b B` is at most `|a| + |b|`. -/
theorem norm_frame_AB_le (g : RoadGeometry f) (a b : ℝ) :
    ‖g.frame (a • directionA g + b • directionB g)‖ ≤ |a| + |b| := by
  have hs := WallStripAux.s_pos_real g
  have hs' := WallStripAux.s_lt_real g
  rw [frame_AB]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Real.norm_eq_abs]
    calc |a + (g.s : ℝ) * b| ≤ |a| + |(g.s : ℝ) * b| := abs_add_le _ _
      _ ≤ |a| + |b| := by
        rw [abs_mul, abs_of_pos hs]
        nlinarith [abs_nonneg b]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Real.norm_eq_abs]
    calc |(g.s : ℝ) * a + b| ≤ |(g.s : ℝ) * a| + |b| := abs_add_le _ _
      _ ≤ |a| + |b| := by
        rw [abs_mul, abs_of_pos hs]
        nlinarith [abs_nonneg a]

/-- The first frame coordinate in terms of the `(A, B)` coordinates. -/
theorem frame_zero_eq (g : RoadGeometry f) (e : Plane) :
    g.frame e 0 = abCoord g e 0 + (g.s : ℝ) * abCoord g e 1 := by
  have hd := WallStripAux.one_sub_sq_ne_zero g
  simp only [abCoord, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- The second frame coordinate in terms of the `(A, B)` coordinates. -/
theorem frame_one_eq (g : RoadGeometry f) (e : Plane) :
    g.frame e 1 = (g.s : ℝ) * abCoord g e 0 + abCoord g e 1 := by
  have hd := WallStripAux.one_sub_sq_ne_zero g
  simp only [abCoord, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- The oblique norm is at most twice the sup norm of the `(A, B)` coordinates. -/
theorem norm_frame_le_abCoord (g : RoadGeometry f) (e : Plane) :
    ‖g.frame e‖ ≤ 2 * ‖abCoord g e‖ := by
  have hs := WallStripAux.s_pos_real g
  have hs' := WallStripAux.s_lt_real g
  have h0 : |abCoord g e 0| ≤ ‖abCoord g e‖ := by simpa using norm_le_pi_norm (abCoord g e) 0
  have h1 : |abCoord g e 1| ≤ ‖abCoord g e‖ := by simpa using norm_le_pi_norm (abCoord g e) 1
  have hn := norm_nonneg (abCoord g e)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  fin_cases i
  · simp only [Fin.zero_eta, Real.norm_eq_abs]
    rw [frame_zero_eq]
    calc
      |abCoord g e 0 + (g.s : ℝ) * abCoord g e 1| ≤
          |abCoord g e 0| + |(g.s : ℝ) * abCoord g e 1| := abs_add_le _ _
      _ ≤ 2 * ‖abCoord g e‖ := by
        rw [abs_mul, abs_of_pos hs]
        nlinarith
  · simp only [Fin.mk_one, Real.norm_eq_abs]
    rw [frame_one_eq]
    calc
      |(g.s : ℝ) * abCoord g e 0 + abCoord g e 1| ≤
          |(g.s : ℝ) * abCoord g e 0| + |abCoord g e 1| := abs_add_le _ _
      _ ≤ 2 * ‖abCoord g e‖ := by
        rw [abs_mul, abs_of_pos hs]
        nlinarith

/-- The tube of a window of a copy whose nominal points are `a A + b B` with `|a - τ| + |b| + 11 ≤
M` lies in the tube of
radius `M` about `τ A`. -/
theorem copyTube_subset_ball {Λ : Type} (c : RoadCopy Λ) {lo hi τ M : ℝ}
    (h : ∀ t ∈ Icc lo hi, ∃ a b : ℝ, copyNominal g n c t = a • directionA g + b • directionB g ∧
      |a - τ| + |b| + 11 ≤ M) :
    copyTube g n c lo hi ⊆ tubeBall g n τ M := by
  rintro z ⟨t, ht, hz⟩
  obtain ⟨a, b, hnom, hM⟩ := h t ht
  have e : (1 / (n : ℝ)) • z - τ • directionA g =
      ((1 / (n : ℝ)) • z - copyNominal g n c t) + ((a - τ) • directionA g + b • directionB g) := by
    rw [hnom]; module
  change ‖g.frame ((1 / (n : ℝ)) • z - τ • directionA g)‖ ≤ M
  rw [e, map_add]
  calc ‖g.frame ((1 / (n : ℝ)) • z - copyNominal g n c t) + g.frame ((a - τ) • directionA g + b •
  directionB g)‖
      ≤ ‖g.frame ((1 / (n : ℝ)) • z - copyNominal g n c t)‖ +
        ‖g.frame ((a - τ) • directionA g + b • directionB g)‖ := norm_add_le _ _
    _ ≤ 11 + (|a - τ| + |b|) := add_le_add hz (norm_frame_AB_le g _ _)
    _ ≤ M := by linarith

/-- The gauge window at a level whose nominal point is `a A + b B` with `|a - τ| + |b| + 80 ≤ M`
lies in the tube of
radius `M` about `τ A`. -/
theorem gaugeWindow_subset_ball {Λ : Type} (c : RoadCopy Λ) (k : ℤ) {τ M a b : ℝ}
    (hnom : copyNominal g n c k = a • directionA g + b • directionB g) (hM : |a - τ| + |b| + 80 ≤ M)
    :
    gaugeWindow g n c k ⊆ tubeBall g n τ M := by
  intro z hz
  have hz' : ‖abCoord g ((1 / (n : ℝ)) • z - copyNominal g n c k)‖ ≤ 40 := hz
  have e : (1 / (n : ℝ)) • z - τ • directionA g =
      ((1 / (n : ℝ)) • z - copyNominal g n c k) + ((a - τ) • directionA g + b • directionB g) := by
    rw [hnom]; module
  change ‖g.frame ((1 / (n : ℝ)) • z - τ • directionA g)‖ ≤ M
  rw [e, map_add]
  calc ‖g.frame ((1 / (n : ℝ)) • z - copyNominal g n c k) + g.frame ((a - τ) • directionA g + b •
  directionB g)‖
      ≤ ‖g.frame ((1 / (n : ℝ)) • z - copyNominal g n c k)‖ +
        ‖g.frame ((a - τ) • directionA g + b • directionB g)‖ := norm_add_le _ _
    _ ≤ 2 * 40 + (|a - τ| + |b|) :=
        add_le_add ((norm_frame_le_abCoord g _).trans (by linarith)) (norm_frame_AB_le g _ _)
    _ ≤ M := by linarith

/-- The nominal point of the longitudinal road at the level `t` is `t A`. -/
theorem copyNominal_long (t : ℝ) :
    copyNominal g n (longRoad g n) t = t • directionA g + (0 : ℝ) • directionB g := by
  rw [PrimaryNodeSpecAux.longRoad_nominal, zero_smul, add_zero]

/-- The nominal point of the wall `W_j` at the level `t` is `j A + (t + φ) B` (exact origin). -/
theorem copyNominal_wall (φ : ℝ) (j : ℤ)
    (h : ∀ i : Fin 2, ∃ z : ℤ, ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) i = z) (t :
    ℝ) :
    copyNominal g n (wall g n φ j) t = (j : ℝ) • directionA g + (t + φ) • directionB g := by
  have hdir : copyDirection g (wall g n φ j) = directionB g := by simp [copyDirection, wall,
  gridRoad]
  rw [CrossingCostLocalAux.copyNominal_add _ t (-φ), PrimaryNodeSpecAux.wall_nominal φ j h, hdir]
  rw [show t - -φ = t + φ by ring]

/-- The square of radius `100` of a link of the column `j` whose row is at height `(j + c) s` with
`|c| ≤ 1` lies in the
tube of radius `127 + |j - τ|` about `τ A`. -/
theorem square_subset_ball (j k : ℤ) (τ c : ℝ) (hc : |c| ≤ 1)
    (hk : rowHeight g k = ((j : ℝ) + c) * (g.s : ℝ)) :
    LinkLocalityAux.square g n 100 j k ⊆ tubeBall g n τ (127 + |(j : ℝ) - τ|) := by
  have hs := WallStripAux.s_pos_real g
  have hs' := WallStripAux.s_lt_real g
  intro z ⟨h1, h2⟩
  have hu0 : uyCoord g ((1 / (n : ℝ)) • z) 0 =
      g.frame ((1 / (n : ℝ)) • z) 0 - (g.s : ℝ) * g.frame ((1 / (n : ℝ)) • z) 1 :=
    CrossingMinimizerSpecAux.uyCoord_zero_eq g _
  have hu1 : uyCoord g ((1 / (n : ℝ)) • z) 1 = g.frame ((1 / (n : ℝ)) • z) 1 :=
    CrossingMinimizerSpecAux.uyCoord_one_eq g _
  set F0 := g.frame ((1 / (n : ℝ)) • z) 0
  set F1 := g.frame ((1 / (n : ℝ)) • z) 1
  rw [hu0] at h1
  rw [hu1, hk] at h2
  have hfr : g.frame ((1 / (n : ℝ)) • z - τ • directionA g) = ![F0 - τ, F1 - (g.s : ℝ) * τ] := by
    rw [map_sub g.frame, map_smul g.frame τ, WallStripAux.frame_directionA]
    ext i
    fin_cases i
    · simp [F0, F1]
    · simp [F0, F1]; ring
  change ‖g.frame ((1 / (n : ℝ)) • z - τ • directionA g)‖ ≤ 127 + |(j : ℝ) - τ|
  rw [hfr]
  have hj := abs_nonneg ((j : ℝ) - τ)
  have hs2 : (g.s : ℝ) ^ 2 ≤ 1 := by nlinarith
  have hA := h1
  have hB := h2
  have hc0 := abs_nonneg c
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Real.norm_eq_abs]
    have key : F0 - τ = (F0 - (g.s : ℝ) * F1 - (j : ℝ) * (1 - (g.s : ℝ) ^ 2)) +
        (g.s : ℝ) * (F1 - ((j : ℝ) + c) * (g.s : ℝ)) + ((j : ℝ) - τ) + c * (g.s : ℝ) ^ 2 := by ring
    rw [key]
    have e1 : |(g.s : ℝ) * (F1 - ((j : ℝ) + c) * (g.s : ℝ))| ≤ 25 := by
      rw [abs_mul, abs_of_pos hs]
      nlinarith [abs_nonneg (F1 - ((j : ℝ) + c) * (g.s : ℝ))]
    have e2 : |c * (g.s : ℝ) ^ 2| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (g.s : ℝ) ^ 2)]
      nlinarith
    have t1 := abs_add_le (F0 - (g.s : ℝ) * F1 - (j : ℝ) * (1 - (g.s : ℝ) ^ 2) +
      (g.s : ℝ) * (F1 - ((j : ℝ) + c) * (g.s : ℝ)) + ((j : ℝ) - τ)) (c * (g.s : ℝ) ^ 2)
    have t2 := abs_add_le (F0 - (g.s : ℝ) * F1 - (j : ℝ) * (1 - (g.s : ℝ) ^ 2) +
      (g.s : ℝ) * (F1 - ((j : ℝ) + c) * (g.s : ℝ))) ((j : ℝ) - τ)
    have t3 := abs_add_le (F0 - (g.s : ℝ) * F1 - (j : ℝ) * (1 - (g.s : ℝ) ^ 2))
      ((g.s : ℝ) * (F1 - ((j : ℝ) + c) * (g.s : ℝ)))
    linarith
  · simp only [Fin.mk_one, Matrix.cons_val_one, Real.norm_eq_abs]
    have key : F1 - (g.s : ℝ) * τ = (F1 - ((j : ℝ) + c) * (g.s : ℝ)) + (g.s : ℝ) * (((j : ℝ) - τ) +
    c) := by ring
    rw [key]
    have e1 : |(g.s : ℝ) * (((j : ℝ) - τ) + c)| ≤ 1 / 4 * (|(j : ℝ) - τ| + 1) := by
      rw [abs_mul, abs_of_pos hs]
      have : |((j : ℝ) - τ) + c| ≤ |(j : ℝ) - τ| + 1 := (abs_add_le _ _).trans (by linarith)
      nlinarith [abs_nonneg (((j : ℝ) - τ) + c)]
    calc _ ≤ |F1 - ((j : ℝ) + c) * (g.s : ℝ)| + |(g.s : ℝ) * (((j : ℝ) - τ) + c)| := abs_add_le _ _
      _ ≤ 127 + |(j : ℝ) - τ| := by linarith

/-- The regions read by the locality of the column `i` at the phase `φ`: the radius-`11` tubes of
the windows of `G` over
`[i - 1, i + 3]` and of the walls `W_i, W_{i+1}` over `[-4, 4]`, their gauge windows at the levels
  `-3, …, 3`, and the
squares of radius `100` of the two links of the column, all lie in `R`. -/
structure Region (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (i : ℤ) (R : Set Plane) : Prop where
  long : copyTube g n (longRoad g n) ((i : ℝ) - 1) ((i : ℝ) + 3) ⊆ R
  wall0 : copyTube g n (wall g n φ i) (-3 - 1) (2 + 1 + 1) ⊆ R
  wall1 : copyTube g n (wall g n φ (i + 1)) (-3 - 1) (2 + 1 + 1) ⊆ R
  gauge0 : ∀ k : ℤ, ⌊(-3 : ℝ)⌋ ≤ k → k ≤ ⌊(2 : ℝ)⌋ + 1 → gaugeWindow g n (wall g n φ i) k ⊆ R
  gauge1 : ∀ k : ℤ, ⌊(-3 : ℝ)⌋ ≤ k → k ≤ ⌊(2 : ℝ)⌋ + 1 → gaugeWindow g n (wall g n φ (i + 1)) k ⊆ R
  square : ∀ upper : Bool, LinkLocalityAux.square g n 100 i (primaryRow i upper) ⊆ R

/-- The regions of the column `i` lie in the tube of radius `M ≥ |i - τ| + 130` about `τ A`. -/
theorem region_of_ball (φ : ℝ) (i : ℤ) (τ M : ℝ) (R : Set Plane) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1)
    (hex0 : ∀ j : Fin 2, ∃ z : ℤ, ((n : ℝ) • ((i : ℝ) • directionA g + φ • directionB g)) j = z)
    (hex1 : ∀ j : Fin 2, ∃ z : ℤ, ((n : ℝ) • (((i + 1 : ℤ) : ℝ) • directionA g + φ • directionB g))
    j = z)
    (hM : |(i : ℝ) - τ| + 130 ≤ M) (hR : tubeBall g n τ M ⊆ R) : Region g n φ i R := by
  have hi := abs_nonneg ((i : ℝ) - τ)
  have hi1 : |((i + 1 : ℤ) : ℝ) - τ| ≤ |(i : ℝ) - τ| + 1 := by
    push_cast
    calc |(i : ℝ) + 1 - τ| = |((i : ℝ) - τ) + 1| := by ring_nf
      _ ≤ |(i : ℝ) - τ| + |(1 : ℝ)| := abs_add_le _ _
      _ = |(i : ℝ) - τ| + 1 := by simp
  have hwall : ∀ (j : ℤ), |(j : ℝ) - τ| ≤ |(i : ℝ) - τ| + 1 →
      (∀ i' : Fin 2, ∃ z : ℤ, ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) i' = z) →
      copyTube g n (wall g n φ j) (-3 - 1) (2 + 1 + 1) ⊆ R ∧
        ∀ k : ℤ, ⌊(-3 : ℝ)⌋ ≤ k → k ≤ ⌊(2 : ℝ)⌋ + 1 → gaugeWindow g n (wall g n φ j) k ⊆ R := by
    intro j hj hex
    refine ⟨(copyTube_subset_ball _ (τ := τ) (M := M) ?_).trans hR, fun k hk1 hk2 => ?_⟩
    · intro t ht
      refine ⟨(j : ℝ), t + φ, copyNominal_wall φ j hex t, ?_⟩
      have h5 : |t + φ| ≤ 5 := by
        have ht1 := ht.1
        have ht2 := ht.2
        rw [abs_le]; constructor <;> linarith
      linarith
    · refine (gaugeWindow_subset_ball _ k (τ := τ) (M := M) (a := (j : ℝ)) (b := (k : ℝ) + φ)
        (copyNominal_wall φ j hex k) ?_).trans hR
      have f3 : ⌊(-3 : ℝ)⌋ = -3 := by
        rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num]; exact Int.floor_intCast _
      have f2 : ⌊(2 : ℝ)⌋ = 2 := by
        rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num]; exact Int.floor_intCast _
      have hk1' : (-3 : ℤ) ≤ k := by omega
      have hk2' : k ≤ 3 := by omega
      have h5 : |(k : ℝ) + φ| ≤ 4 := by
        have a1 : (-3 : ℝ) ≤ k := by exact_mod_cast hk1'
        have a2 : (k : ℝ) ≤ 3 := by exact_mod_cast hk2'
        rw [abs_le]; constructor <;> linarith
      linarith
  obtain ⟨hw0, hg0⟩ := hwall i (by linarith) hex0
  obtain ⟨hw1, hg1⟩ := hwall (i + 1) hi1 hex1
  refine ⟨?_, hw0, hw1, hg0, hg1, fun upper => ?_⟩
  · refine (copyTube_subset_ball _ (τ := τ) (M := M) ?_).trans hR
    intro t ht
    refine ⟨t, 0, copyNominal_long t, ?_⟩
    have h1 : |t - τ| ≤ |(i : ℝ) - τ| + 3 := by
      calc |t - τ| = |((i : ℝ) - τ) + (t - i)| := by ring_nf
        _ ≤ |(i : ℝ) - τ| + |t - i| := abs_add_le _ _
        _ ≤ |(i : ℝ) - τ| + 3 := by
          have : |t - i| ≤ 3 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
          linarith
    simp only [abs_zero]
    linarith
  · refine (square_subset_ball (g := g) (n := n) i (primaryRow i upper) τ
      (if upper then 9 / 16 else 7 / 16) ?_ (rowHeight_primaryRow g i upper)).trans ?_
    · cases upper <;> norm_num
    · intro z hz
      have hz' : ‖g.frame ((1 / (n : ℝ)) • z - τ • directionA g)‖ ≤ 127 + |(i : ℝ) - τ| := hz
      exact hR (show ‖g.frame ((1 / (n : ℝ)) • z - τ • directionA g)‖ ≤ M from le_trans hz' (by
      linarith))

end AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkLocalAux
