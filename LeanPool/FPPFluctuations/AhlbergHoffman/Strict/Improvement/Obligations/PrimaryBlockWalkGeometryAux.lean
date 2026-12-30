/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryBlockWalkGeometryAuxBasic

/-!
# Helpers for `primaryBlockWalk_geometry`: the pieces of a primary column

Source: Part V, Section 9.1 (the strip `|ξ₂| < 3s/5` and the drawdown of the primary paths in `ξ₁`),
Part V, Section 9.5.

In a grid world `y` in which `G` and the walls track their nominal lines (`LongOK`, `WallOK`) the
three kinds of pieces of
a primary column have vertex-level geometry (`VGood`):

* `longSeg_vgood`: a segment of `G` between two occurrences whose clocks are within `2 tol` of `j`
and `j + 1`
  (the abscissa follows the monotone clock up to `tol`, so the drawdown is at most `2 tol`);
* `wallSeg_vgood`: a segment of the wall `W_j` between two occurrences with heights in the band (the
abscissa is within `tol`
  of `j`);
* `crossing_vgood`: an admissible crossing at a row between `7s/16` and `9s/16` above the nominal
height of the column
  (the band and the abscissa range of the crossing, and its drawdown `b_back / d ≤ s / 19`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkGeometryAux

open BlockWalkChainAux WallStripAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

theorem tol_eq (g : RoadGeometry f) : tol g = 3 * ((g.s : ℝ) / 1000) := rfl

/-- The tolerance is small compared with `s / 19`. -/
theorem tol_le (g : RoadGeometry f) : tol g ≤ (g.s : ℝ) / 19 := by
  have := s_pos_real g
  rw [tol_eq]; linarith

/-- Three tolerances are small compared with `s / 19`. -/
theorem tol3_le (g : RoadGeometry f) : 3 * tol g ≤ (g.s : ℝ) / 19 := by
  have := s_pos_real g
  rw [tol_eq]; linarith

theorem tol_le_band (g : RoadGeometry f) : tol g ≤ 3 * (g.s : ℝ) / 5 := by
  have := s_pos_real g
  rw [tol_eq]; linarith

/-! ### A segment of `G` -/

theorem vx_eq_walkPoint (g : RoadGeometry f) (n : ℕ+) (p : ParametrizedWalk) (a : ℤ) {w : AnyWalk}
  {i : ℕ}
    (hv : w.2.2.getVert i = p.val.1 (a + i)) (k : Fin 2) :
    vx g n w i k = abCoord g ((1 / (n : ℝ)) • walkPoint p (((a + i : ℤ)) : ℝ)) k := by
  unfold vx
  rw [hv, walkPoint_intCast]

/-- A segment of `G` whose end clocks are within `2 tol` of `j` and `j + 1`. -/
theorem longSeg_vgood (π : RoadPair P g n) (y : World π.U (Bool × ℤ)) (hG : LongOK π y)
    {a b : ℤ} {w : AnyWalk} (h : occSegment (copyWalk π (longRoad g n) y) a b = some w) {j : ℤ}
    (ha : (j : ℝ) - 2 * tol g ≤ (copyWalk π (longRoad g n) y).val.2 (a : ℝ))
    (hb : (copyWalk π (longRoad g n) y).val.2 (b : ℝ) ≤ (j : ℝ) + 1 + 2 * tol g) :
    VGood g n ((j : ℝ) - 3 * tol g) ((j : ℝ) + 1 + 3 * tol g) (2 * tol g) (tol g) w := by
  obtain ⟨hab, hv⟩ := occSegment_getVert h
  have hlen := occSegment_length _ h
  have hmono : ∀ i : ℕ, i ≤ w.length →
      (copyWalk π (longRoad g n) y).val.2 (a : ℝ) ≤ (copyWalk π (longRoad g n) y).val.2 (((a +
          i : ℤ))
        : ℝ) ∧
      (copyWalk π (longRoad g n) y).val.2 (((a + i : ℤ)) : ℝ) ≤ (copyWalk π (longRoad g n) y).val.2
          (b
        : ℝ) := by
    intro i hi
    have hi' : (i : ℤ) ≤ b - a := by rw [← hlen]; exact_mod_cast hi
    constructor
    · refine clock_mono _ ?_
      have : (0 : ℤ) ≤ i := by positivity
      exact_mod_cast (by omega : a ≤ a + i)
    · refine clock_mono _ ?_
      exact_mod_cast (by omega : a + (i : ℤ) ≤ b)
  have hpt : ∀ i : ℕ, i ≤ w.length →
      |vx g n w i 0 - (copyWalk π (longRoad g n) y).val.2 (((a + i : ℤ)) : ℝ)| ≤ tol g ∧
        |vx g n w i 1| ≤ tol g := by
    intro i hi
    rw [vx_eq_walkPoint g n _ a (hv i hi), vx_eq_walkPoint g n _ a (hv i hi)]
    exact hG _
  refine ⟨fun i hi => ?_, fun i hi => (hpt i hi).2, fun i i' hii' hi' => ?_⟩
  · have h1 := abs_le.1 (hpt i hi).1
    have h2 := hmono i hi
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have h1 := abs_le.1 (hpt i (hii'.trans hi')).1
    have h2 := abs_le.1 (hpt i' hi').1
    have h3 : (copyWalk π (longRoad g n) y).val.2 (((a + i : ℤ)) : ℝ) ≤
        (copyWalk π (longRoad g n) y).val.2 (((a + i' : ℤ)) : ℝ) := by
      refine clock_mono _ ?_
      exact_mod_cast (by omega : a + (i : ℤ) ≤ a + i')
    linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### A segment of a wall -/

/-- A segment of the wall `W_j` between two occurrences whose heights are in the band `|ξ₂| ≤ 3s/5 -
tol`.
-/
theorem wallSeg_vgood (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (y : World π.U (Bool × ℤ)) (hW : WallOK
  π φ j y)
    {a b : ℤ} {w : AnyWalk} (h : occSegment (copyWalk π (wall g n φ j) y) a b = some w)
    (ha : -(3 * (g.s : ℝ) / 5 - tol g) ≤ hgt π φ j y (a : ℝ))
    (hb : hgt π φ j y (b : ℝ) ≤ 3 * (g.s : ℝ) / 5 - tol g) :
    VGood g n ((j : ℝ) - tol g) ((j : ℝ) + tol g) (2 * tol g) (3 * (g.s : ℝ) / 5) w := by
  obtain ⟨hab, hv⟩ := occSegment_getVert h
  have hlen := occSegment_length _ h
  have hmono : ∀ i : ℕ, i ≤ w.length →
      hgt π φ j y (a : ℝ) ≤ hgt π φ j y (((a + i : ℤ)) : ℝ) ∧
      hgt π φ j y (((a + i : ℤ)) : ℝ) ≤ hgt π φ j y (b : ℝ) := by
    intro i hi
    have hi' : (i : ℤ) ≤ b - a := by rw [← hlen]; exact_mod_cast hi
    constructor
    · have := clock_mono (copyWalk π (wall g n φ j) y) (x := (a : ℝ)) (y := (((a + i : ℤ)) : ℝ))
        (by exact_mod_cast (by omega : a ≤ a + (i : ℤ)))
      unfold hgt; linarith
    · have := clock_mono (copyWalk π (wall g n φ j) y) (x := (((a + i : ℤ)) : ℝ)) (y := (b : ℝ))
        (by exact_mod_cast (by omega : a + (i : ℤ) ≤ b))
      unfold hgt; linarith
  have hpt : ∀ i : ℕ, i ≤ w.length →
      |vx g n w i 0 - (j : ℝ)| ≤ tol g ∧ |vx g n w i 1 - hgt π φ j y (((a + i : ℤ)) : ℝ)| ≤
        tol g := by
    intro i hi
    rw [vx_eq_walkPoint g n _ a (hv i hi), vx_eq_walkPoint g n _ a (hv i hi)]
    exact hW _
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i i' hii' hi' => ?_⟩
  · have h1 := abs_le.1 (hpt i hi).1
    constructor <;> linarith [h1.1, h1.2]
  · have h1 := abs_le.1 (hpt i hi).2
    have h2 := hmono i hi
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have h1 := abs_le.1 (hpt i (hii'.trans hi')).1
    have h2 := abs_le.1 (hpt i' hi').1
    linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### An admissible crossing -/

theorem getVert_support_mem {a b : ℤ × ℤ} (γ : grid.Walk a b) (i : ℕ) : γ.getVert i ∈ γ.support :=
  SimpleGraph.Walk.getVert_mem_support γ i

/-- An admissible crossing at a row between `7s/16` and `9s/16` above the nominal height of the
column `j`.
-/
theorem crossing_vgood (φ : ℝ) (j k : ℤ) {a b : ℤ × ℤ} (γ : grid.Walk a b)
    (hγ : IsAdmissibleCrossing g n φ j k γ) (hs1 : (g.s : ℝ) < 1 / 10)
    (hlo : 7 * (g.s : ℝ) / 16 ≤ rowHeight g k - (g.s : ℝ) * j)
    (hhi : rowHeight g k - (g.s : ℝ) * j ≤ 9 * (g.s : ℝ) / 16) :
    VGood g n ((j : ℝ) - (g.s : ℝ) / 19) ((j : ℝ) + 1 + (g.s : ℝ) / 19) ((g.s : ℝ) / 19)
      (3 * (g.s : ℝ) / 5) (⟨a, b, γ⟩ : AnyWalk) := by
  have hs0 := s_pos_real g
  have hband : ∀ i : ℕ, CrossBand g j k (vx g n (⟨a, b, γ⟩ : AnyWalk) i 0) (vx g n (⟨a, b,
    γ⟩ : AnyWalk) i 1) :=
    fun i => crossBand_of_admissible n φ j k γ hγ hs1 (getVert_support_mem γ i)
  refine ⟨fun i _ => ⟨(hband i).2.1, (hband i).2.2⟩, fun i _ => ?_, fun i i' hii' hi' => ?_⟩
  · exact primary_arith hs0 hs1 (hband i).1 (hband i).2.1 (hband i).2.2 hlo hhi
  · have hi'len : i' ≤ γ.length := hi'
    have hi1 : i < γ.support.length := by rw [SimpleGraph.Walk.length_support]; omega
    have hi2 : i' < γ.support.length := by rw [SimpleGraph.Walk.length_support]; omega
    have hd := hγ.2 ⟨i, hi1⟩ ⟨i', hi2⟩ (Fin.mk_le_mk.2 hii')
    have e1 : γ.support[(⟨i, hi1⟩ : Fin γ.support.length)] = γ.getVert i :=
      (SimpleGraph.Walk.getVert_eq_support_getElem γ (n := i) (by omega)).symm
    have e2 : γ.support[(⟨i', hi2⟩ : Fin γ.support.length)] = γ.getVert i' :=
      (SimpleGraph.Walk.getVert_eq_support_getElem γ (n := i') hi'len).symm
    rw [e1, e2] at hd
    rw [uyCoord_zero_ab, uyCoord_zero_ab] at hd
    unfold backAllowance at hd
    have hd0 : (99 : ℝ) / 100 < 1 - (g.s : ℝ) ^ 2 := by nlinarith
    change vx g n _ i 0 ≤ vx g n _ i' 0 + (g.s : ℝ) / 19
    change abCoord g ((1 / (n : ℝ)) • toPlane (γ.getVert i)) 0 ≤
      abCoord g ((1 / (n : ℝ)) • toPlane (γ.getVert i')) 0 + (g.s : ℝ) / 19
    by_contra hlt
    rw [not_le] at hlt
    nlinarith [mul_lt_mul_of_pos_left hlt (by linarith : (0 : ℝ) < 1 - (g.s : ℝ) ^ 2)]

end AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkGeometryAux
