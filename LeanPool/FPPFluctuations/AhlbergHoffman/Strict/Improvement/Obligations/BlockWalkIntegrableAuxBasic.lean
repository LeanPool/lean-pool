/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GaugeInterpolationAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeMeanAuxBasic

/-!
# Pathwise bounds of the gauge at an occurrence (helpers for `blockWalk_integrable`)

Source: Part V, Section 9.5 ("These portions lie in a bounded number of integrable complete periods
at fixed `n`").
For a copy whose walk tracks its nominal line, the interpolated gauge at an occurrence of nominal
level in `[i, i + 1)` is
bounded by the marked gauge `ψ_i`, the excess of the period `i` and the period slope `C_i`, up to a
constant depending on
the tracking (`abs_gaugeAt_le`): the raw cost from the first cut of level `i` to the occurrence is
at most that of the
whole period, and the tilted displacement of a tracked walk over a nominal distance `s` is at most
`dispConst`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.BlockWalkIntegrableAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

theorem abs_tilt_le_one (n : ℕ+) : |tilt n| ≤ 1 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
  have h2 : (1 : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
  have h3 : 0 < 1 / (2 * (n : ℝ) ^ 2) := by positivity
  have h4 : 1 / (2 * (n : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact h2
  unfold tilt
  rw [abs_le]
  constructor <;> linarith only [h3, h4]

/-- The walk of the copy `c` in the world `y` tracks its nominal line within `r = s / 1000`. -/
def CopyTracks (π : RoadPair P g n) (c : RoadCopy Λ) (y : World π.U Λ) : Prop :=
  ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π c y) u - (1 / (n : ℝ)) • toPlane c.shift
    -
    (copyWalk π c y).val.2 u • copyDirection g c)‖ ≤ (g.s : ℝ) / 1000

/-- The displacement of a tracked walk between two occurrences of nominal levels `a, b` is
controlled by `|b - a|`.
-/
theorem abs_apply_diff_le (h : Plane →L[ℝ] ℝ) (n : ℕ+) (frame : Plane ≃L[ℝ] (Fin 2 →
  ℝ)) (d z : Plane)
    (r : ℝ) (p : ParametrizedWalk)
    (hp : ∀ u : ℝ, ‖frame ((1 / (n : ℝ)) • walkPoint p u - (1 / (n : ℝ)) • z - p.val.2 u • d)‖ ≤ r)
    (a b : ℝ) :
    |h (walkPoint p b - walkPoint p a)| ≤
      (n : ℝ) * ‖h.comp (frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ *
        (2 * r + |p.val.2 b - p.val.2 a| * ‖frame d‖) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hb := hp b
  have ha := hp a
  set wb := walkPoint p b
  set wa := walkPoint p a
  set tb := p.val.2 b
  set ta := p.val.2 a
  have hv : frame ((1 / (n : ℝ)) • (wb - wa)) =
      frame ((1 / (n : ℝ)) • wb - (1 / (n : ℝ)) • z - tb • d) -
        frame ((1 / (n : ℝ)) • wa - (1 / (n : ℝ)) • z - ta • d) + (tb - ta) • frame d := by
    simp only [map_sub, map_smul, smul_sub, sub_smul]
    abel
  have hvn : ‖frame ((1 / (n : ℝ)) • (wb - wa))‖ ≤ 2 * r + |tb - ta| * ‖frame d‖ := by
    rw [hv]
    calc ‖frame ((1 / (n : ℝ)) • wb - (1 / (n : ℝ)) • z - tb • d) -
            frame ((1 / (n : ℝ)) • wa - (1 / (n : ℝ)) • z - ta • d) + (tb - ta) • frame d‖
        ≤ ‖frame ((1 / (n : ℝ)) • wb - (1 / (n : ℝ)) • z - tb • d) -
            frame ((1 / (n : ℝ)) • wa - (1 / (n : ℝ)) • z - ta • d)‖ +
          ‖(tb - ta) • frame d‖ := norm_add_le _ _
      _ ≤ (‖frame ((1 / (n : ℝ)) • wb - (1 / (n : ℝ)) • z - tb • d)‖ +
            ‖frame ((1 / (n : ℝ)) • wa - (1 / (n : ℝ)) • z - ta • d)‖) +
          |tb - ta| * ‖frame d‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact norm_sub_le _ _
      _ ≤ 2 * r + |tb - ta| * ‖frame d‖ := by linarith only [ha, hb]
  have hh : h (wb - wa) =
      (n : ℝ) * (h.comp (frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)) (frame ((1 / (n : ℝ)) • (wb - wa)))
        := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, map_smul, smul_eq_mul]
    field_simp
  rw [hh, abs_mul, abs_of_pos hn, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hn.le
  calc |(h.comp (frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)) (frame ((1 / (n : ℝ)) • (wb - wa)))|
      ≤ ‖h.comp (frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * ‖frame ((1 / (n : ℝ)) • (wb - wa))‖ :=
        (Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hvn (norm_nonneg _)

/-- The tilted displacement bound of a copy over a nominal distance `s`. -/
noncomputable def dispConst (g : RoadGeometry f) (n : ℕ+) (c : RoadCopy Λ) (s : ℝ) : ℝ :=
  (n : ℝ) * ‖f.h.comp (g.frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ *
    (2 * ((g.s : ℝ) / 1000) + s * ‖g.frame (copyDirection g c)‖)

theorem dispConst_nonneg (g : RoadGeometry f) (n : ℕ+) (c : RoadCopy Λ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ dispConst g n c s := by
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hg : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
  unfold dispConst
  positivity

/-- The tilted displacement of a tracked copy between two occurrences whose nominal levels differ by
at most `s`.
-/
theorem abs_tilt_apply_le (π : RoadPair P g n) (c : RoadCopy Λ) (y : World π.U Λ) (hc : CopyTracks
  π c y)
    (a b : ℝ) {s : ℝ} (hs : |(copyWalk π c y).val.2 b - (copyWalk π c y).val.2 a| ≤ s) :
    |tilt n * f.h (walkPoint (copyWalk π c y) b - walkPoint (copyWalk π c y) a)| ≤ dispConst g n c
      s := by
  have h1 := abs_apply_diff_le f.h n g.frame (copyDirection g c) (toPlane c.shift) ((g.s : ℝ) /
    1000)
    (copyWalk π c y) hc a b
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hnn : 0 ≤ (n : ℝ) * ‖f.h.comp (g.frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ := by positivity
  have h2 : (n : ℝ) * ‖f.h.comp (g.frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ *
      (2 * ((g.s : ℝ) / 1000) + |(copyWalk π c y).val.2 b - (copyWalk π c y).val.2 a| *
        ‖g.frame (copyDirection g c)‖) ≤ dispConst g n c s := by
    unfold dispConst
    refine mul_le_mul_of_nonneg_left ?_ hnn
    have := mul_le_mul_of_nonneg_right hs (norm_nonneg (g.frame (copyDirection g c)))
    linarith only [this]
  calc |tilt n * f.h (walkPoint (copyWalk π c y) b - walkPoint (copyWalk π c y) a)|
      = |tilt n| * |f.h (walkPoint (copyWalk π c y) b - walkPoint (copyWalk π c y) a)| :=
        abs_mul _ _
    _ ≤ 1 * |f.h (walkPoint (copyWalk π c y) b - walkPoint (copyWalk π c y) a)| :=
        mul_le_mul_of_nonneg_right (abs_tilt_le_one n) (abs_nonneg _)
    _ ≤ dispConst g n c s := by rw [one_mul]; exact h1.trans h2

/-- The raw cost of an occurrence interval is monotone in the right endpoint. -/
theorem fractionalOccurrenceCost_le {ω : Config} (p : ParametrizedWalk) {a b c : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) :
    fractionalOccurrenceCost ω p a b ≤ fractionalOccurrenceCost ω p a c := by
  have := GaugeInterpolationAux.fractionalOccurrenceCost_add ω p hab hbc
  have h0 := MarkedGaugeMeanAux.fractionalOccurrenceCost_nonneg ω p b c
  linarith only [this, h0]

/-- The gauge at an occurrence in the marked period `i` of a tracked copy (see the module
docstring).
-/
theorem abs_gaugeAt_le (π : RoadPair P g n) (c : RoadCopy Λ) (y : World π.U Λ) (hc : CopyTracks π c
  y)
    {u : ℝ} {i : ℤ} (hu : ⌊(copyWalk π c y).val.2 u⌋ = i) :
    |gaugeAt π c y u| ≤ |markedGauge π c y i| +
      (|copyForward π c y i 1| + 2 * dispConst g n c 1) + |periodSlope π c y i| := by
  set p := copyWalk π c y with hp
  have h1 : (i : ℝ) ≤ p.val.2 u := by
    have := Int.floor_le (p.val.2 u)
    rwa [hu] at this
  have h2 : p.val.2 u < (i : ℝ) + 1 := by
    have := Int.lt_floor_add_one (p.val.2 u)
    rwa [hu] at this
  have hcut : copyCut π c y i ≤ u := GaugeInterpolationAux.copyCut_le_of_floor_eq π c y hu
  have hcut1 : u ≤ copyCut π c y ((i : ℝ) + 1) := by
    refine le_of_lt (lt_of_not_ge fun hh => ?_)
    have := (Roads.cutParameter_le_iff p ((i : ℝ) + 1) u).1 hh
    linarith only [this, h2]
  have hlevA : p.val.2 (copyCut π c y i) = i := Roads.clock_cutParameter p i
  have hlevB : p.val.2 (copyCut π c y ((i : ℝ) + 1)) = (i : ℝ) + 1 := Roads.clock_cutParameter p _
  have hQ : copyForward π c y i 1 =
      forwardExcess f.h n y.1 p (copyCut π c y i) (copyCut π c y ((i : ℝ) + 1)) := by
    unfold copyForward
    simp only [Nat.cast_one]
    rfl
  -- the displacement bounds
  have hdu : |tilt n * f.h (walkPoint p u - walkPoint p (copyCut π c y i))| ≤ dispConst g n c 1 :=
    by
    refine abs_tilt_apply_le π c y hc _ _ ?_
    rw [hlevA, abs_of_nonneg (by linarith only [h1])]
    linarith only [h2]
  have hdb : |tilt n * f.h (walkPoint p (copyCut π c y ((i : ℝ) + 1)) -
      walkPoint p (copyCut π c y i))| ≤ dispConst g n c 1 := by
    refine abs_tilt_apply_le π c y hc _ _ ?_
    rw [hlevA, hlevB]
    simp
  have hfe : |forwardExcess f.h n y.1 p (copyCut π c y i) u| ≤
      |copyForward π c y i 1| + 2 * dispConst g n c 1 := by
    have hmono := fractionalOccurrenceCost_le (ω := y.1) p hcut hcut1
    have hnn := MarkedGaugeMeanAux.fractionalOccurrenceCost_nonneg y.1 p (copyCut π c y i) u
    unfold forwardExcess at hQ ⊢
    have hq := le_abs_self (fractionalOccurrenceCost y.1 p (copyCut π c y i)
        (copyCut π c y ((i : ℝ) + 1)) - tilt n * f.h (walkPoint p (copyCut π c y ((i : ℝ) + 1)) -
        walkPoint p (copyCut π c y i)))
    rw [← hQ] at hq
    have hq' := neg_abs_le (copyForward π c y i 1)
    have hdu' := abs_le.mp hdu
    have hdb' := abs_le.mp hdb
    rw [abs_le]
    constructor
    · linarith only [hnn, hdu'.2, hdb'.1, hdb'.2, hq', hmono, hq, hQ]
    · linarith only [hnn, hdu'.1, hdb'.1, hdb'.2, hq', hmono, hq, hQ]
  rw [GaugeInterpolationAux.gaugeAt_eq π c y hu]
  have hC : |(p.val.2 u - i) * periodSlope π c y i| ≤ |periodSlope π c y i| := by
    rw [abs_mul, abs_of_nonneg (by linarith only [h1])]
    have : p.val.2 u - i ≤ 1 := by linarith only [h2]
    exact mul_le_of_le_one_left (abs_nonneg _) this
  calc |markedGauge π c y i + forwardExcess f.h n y.1 p (copyCut π c y i) u -
          (p.val.2 u - i) * periodSlope π c y i|
      ≤ |markedGauge π c y i + forwardExcess f.h n y.1 p (copyCut π c y i) u| +
          |(p.val.2 u - i) * periodSlope π c y i| := abs_sub _ _
    _ ≤ (|markedGauge π c y i| + |forwardExcess f.h n y.1 p (copyCut π c y i) u|) +
          |periodSlope π c y i| := by
        gcongr
        exact abs_add_le _ _
    _ ≤ _ := by linarith only [hfe]

end AhlbergHoffman.Strict.Improvement.BlockWalkIntegrableAux
