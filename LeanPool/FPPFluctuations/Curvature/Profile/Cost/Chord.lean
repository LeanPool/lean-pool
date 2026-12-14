/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Reduced
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.ScCell.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Displacements between the two anchors of a profile comparison. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Write the pair input directly for two vertices. -/
theorem profileCost_measure_chord {P : Measure (Config 1)} (μ : PtNorm 1)
    (t n w e v M : ℝ) (u z : Vertex 1) (hm : 0 < (z - u).1)
    (hp : ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ M →
      P {ω | e * (intTimeFactor ((m : ℝ) / n) + Real.sqrt (|(j - t * m) / w|)) <
        |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
          m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v)))
    (hs : |((z - u).2 0 : ℝ) / ((z - u).1 : ℝ)| ≤ M) :
    P {ω | e * (intTimeFactor (((z - u).1 : ℝ) / n) + Real.sqrt |lineOffset t 0 (z - u) / w|) <
        |(passageTime ω u z : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (z - u) -
          profileK μ t ((z - u).1 : ℝ) (lineOffset t 0 (z - u))|} ≤ ENNReal.ofReal (Real.exp (-v))
            := by
  let m := (z - u).1.toNat
  have hmcast : (m : ℤ) = (z - u).1 := Int.toNat_of_nonneg hm.le
  have hm₁ : 1 ≤ m := by omega
  have hmreal : (m : ℝ) = ((z - u).1 : ℝ) := by exact_mod_cast hmcast
  let j := (z - u).2 0
  have hz : vtx (u.1 + (m : ℤ)) (u.2 0 + j) = z := by
    rw [hmcast]
    simpa only [j, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, add_sub_cancel] using scCell_vtx_self z
  have hh := hp u.1 (u.2 0) m hm₁ j (by rwa [hmreal])
  rw [scCell_vtx_self, hz, hmreal] at hh
  convert hh using 5
  · simp only [lineOffset, sub_zero, j]
  · have hl : 0 < ((z - u).1 : ℝ) := by exact_mod_cast hm
    rw [profileK_eq μ t hl.ne']
    have he : t + lineOffset t 0 (z - u) / ((z - u).1 : ℝ) =
        (j : ℝ) / ((z - u).1 : ℝ) := by
      unfold lineOffset j
      field_simp
      ring
    rw [he]
    simp only [tangentLine, lineOffset, sub_zero]
    congr 1
    ring

/-- Endpoints with small physical slope relative to the reference slope are in the widened chart. -/
theorem profileCost_chord_slope_le {t M : ℝ} (u z : Vertex 1)
    (hl : 0 < ((z - u).1 : ℝ))
    (h : |lineOffset t 0 (z - u)| ≤ M * ((z - u).1 : ℝ)) :
    |((z - u).2 0 : ℝ) / ((z - u).1 : ℝ)| ≤ |t| + M := by
  rw [abs_div, abs_of_pos hl, div_le_iff₀ hl]
  have hsum : ((z - u).2 0 : ℝ) = t * ((z - u).1 : ℝ) + lineOffset t 0 (z - u) := by
    unfold lineOffset
    ring
  calc
    _ = |t * ((z - u).1 : ℝ) + lineOffset t 0 (z - u)| := congrArg abs hsum
    _ ≤ |t| * ((z - u).1 : ℝ) + M * ((z - u).1 : ℝ) := by
      have ht := abs_add_le (t * ((z - u).1 : ℝ)) (lineOffset t 0 (z - u))
      rw [abs_mul, abs_of_pos hl] at ht
      exact ht.trans (add_le_add_right h _)
    _ = _ := by ring

/-- Endpoint cap offsets control the length and height change of the chord. -/
theorem profileCost_chord_change (t : ℝ) (x y u z : Vertex 1) {L W : ℝ}
    (hu : |((u - x).1 : ℝ)| ≤ L) (hz : |((z - y).1 : ℝ)| ≤ L)
    (hu' : |lineOffset t 0 (u - x)| ≤ W) (hz' : |lineOffset t 0 (z - y)| ≤ W) :
    |((z - u).1 : ℝ) - ((y - x).1 : ℝ)| ≤ 2 * L ∧
      |lineOffset t 0 (z - u) - lineOffset t 0 (y - x)| ≤ 2 * W := by
  constructor
  · have he : ((z - u).1 : ℝ) - ((y - x).1 : ℝ) = ((z - y).1 : ℝ) - ((u - x).1 : ℝ) := by
      simp only [Prod.fst_sub, Int.cast_sub]
      ring
    rw [he]
    exact (abs_sub _ _).trans ((add_le_add hz hu).trans_eq (by ring))
  · have he : lineOffset t 0 (z - u) - lineOffset t 0 (y - x) =
        lineOffset t 0 (z - y) - lineOffset t 0 (u - x) := by
      simp only [lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
      ring
    rw [he]
    exact (abs_sub _ _).trans ((add_le_add hz' hu').trans_eq (by ring))

/-- The factor in the chord tail is at most a constant times the square root of the transverse size.
-/
theorem profileCost_chord_factor {l n y w B : ℝ} (hn : 0 < n) (hw : 0 < w)
    (hl : 0 ≤ l) (hl' : l ≤ 5 * n) (hy : |y| ≤ (B + 1) * w) (hB : 1 ≤ B) :
    intTimeFactor (l / n) + Real.sqrt |y / w| ≤ 5 * Real.sqrt B := by
  have h₁ : intTimeFactor (l / n) ≤ 3 := by
    unfold intTimeFactor
    split
    · rename_i h
      have hh := Real.rpow_le_rpow (div_nonneg hl hn.le) h (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [Real.one_rpow] at hh
      linarith only [hh]
    · apply (Real.sqrt_le_iff).mpr
      exact ⟨by norm_num, (div_le_iff₀ hn).mpr (by linarith only [hl', hn])⟩
  have h₂ : Real.sqrt |y / w| ≤ 2 * Real.sqrt B := by
    rw [abs_div, abs_of_pos hw]
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, (div_le_iff₀ hw).mpr ?_⟩
    rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hB)]
    exact hy.trans (mul_le_mul_of_nonneg_right (by linarith only [hB]) hw.le)
  have h₃ : 1 ≤ Real.sqrt B := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hB
  linarith only [h₁, h₂, h₃]

end FPPCurvature
