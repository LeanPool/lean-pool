/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCells.Geometry
import LeanPool.FPPFluctuations.Lattice.ScLargeLower.Cells
import LeanPool.FPPFluctuations.Lattice.ScCell.Geometry
import LeanPool.FPPFluctuations.Lattice.ScTightLoc.Geometry
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import Mathlib.Tactic.Linarith

/-! The comparison between a near pair of vertices and its cap anchors. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory Set
open scoped NNReal ENNReal

theorem intCell_chord_time_height {n t w H θ : ℝ} (hn : 0 < n) (hw : 0 < w)
    (hwn : w ≤ n) (ht : |t| ≤ 1) (hθ : θ ≤ 1 / 32) (x y u z : Vertex 1)
    (hxy₀ : 0 ≤ ((y - x).1 : ℝ)) (hxyH : ((y - x).1 : ℝ) ≤ H * n)
    (hnear : |((y - x).2 0 : ℝ) - t * (y - x).1| ≤ n / 4)
    (hu : |((x - u).1 : ℝ) - n| ≤ θ * n) (hz : |((z - y).1 : ℝ) - n| ≤ θ * n)
    (hu' : |((x - u).2 0 : ℝ) - t * (x - u).1| ≤ θ * w)
    (hz' : |((z - y).2 0 : ℝ) - t * (z - y).1| ≤ θ * w) :
    n ≤ ((z - u).1 : ℝ) ∧ ((z - u).1 : ℝ) ≤ (H + 3) * n ∧
      |((z - u).2 0 : ℝ) / ((z - u).1 : ℝ)| ≤ 2 ∧
      |(scCoordY t w z - scCoordY t w u) - (scCoordY t w y - scCoordY t w x)| ≤ 2 * θ := by
  let m := ((z - u).1 : ℝ)
  let k := ((z - u).2 0 : ℝ)
  have he : m = ((x - u).1 : ℝ) + ((y - x).1 : ℝ) + ((z - y).1 : ℝ) := by
    simp only [m, Prod.fst_sub, Int.cast_sub]
    ring
  have hθn := mul_le_mul_of_nonneg_right hθ hn.le
  have hθw := mul_le_mul_of_nonneg_right hθ hw.le
  have hm₁ : n ≤ m := by linarith only [he, hxy₀, (abs_le.mp hu).1, (abs_le.mp hz).1, hθn, hn]
  have hm₂ : m ≤ (H + 3) * n := by
    linarith only [he, hxyH, (abs_le.mp hu).2, (abs_le.mp hz).2, hθn, hn,
      show (H + 3) * n = H * n + 3 * n by ring]
  let e (v : Vertex 1) := (v.2 0 : ℝ) - t * v.1
  have hsum : e (z - u) = e (x - u) + e (y - x) + e (z - y) := by
    simp only [e, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
    ring
  have he₁ : |e (z - u)| ≤ n := by
    rw [hsum]
    have hh := (abs_add_le (e (x - u) + e (y - x)) (e (z - y))).trans
      (add_le_add (abs_add_le (e (x - u)) (e (y - x))) le_rfl)
    change |e (y - x)| ≤ n / 4 at hnear
    change |e (x - u)| ≤ θ * w at hu'
    change |e (z - y)| ≤ θ * w at hz'
    linarith only [hh, hnear, hu', hz', hθw, hwn, hn]
  have hm₀ := hn.trans_le hm₁
  have hk : |k| ≤ 2 * m := by
    have hh := abs_add_le (e (z - u)) (t * m)
    have htm : |t * m| ≤ m := by
      simpa only [abs_mul, abs_of_pos hm₀, one_mul] using mul_le_mul_of_nonneg_right ht hm₀.le
    rw [show e (z - u) + t * m = k by exact sub_add_cancel _ _] at hh
    linarith only [hh, he₁, hm₁, htm]
  refine ⟨hm₁, hm₂, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hm₀, div_le_iff₀ hm₀]
    exact hk
  · rw [← scLargeLower_coordY_sub, ← scLargeLower_coordY_sub]
    change |e (z - u) / w - e (y - x) / w| ≤ 2 * θ
    rw [← sub_div, hsum, show e (x - u) + e (y - x) + e (z - y) - e (y - x) =
      e (x - u) + e (z - y) by ring, abs_div, abs_of_pos hw, div_le_iff₀ hw]
    linarith only [abs_add_le (e (x - u)) (e (z - y)), hu', hz',
      show 2 * θ * w = 2 * (θ * w) by ring]

theorem intCell_chord_reduced_lower (μ : PtNorm 1) {n q w t V : ℝ}
    (hn : 0 < n) (hq : 0 < q) (hw : 0 < w) (heq : n * secondDiff μ t (w / n) = q)
    (ω : Config 1) (u z : Vertex 1) (hm : 0 < (z - u).1)
    (htail : |(passageTime ω u z : ℝ) -
        ((z - u).1 : ℝ) * slopeCost μ (((z - u).2 0 : ℝ) / ((z - u).1 : ℝ))| ≤ q * V) :
    |scCoordY t w z - scCoordY t w u| - 2 * scCoordR n (z - u) - V ≤
      intFreeCost μ t (symmSecant μ t (w / n)) q hq ω u z := by
  let d := z - u
  let m := (d.1 : ℝ)
  let k := (d.2 0 : ℝ)
  have hm₀ : 0 < m := by
    change 0 < ((z - u).1 : ℝ)
    exact_mod_cast hm
  have hp : m • pt2 1 (k / m) = point d := by
    rw [apGeom_pt2_smul, mul_one, mul_div_cancel₀ _ hm₀.ne', sc_tight_loc_point_coords]
  have hnrm : μ.val (point d) = m * slopeCost μ (k / m) := by
    rw [← hp, map_smul_eq_mul, Real.norm_of_nonneg hm₀.le, slopeCost]
  rw [← scLargeLower_coordY_sub]
  have hshape := intCell_reduced_norm_lower μ hn hq hw heq d hm
  rw [hnrm] at hshape
  apply (le_div_iff₀ hq).1 at hshape
  change _ ≤ (_ - _) / q
  apply (le_div_iff₀ hq).2
  have hclose := (abs_le.mp htail).1
  change -(q * V) ≤ (passageTime ω u z : ℝ) - m * slopeCost μ (k / m) at hclose
  linarith only [hshape, hclose, show
    (|scCoordY t w d| - 2 * scCoordR n d - V) * q =
      (|scCoordY t w d| - 2 * scCoordR n d) * q - q * V by ring]

theorem intCell_measure_chord_of_vtx {P : Measure (Config 1)} (μ : PtNorm 1)
    (t n w e v : ℝ) (u z : Vertex 1) (hm : 0 < (z - u).1)
    (hp : ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 →
      P {ω | e * (intTimeFactor ((m : ℝ) / n) + Real.sqrt (|(j - t * m) / w|)) <
        |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
          m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v)))
    (hs : |((z - u).2 0 : ℝ) / ((z - u).1 : ℝ)| ≤ 2) :
    P {ω | e * (intTimeFactor (scCoordR n (z - u)) + Real.sqrt |scCoordY t w (z - u)|) <
        |(passageTime ω u z : ℝ) -
          ((z - u).1 : ℝ) * slopeCost μ (((z - u).2 0 : ℝ) / ((z - u).1 : ℝ))|} ≤
      ENNReal.ofReal (Real.exp (-v)) := by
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
  exact hh

end FPPLattice
