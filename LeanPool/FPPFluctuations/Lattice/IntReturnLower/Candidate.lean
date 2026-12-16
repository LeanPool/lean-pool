/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntLaws
public import LeanPool.FPPFluctuations.Lattice.IntPinLogic
public import LeanPool.FPPFluctuations.Lattice.IntEpigraph.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A strict negative pin cost yields a finite epigraph point. The free-cell lower
bound confines its terminal coordinate when the scaled pin penalty is large.
-/

public section

namespace FPPLattice

open CurvatureVariance Set
open scoped ENNReal

private theorem int_return_strip_finite {N : ℕ} (hN : 2 ≤ N) (ω : Config 1)
    (i j : ℤ) : stripTime 0 N ω (vtx 0 i) (vtx N j) ≠ ⊤ := by
  apply ne_of_lt
  apply stripTime_lt_top (by exact_mod_cast hN)
  · exact ⟨le_rfl, Int.natCast_nonneg N⟩
  · exact ⟨Int.natCast_nonneg N, le_rfl⟩

private theorem int_return_normalized_candidate (μ : PtNorm 1) (N : ℕ) (hN : 2 ≤ N)
    (t b q γ lam r : ℝ) (hq : 0 < q) (i a : ℤ) (ω : Config 1)
    (hpin : powPinCost μ N t (b + γ / q) lam i a ω < ((-r * q : ℝ) : EReal)) :
    ∃ j : ℤ,
      let w := q ^ 2
      let hw := sq_pos_of_pos hq
      let x := intSpace t w hw 0 i
      let y := intSpace t w hw N j
      let y₀ := intSpace t w hw N a
      let l := scLinear μ t b (vtx N j - vtx 0 i)
      let s := stripTime 0 N ω (vtx 0 i) (vtx N j)
      (s.toReal - l) / q - γ * (y - x) + (lam * q) * |y - y₀| < -r := by
  rw [powPinCost, termCost, iInf_lt_iff] at hpin
  obtain ⟨j, hj⟩ := hpin
  refine ⟨j, ?_⟩
  let s := stripTime 0 N ω (vtx 0 i) (vtx N j)
  let d : ℝ := (j : ℝ) - i - N * t
  let l := scLinear μ t b (vtx N j - vtx 0 i)
  have hl : l = N * slopeCost μ t + b * d := by
    simp only [l, d, scLinear, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub,
      Int.cast_natCast, sub_zero, vtx]
    ring
  have hd : intSpace t (q ^ 2) (sq_pos_of_pos hq) N j -
      intSpace t (q ^ 2) (sq_pos_of_pos hq) 0 i = d / q ^ 2 := by
    simp only [intSpace, scCoordY, vtx, Int.cast_natCast, Int.cast_zero, mul_zero, sub_zero, d]
    rw [← sub_div]
    ring
  have ha : intSpace t (q ^ 2) (sq_pos_of_pos hq) N j -
      intSpace t (q ^ 2) (sq_pos_of_pos hq) N a = ((j : ℝ) - a) / q ^ 2 := by
    simp only [intSpace, scCoordY, vtx, Int.cast_natCast]
    rw [← sub_div]
    congr 1
    ring
  change (s : EReal) +
    ((-(N * slopeCost μ t) - (b + γ / q) * d + lam * |(j : ℝ) - a| : ℝ) : EReal) < _ at hj
  rw [← EReal.coe_ennreal_toReal (int_return_strip_finite hN ω i j),
    ← EReal.coe_add, EReal.coe_lt_coe_iff] at hj
  dsimp only
  rw [hd, ha, abs_div, abs_of_nonneg (sq_nonneg q)]
  change (s.toReal - l) / q - γ * (d / q ^ 2) + lam * q * (|(j : ℝ) - a| / q ^ 2) < -r
  rw [show (s.toReal - l) / q - γ * (d / q ^ 2) +
      lam * q * (|(j : ℝ) - a| / q ^ 2) =
      (s.toReal - l - (γ / q) * d + lam * |(j : ℝ) - a|) / q by
        field_simp [hq.ne']]
  apply (div_lt_iff₀ hq).2
  rw [hl]
  linarith only [hj]

private theorem int_return_candidate_window {x y y₀ z γ lamq r v₀ V : ℝ}
    (hx : |x| ≤ r) (hy₀ : |y₀ - v₀| ≤ r)
    (hz : -V ≤ z) (hγ : |γ| ≤ 1) (hlamq : 2 ≤ lamq) (hr : 0 < r)
    (hcost : z - γ * (y - x) + lamq * |y - y₀| < -r) :
    |y| ≤ V + 2 * |v₀| + 3 * r := by
  have htilt : γ * (y - x) ≤ |y - x| := calc
    _ ≤ |γ * (y - x)| := le_abs_self _
    _ = |γ| * |y - x| := abs_mul _ _
    _ ≤ 1 * |y - x| := mul_le_mul_of_nonneg_right hγ (abs_nonneg _)
    _ = _ := one_mul _
  have hpenalty : 2 * |y - y₀| ≤ lamq * |y - y₀| :=
    mul_le_mul_of_nonneg_right hlamq (abs_nonneg _)
  have htriangle := abs_sub_le y y₀ x
  have hy₀x := abs_sub_le y₀ v₀ x
  have hv₀x := abs_sub_le v₀ 0 x
  rw [sub_zero, zero_sub, abs_neg] at hv₀x
  have hy := abs_sub_le y y₀ 0
  have hy₀abs := abs_sub_le y₀ v₀ 0
  rw [sub_zero, sub_zero] at hy hy₀abs
  linarith only [hx, hy₀, hz, htilt, hpenalty, htriangle, hy₀x, hv₀x, hy, hy₀abs, hcost, hr]

/-- A negative pin cost from a start in the box yields an epigraph hit in a bounded window
whenever the free costs from that start are bounded below. -/
theorem int_return_pin_epi_hit (μ : PtNorm 1) (n N : ℕ) (hN : 2 ≤ N)
    (t r v₀ γ lam V : ℝ) (hr : 0 < r) (hγ : |γ| ≤ 1)
    (hq : 0 < scaleR μ n t) (hlamq : 2 ≤ lam * scaleR μ n t)
    (i a : ℤ) (ω : Config 1) (hbox : (i, a) ∈ intPinBox n N μ t r v₀)
    (hfree : ∀ j : ℤ,
      let q := scaleR μ n t
      (-V) ≤ intFreeCost μ t (symmSecant μ t (q ^ 2 / n)) q hq ω (vtx 0 i) (vtx N j))
    (hpin : let q := scaleR μ n t
      powPinCost μ N t (symmSecant μ t (q ^ 2 / n) + γ / q) lam i a ω <
        ((-r * q : ℝ) : EReal)) :
    let R := V + 2 * |v₀| + 3 * r
    intEpiHit (intNaturalEpi μ n t hq N ω) (Icc (-r) r) (Icc (-R) R) γ (-r) := by
  let q := scaleR μ n t
  let w := q ^ 2
  have hw : 0 < w := sq_pos_of_pos hq
  let b := symmSecant μ t (w / n)
  obtain ⟨j, hj⟩ := int_return_normalized_candidate μ N hN t b q γ lam r hq i a ω hpin
  let x := intSpace t w hw 0 i
  let y := intSpace t w hw N j
  let y₀ := intSpace t w hw N a
  let l := scLinear μ t b (vtx N j - vtx 0 i)
  let s := stripTime 0 N ω (vtx 0 i) (vtx N j)
  change |(i : ℝ)| ≤ r * w ∧ |(a : ℝ) - t * N - v₀ * w| ≤ r * w at hbox
  have hx : |x| ≤ r := by
    change |((i : ℝ) - t * (0 : ℤ)) / w| ≤ r
    rw [Int.cast_zero, mul_zero, sub_zero, abs_div, abs_of_pos hw]
    exact (div_le_iff₀ hw).2 hbox.1
  have hy₀ : |y₀ - v₀| ≤ r := by
    change |((a : ℝ) - t * ((N : ℤ) : ℝ)) / w - v₀| ≤ r
    rw [Int.cast_natCast, div_sub' hw.ne', mul_comm w v₀, abs_div, abs_of_pos hw]
    exact (div_le_iff₀ hw).2 hbox.2
  have hsfin : s ≠ ⊤ := int_return_strip_finite hN ω i j
  have hsfree : (passageTime ω (vtx 0 i) (vtx N j) : ℝ) ≤ s.toReal := by
    exact (ENNReal.toReal_le_toReal ENNReal.coe_ne_top hsfin).2
      (passageTime_le_stripTime 0 N ω (vtx 0 i) (vtx N j))
  have hz : -V ≤ (s.toReal - l) / q :=
    (hfree j).trans (div_le_div_of_nonneg_right (sub_le_sub_right hsfree l) hq.le)
  change (s.toReal - l) / q - γ * (y - x) + lam * q * |y - y₀| < -r at hj
  have hy := int_return_candidate_window hx hy₀ hz hγ hlamq hr hj
  refine ⟨x, abs_le.mp hx, y, abs_le.mp hy, ?_⟩
  apply (int_gridEpi_reach_iff μ t b q w hq hw 0 N ω _ _ _).2
  refine ⟨i, j, rfl, rfl, ?_⟩
  have hpen : 0 ≤ lam * q * |y - y₀| :=
    mul_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans hlamq) (abs_nonneg _)
  have hle : (s.toReal - l) / q ≤ -r + γ * (y - x) := by linarith only [hj, hpen]
  have htime : s.toReal ≤ q * (-r + γ * (y - x)) + l := by
    have hh := (div_le_iff₀ hq).1 hle
    linarith only [hh, mul_comm q (-r + γ * (y - x))]
  exact ⟨ENNReal.toReal_nonneg.trans htime,
    by simpa only [ENNReal.ofReal_toReal hsfin] using ENNReal.ofReal_le_ofReal htime⟩

end FPPLattice
