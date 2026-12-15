/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Curvature.Profile.Rough.Crossings
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.WalksAPI
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scale selection and prefix replacement in the cost window of pl:2586–2590. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

theorem rough_select_scale (μ : PtNorm 1) (t w D : ℝ) (hw : 1 ≤ w) (hD : 2 ≤ D)
    (h₂ : scaleW μ 2 t ≤ D)
    (hR : ∀ r s : ℝ, 1 ≤ r → r ≤ s → scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t)
    (hR0 : ∀ s : ℝ, 1 ≤ s → 0 ≤ scaleR μ s t)
    (N : ℕ) (hN : 2 ≤ N) (hWN : w ≤ scaleW μ N t) :
    ∃ s : ℕ, 2 ≤ s ∧ s ≤ N ∧ w ≤ scaleW μ s t ∧ scaleW μ s t ≤ D * w := by
  let prop (s : ℕ) := 2 ≤ s ∧ w ≤ scaleW μ s t
  have hex : ∃ s, prop s := ⟨N, hN, hWN⟩
  let s := Nat.find hex
  have hs : prop s := Nat.find_spec hex
  have hsN : s ≤ N := Nat.find_min' hex ⟨hN, hWN⟩
  refine ⟨s, hs.1, hsN, hs.2, ?_⟩
  by_cases hs₂ : s = 2
  · rw [hs₂, Nat.cast_ofNat]
    exact h₂.trans (le_mul_of_one_le_right (by linarith only [hD]) hw)
  let r := s - 1
  have hr₂ : 2 ≤ r := by have := hs.1; omega
  have hrs : r < s := by omega
  have hrW : scaleW μ r t < w := by
    apply lt_of_not_ge
    intro h
    exact Nat.find_min hex hrs ⟨hr₂, h⟩
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hsr : (r : ℝ) ≤ s := by exact_mod_cast hrs.le
  have hratio : (s : ℝ) / r ≤ 2 := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hr)).mpr
    exact_mod_cast (show s ≤ 2 * r by omega)
  have hR' := hR r s hr hsr
  have hsW : scaleW μ s t ≤ ((s : ℝ) / r) * scaleW μ r t := by
    unfold scaleW
    refine (pow_le_pow_left₀ (hR0 s (hr.trans hsr)) hR' 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hwR : 0 ≤ scaleW μ r t := sq_nonneg _
  exact hsW.trans ((mul_le_mul hratio hrW.le hwR (by norm_num)).trans
    (mul_le_mul_of_nonneg_right hD (zero_le_one.trans hw)))

theorem rough_scaleU_le (μ : PtNorm 1) (s t C ξ : ℝ) (hs : 1 ≤ s)
    (hR0 : 0 ≤ scaleR μ s t) (hR : scaleR μ s t ≤ C * s ^ (1 / 2 - ξ)) :
    scaleU μ s t ≤ C ^ 2 * s ^ (-(2 * ξ)) := by
  have hs0 := zero_lt_one.trans_le hs
  unfold scaleU
  refine div_le_div_of_nonneg_right (pow_le_pow_left₀ hR0 hR 2) hs0.le |>.trans_eq ?_
  rw [mul_pow, mul_div_assoc, ← Real.rpow_mul_natCast hs0.le, Nat.cast_ofNat,
    ← Real.rpow_sub_one hs0.ne']
  congr 2
  ring

theorem rough_large_slope_scale (μ : PtNorm 1) (s t u C ξ v : ℝ)
    (hs : 1 ≤ s) (hu : 0 < u) (hC : 0 < C) (hξ : 0 < ξ) (hv : 1 ≤ v)
    (hR0 : 0 ≤ scaleR μ s t) (hR : scaleR μ s t ≤ C * s ^ (1 / 2 - ξ))
    (hlarge : u < 2 * (v + 1) * scaleU μ s t) :
    scaleR μ s t ≤ C * (4 * C ^ 2 / u) ^ (1 / (2 * ξ)) * v ^ (1 / (2 * ξ)) := by
  have hs0 := zero_lt_one.trans_le hs
  have hv0 := zero_lt_one.trans_le hv
  have h₂ξ : 0 < 2 * ξ := by positivity
  have hU := rough_scaleU_le μ s t C ξ hs hR0 hR
  have h₁ : u ≤ (4 * v * C ^ 2) / s ^ (2 * ξ) := by
    calc
      _ ≤ 2 * (v + 1) * scaleU μ s t := hlarge.le
      _ ≤ (4 * v) * (C ^ 2 * s ^ (-(2 * ξ))) :=
        mul_le_mul (by linarith only [hv]) hU
          (div_nonneg (sq_nonneg _) hs0.le) (by positivity)
      _ = _ := by rw [Real.rpow_neg hs0.le, div_eq_mul_inv]; ring
  have hs' : s ^ (2 * ξ) ≤ (4 * C ^ 2 / u) * v := by
    have hh := (le_div_iff₀ (Real.rpow_pos_of_pos hs0 _)).mp h₁
    rw [show 4 * C ^ 2 / u * v = (4 * v * C ^ 2) / u by ring]
    exact (le_div_iff₀ hu).mpr (by simpa only [mul_comm] using hh)
  have ht := Real.rpow_le_rpow (Real.rpow_nonneg hs0.le _) hs'
    (one_div_nonneg.mpr h₂ξ.le)
  rw [← Real.rpow_mul hs0.le, mul_one_div_cancel h₂ξ.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) hv0.le] at ht
  have hpow : s ^ (1 / 2 - ξ) ≤ s := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hs (show 1 / 2 - ξ ≤ 1 by linarith only [hξ])
  have hQ : scaleR μ s t ≤ C * s := hR.trans (mul_le_mul_of_nonneg_left hpow hC.le)
  exact hQ.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ht hC.le)

theorem rough_lineOffset_vtx (t : ℝ) (i j : ℤ) :
    lineOffset t i (vtx 0 j) = (j : ℝ) - i := by
  change (j : ℝ) - i - t * (↑(0 : ℤ) : ℝ) = _
  rw [Int.cast_zero, mul_zero, sub_zero]

theorem rough_lineOffset_shift (t : ℝ) (i : ℤ) (z : Vertex 1) :
    lineOffset t i (z + vtx 0 i) = lineOffset t 0 z := by
  change (↑(z.2 0 + i) : ℝ) - i - t * (↑(z.1 + 0) : ℝ) = _
  simp only [Int.cast_add, add_zero, add_sub_cancel_right, lineOffset, sub_zero]

/-- On the cost event, the two types of reduced costs are bounded uniformly over
starts and hits whose offsets are at most `(v + 1) W_s`. -/
theorem rough_window_controls (μ : PtNorm 1) (t h : ℝ) (s : ℕ) (hs : 2 ≤ s)
    (u C D p Z v : ℝ) (hC : 0 < C) (hD : 0 < D) (hp : 0 ≤ p) (hZ₁ : 1 ≤ Z) (hZv : Z ≤ v)
    (hsm : 2 * (v + 1) * scaleU μ s t ≤ u)
    (hQ : 0 ≤ scaleR μ s t)
    (hK : ∀ y : ℝ, 0 ≤ profileK μ t s y ∧
      profileK μ t s y ≤ D * (1 + |y| / scaleW μ s t) ^ p * scaleR μ s t)
    (ω : Config 1)
    (hcost : ∀ x y : Vertex 1, (0 : ℝ) ≤ x.1 → (y.1 : ℝ) ≤ 0 + 8 * s →
      (s : ℝ) ≤ ((y.1 - x.1 : ℤ) : ℝ) → ((y.1 - x.1 : ℤ) : ℝ) ≤ 4 * (s : ℝ) →
      (1 - 1 / 2) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) -
          C * (Z + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ≤
        (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ∧
      (|lineOffset t 0 (y - x)| ≤ u * ((y.1 - x.1 : ℤ) : ℝ) →
        (stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
          (1 + 1 / 2) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
            C * (Z + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ∧
        (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
          (1 + 1 / 2) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
            C * (Z + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t)) :
    ∀ x y : Vertex 1, x.1 = 0 → y.1 = s →
      |lineOffset t h x| ≤ (v + 1) * scaleW μ s t →
      |lineOffset t h y| ≤ (v + 1) * scaleW μ s t →
      -(C * 7 ^ C * v ^ C * scaleR μ s t) ≤
        (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ∧
      (stripTime 0 s ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
        (3 / 2) * (D * 5 ^ p * v ^ p * scaleR μ s t) + C * 7 ^ C * v ^ C * scaleR μ s t := by
  intro x y hx hy hoX hoY
  have hv := hZ₁.trans hZv
  have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hW := scaleW_pos μ hs' t
  have hoff : |lineOffset t 0 (y - x)| ≤ 2 * (v + 1) * scaleW μ s t := by
    rw [← lineOffset_sub t h]
    exact (abs_sub _ _).trans (by linarith only [hoX, hoY])
  have hr : |lineOffset t 0 (y - x)| / scaleW μ s t ≤ 2 * (v + 1) :=
    (div_le_iff₀ hW).mpr hoff
  have hH₁ : 1 ≤ profileH μ t h s x y := by
    unfold profileH
    linarith only [div_nonneg (add_nonneg (abs_nonneg (lineOffset t h x))
      (abs_nonneg (lineOffset t h y))) hW.le]
  have hH₂ : profileH μ t h s x y ≤ 6 * v := by
    unfold profileH
    have hh : (|lineOffset t h x| + |lineOffset t h y|) / scaleW μ s t ≤ 2 * (v + 1) :=
      (div_le_iff₀ hW).mpr (by linarith only [hoX, hoY])
    linarith only [hh, hv]
  have hlog : Real.log (profileH μ t h s x y) ≤ 6 * v :=
    (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hH₁)).trans (by linarith only [hH₂])
  have hpowC : (Z + Real.log (profileH μ t h s x y)) ^ C ≤ 7 ^ C * v ^ C := by
    rw [← Real.mul_rpow (by norm_num) (zero_le_one.trans hv)]
    exact Real.rpow_le_rpow (add_nonneg (zero_le_one.trans hZ₁) (Real.log_nonneg hH₁))
      (by linarith only [hZv, hlog]) hC.le
  have herr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowC hC.le) hQ
  rw [← mul_assoc] at herr
  have hpowK : (1 + |lineOffset t 0 (y - x)| / scaleW μ s t) ^ p ≤ 5 ^ p * v ^ p := by
    rw [← Real.mul_rpow (by norm_num) (zero_le_one.trans hv)]
    exact Real.rpow_le_rpow (by positivity) (by linarith only [hv, hr]) hp
  have hku := (hK (lineOffset t 0 (y - x))).2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowK hD.le) hQ)
  rw [← mul_assoc] at hku
  have hsl : |lineOffset t 0 (y - x)| ≤ u * s := by
    apply hoff.trans
    have heq : scaleW μ s t = scaleU μ s t * s := by
      unfold scaleW scaleU
      field_simp
    rw [heq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsm hs'.le
  have hl : ((y.1 - x.1 : ℤ) : ℝ) = s := by rw [hx, hy, sub_zero, Int.cast_natCast]
  have hcost' := hcost x y (by rw [hx, Int.cast_zero]) (by rw [hy, Int.cast_natCast]; linarith only
  [hs'])
    hl.ge (hl.trans_le (by linarith only [hs']))
  rw [hl, hx, hy] at hcost'
  have hu₁ := (hcost'.2 hsl).1
  have hkl := (hK (lineOffset t 0 (y - x))).1
  constructor
  · linarith only [hcost'.1, herr, hkl]
  · linarith only [hu₁, herr, hku]

/-- Apply the cost-window bounds to the first hit of the old minimizing walk. -/
theorem rough_splice_of_window (μ : PtNorm 1) (t : ℝ) (N s : ℕ) (hs : 2 ≤ s) (hsN : s ≤ N)
    (i j k : ℤ) (ω : Config 1) (A B : ℝ)
    (hbot : ⊥ < regFlat μ t (deriv (slopeCost μ) t) 0 N i ω)
    (htop : regFlat μ t (deriv (slopeCost μ) t) 0 N i ω < ⊤)
    (π : (latticeGraph 1).Walk (vtx 0 j) (vtx N k)) (hπ : IsStripWalk 0 N π)
    (hmin : reducedCost μ t (deriv (slopeCost μ) t) ω π =
      (regFlat μ t (deriv (slopeCost μ) t) 0 N j ω).toReal)
    (hgeo : ∀ a b : ℤ, a + 2 ≤ b → ∀ u v : Vertex 1, InStrip a b u → InStrip a b v →
      ∃ p : (latticeGraph 1).Walk u v, IsStripWalk a b p ∧ p.IsPath ∧
        (walkCost ω p : ℝ≥0∞) = stripTime a b ω u v)
    (hlo : ∀ z ∈ π.support, z.1 = s → -A ≤
      (passageTime ω (vtx 0 j) z : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (z - vtx 0 j))
    (hhi : ∀ z ∈ π.support, z.1 = s →
      (stripTime 0 s ω (vtx 0 i) z).toReal - tangentLine μ t (deriv (slopeCost μ) t) (z - vtx 0 i) ≤
      B) :
    (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal -
      (regFlat μ t (deriv (slopeCost μ) t) 0 N j ω).toReal ≤ B + A := by
  have hstart : (vtx 0 j).1 ≤ (s : ℤ) := by change (0 : ℤ) ≤ s; omega
  have hend : (s : ℤ) ≤ (vtx N k).1 := by change (s : ℤ) ≤ N; exact_mod_cast hsN
  let l := firstHitIndex π s
  let z := π.getVert l
  have hz : z.1 = s := (firstHitIndex_spec π s hstart hend).2.1
  have hmem : z ∈ π.support := π.getVert_mem_support l
  obtain ⟨ρ, hρ, _, hρc⟩ := hgeo 0 s (by omega) (vtx 0 i) z
    ⟨le_rfl, (by omega : (0 : ℤ) ≤ s)⟩ (by rw [InStrip, hz]; omega)
  have hpre : IsStripWalk 0 N ρ := fun d hd =>
    stripEdgeSet_mono le_rfl (by exact_mod_cast hsN) (hρ d hd)
  have hsp := rough_regFlat_splice μ t (deriv (slopeCost μ) t) N (hs.trans hsN)
    i j k ω hbot htop π hπ hmin l ρ hpre
  have hold := hlo z hmem hz
  have hnew := hhi z hmem hz
  have hfree := CurvatureVariance.Infra.FPP.passageTime_le_walkCost ω (π.take l)
  have hfree' : (passageTime ω (vtx 0 j) z : ℝ) ≤ (walkCost ω (π.take l) : ℝ) := by exact_mod_cast
  hfree
  have hρ' := congrArg ENNReal.toReal hρc
  simp only [ENNReal.coe_toReal] at hρ'
  rw [reducedCost, reducedCost, hρ'] at hsp
  linarith only [hsp, hold, hnew, hfree']

end FPPCurvature
