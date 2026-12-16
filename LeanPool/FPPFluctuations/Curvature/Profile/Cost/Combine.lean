/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Cost.WindowGood
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.WindowIndex
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Combine the mesh and individual-site tests at one deterministic level. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The window failure is covered by the raw tests and, at large scales, the anchor tests. -/
theorem profileCost_measure_failure (P : Measure (Config 1)) (μ : PtNorm 1)
    {t h s a u ε C z S Cr Cn pr Br Bn : ℝ} (hs : 0 < s) (hz : 1 ≤ z)
    (hε : 0 < ε) (hCr : 0 < Cr) (hCn : 0 < Cn) (hBr : 0 ≤ Br) (hBn : 0 ≤ Bn)
    (hp : pr ≤ C) (h4 : 4 ≤ C) (hC : Cr + max Cr Cn ≤ C)
    (hK : ∀ x y : Vertex 1, profileCostWindow s a x y →
      0 ≤ profileK μ t ((y - x).1 : ℝ) (lineOffset t 0 (y - x)))
    (hraw : P {ω | ∃ x y : Vertex 1, profileCostWindow s a x y ∧
        let l := ((y - x).1 : ℝ)
        let r := lineOffset t 0 (y - x)
        let K := profileK μ t l r
        let err := Cr * (z + Real.log (profileH μ t h s x y)) ^ pr * scaleR μ s t
        (u * l ≤ |r| ∧ profileCostFree μ t ω x y < (1 - ε) * K - err) ∨
        (|r| ≤ u * l ∧
          (err < (stripTime x.1 y.1 ω x y).toReal - (passageTime ω x y : ℝ) ∨
            (s ≤ S ∧ err < |profileCostFree μ t ω x y - K|)))} ≤
        ENNReal.ofReal (Br * Real.exp (-z)))
    (hnear : S < s → P {ω | ∃ x y : Vertex 1, profileCostWindow s a x y ∧
      |lineOffset t 0 (y - x)| ≤ u * ((y - x).1 : ℝ) ∧
      let K := profileK μ t ((y - x).1 : ℝ) (lineOffset t 0 (y - x))
      let err := Cn * (z + Real.log (profileH μ t h s x y)) ^ 4 * scaleR μ s t
      ε * K + err < |profileCostFree μ t ω x y - K|} ≤ ENNReal.ofReal (Bn * Real.exp (-z))) :
    P (profileCostFailure μ t h s a u ε C z) ≤ ENNReal.ofReal ((Br + Bn) * Real.exp (-z)) := by
  let R : Set (Config 1) := {ω | ∃ x y : Vertex 1, profileCostWindow s a x y ∧
        let l := ((y - x).1 : ℝ)
        let r := lineOffset t 0 (y - x)
        let K := profileK μ t l r
        let err := Cr * (z + Real.log (profileH μ t h s x y)) ^ pr * scaleR μ s t
        (u * l ≤ |r| ∧ profileCostFree μ t ω x y < (1 - ε) * K - err) ∨
        (|r| ≤ u * l ∧
          (err < (stripTime x.1 y.1 ω x y).toReal - (passageTime ω x y : ℝ) ∨
            (s ≤ S ∧ err < |profileCostFree μ t ω x y - K|)))}
  let N : Set (Config 1) := {ω | S < s ∧ ∃ x y : Vertex 1, profileCostWindow s a x y ∧
      |lineOffset t 0 (y - x)| ≤ u * ((y - x).1 : ℝ) ∧
      let K := profileK μ t ((y - x).1 : ℝ) (lineOffset t 0 (y - x))
      let err := Cn * (z + Real.log (profileH μ t h s x y)) ^ 4 * scaleR μ s t
      ε * K + err < |profileCostFree μ t ω x y - K|}
  have hN : P N ≤ ENNReal.ofReal (Bn * Real.exp (-z)) := by
    by_cases h : S < s
    · exact (measure_mono (s := N) (fun _ hw => hw.2)).trans (hnear h)
    · have he : N = ∅ := by
        ext ω
        simp only [N, mem_ofPred_eq, h, false_and, mem_empty_iff_false]
      rw [he, measure_empty]
      exact zero_le
  refine (measure_mono (t := R ∪ N) ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hraw hN).trans_eq ?_))
  · rintro ω ⟨x, y, hxy, hfail⟩
    by_contra hb
    let l := ((y - x).1 : ℝ)
    let r := lineOffset t 0 (y - x)
    let K := profileK μ t l r
    let v := z + Real.log (profileH μ t h s x y)
    let q := scaleR μ s t
    let er := Cr * v ^ pr * q
    let en := Cn * v ^ 4 * q
    let e := C * v ^ C * q
    have hq : 0 < q := (FPPLattice.Provider.scaleR_spec μ hs t).1
    have hv : 1 ≤ v := hz.trans
      (le_add_of_nonneg_right (Real.log_nonneg (profileCost_one_le_H μ hs t h x y)))
    have hV : 0 ≤ v ^ C * q := by positivity
    have h1 : er ≤ Cr * (v ^ C * q) := by
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hv hp) hCr.le) hq.le).trans_eq (by ring)
    have h2 : en ≤ Cn * (v ^ C * q) := by
      change Cn * v ^ (4 : ℕ) * q ≤ _
      rw [show v ^ 4 = v ^ (4 : ℝ) by exact (Real.rpow_natCast v 4).symm]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hv h4) hCn.le) hq.le).trans_eq (by ring)
    have hrr : er + er ≤ e := by
      have hh := mul_le_mul_of_nonneg_right ((add_le_add_right (le_max_left Cr Cn) Cr).trans hC) hV
      dsimp only [e]
      nlinarith only [h1, hh]
    have hrn : er + en ≤ e := by
      have hh := mul_le_mul_of_nonneg_right ((add_le_add_right (le_max_right Cr Cn) Cr).trans hC) hV
      dsimp only [e]
      nlinarith only [h1, h2, hh]
    have her : 0 ≤ er := by dsimp [er]; positivity
    have hen : 0 ≤ en := by dsimp [en]; positivity
    have hK₀ : 0 ≤ K := hK x y hxy
    have hεK : 0 ≤ ε * K := mul_nonneg hε.le hK₀
    have hgood (hn : |r| ≤ u * l) :
        (stripTime x.1 y.1 ω x y).toReal - (passageTime ω x y : ℝ) ≤ er ∧
        |profileCostFree μ t ω x y - K| ≤ ε * K + max er en := by
      constructor
      · by_contra! h
        exact hb (Or.inl ⟨x, y, hxy, Or.inr ⟨hn, Or.inl h⟩⟩)
      · by_cases h : s ≤ S
        · have hbnd : |profileCostFree μ t ω x y - K| ≤ er := by
            by_contra! h
            exact hb (Or.inl ⟨x, y, hxy, Or.inr ⟨hn, Or.inr ⟨‹s ≤ S›, h⟩⟩⟩)
          exact hbnd.trans ((le_max_left _ _).trans (le_add_of_nonneg_left hεK))
        · have hbnd : |profileCostFree μ t ω x y - K| ≤ ε * K + en := by
            by_contra! h'
            exact hb (Or.inr ⟨lt_of_not_ge h, x, y, hxy, hn, h'⟩)
          exact hbnd.trans (add_le_add_right (le_max_right _ _) _)
    have hsum : er + max er en ≤ e := by rw [add_max, max_le_iff]; exact ⟨hrr, hrn⟩
    have hmax := le_add_of_nonneg_left (a := max er en) her
    change profileCostFree μ t ω x y < (1 - ε) * K - e ∨
      (|r| ≤ u * l ∧ ((1 + ε) * K + e <
          (stripTime x.1 y.1 ω x y).toReal - tangentLine μ t _ (y - x) ∨
        (1 + ε) * K + e < profileCostFree μ t ω x y)) at hfail
    rcases hfail with hf | ⟨hn, hf | hf⟩
    · by_cases hn : u * l ≤ |r|
      · apply hb
        exact Or.inl ⟨x, y, hxy, Or.inl ⟨hn, by linarith only [hf, hrr, her]⟩⟩
      · have hbnd := (abs_le.mp (hgood (le_of_not_ge hn)).2).1
        linarith only [hf, hbnd, hsum, hmax]
    · obtain ⟨hstrip, hfree⟩ := hgood hn
      have hbnd := (abs_le.mp hfree).2
      have heq : (stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x)
        =
          ((stripTime x.1 y.1 ω x y).toReal - (passageTime ω x y : ℝ)) + profileCostFree μ t ω x y
            := by
        unfold profileCostFree
        ring
      linarith only [hf, hsum, hstrip, hbnd, heq]
    · have hbnd := (abs_le.mp (hgood hn).2).2
      linarith only [hf, hbnd, hsum, hmax]
  · rw [← ENNReal.ofReal_add (mul_nonneg hBr (Real.exp_pos _).le) (mul_nonneg hBn (Real.exp_pos
    _).le),
      add_mul]

end FPPCurvature
