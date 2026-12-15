/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.RegSoft.Defs
public import LeanPool.FPPFluctuations.Lattice.RegStop
public import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.RegSoft.Coercive
import LeanPool.FPPFluctuations.Lattice.RegLow.Geometry
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Deficit tail from interval estimates

Translate the left face to column zero and apply the initial or terminal
interval estimate according to traversal order.
-/

public section

open MeasureTheory CurvatureVariance Set
open CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal

namespace FPPLattice

private theorem reg_soft_low_measurable (μ : PtNorm 1) (t b : ℝ) (s : ℕ) (h c d : ℝ)
    (rev : Bool) :
    MeasurableSet (if rev then regLowTerminalFailure μ t b s h c d
      else regLowFailure μ t b s h c d) := by
  let E (rev : Bool) := {ω : Config 1 | ∃ x y : ℤ,
    ((if rev then y else x : ℤ) : ℝ) ∈ Icc h (h + scaleR μ s t ^ 2) ∧
    (passageTime ω (vtx 0 x) (vtx s y) : ℝ) <
      regLinear μ t b (vtx 0 x) (vtx s y) + c * |regTransverse t (vtx 0 x) (vtx s y)| - d}
  have he : (if rev then regLowTerminalFailure μ t b s h c d
      else regLowFailure μ t b s h c d) = E rev := by
    ext ω
    cases rev <;>
      simp only [Bool.false_eq_true, ↓reduceIte, regLowFailure,
        regLowTerminalFailure, E, mem_ofPred_eq] <;>
      constructor
    all_goals
      first
      | rintro ⟨x, y, p, hm, hp⟩
        exact ⟨x, y, hm, (regLow_exists_walkCost_lt_iff ω _ _ _).mp ⟨p, by linarith only [hp]⟩⟩
      | rintro ⟨x, y, hm, hp⟩
        obtain ⟨p, hp⟩ := (regLow_exists_walkCost_lt_iff ω _ _ _).mpr hp
        exact ⟨x, y, p, hm, by linarith only [hp]⟩
  rw [he, show E rev = ⋃ x : ℤ, ⋃ y : ℤ, {ω : Config 1 |
    ((if rev then y else x : ℤ) : ℝ) ∈ Icc h (h + scaleR μ s t ^ 2) ∧
    (passageTime ω (vtx 0 x) (vtx s y) : ℝ) <
      regLinear μ t b (vtx 0 x) (vtx s y) + c * |regTransverse t (vtx 0 x) (vtx s y)| - d} by
      ext ω
      simp only [E, mem_ofPred_eq, mem_iUnion]]
  exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y =>
    (MeasurableSet.const _).inter (measurableSet_lt
      (measurable_passageTime_real _ _) measurable_const)

private theorem reg_soft_low_strip (μ : PtNorm 1) (t b c d H : ℝ) {a a' : ℤ}
    (s : ℕ) (hs : |a' - a| = s) (ha : 2 ≤ |a' - a|) (x z : ℤ) (ω : Config 1)
    (hx : (x : ℝ) ∈ Icc H (H + scaleR μ s t ^ 2))
    (hω : translate (vtx (min a a') 0) ω ∉
      if a ≤ a' then regLowFailure μ t b s H c d else regLowTerminalFailure μ t b s H c d) :
    c * |regOffset t 0 a' z - regOffset t 0 a x| - d ≤
      (regStripCost μ t b a a' x z ω).toReal := by
  rw [regStripCost_eq_coe μ t b ha, EReal.toReal_coe]
  apply le_trans _ (sub_le_sub_right (reg_free_le_strip_real ha x z ω) _)
  have add_zero_vtx (i y l : ℤ) : vtx i y + vtx l 0 = vtx (i + l) y := by
    apply Prod.ext
    · rfl
    · funext j
      exact add_zero _
  by_cases hab : a ≤ a'
  · have hs' : (s : ℤ) + a = a' := by rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hs; omega
    have Hfree : c * |regTransverse t (vtx 0 x) (vtx s z)| - d ≤
        (passageTime (translate (vtx a 0) ω) (vtx 0 x) (vtx s z) : ℝ) -
          regLinear μ t b (vtx 0 x) (vtx s z) := by
      apply le_of_not_gt
      intro hk
      obtain ⟨p, hp⟩ := (regLow_exists_walkCost_lt_iff _ _ _
        (regLinear μ t b (vtx 0 x) (vtx s z) + c * |regTransverse t (vtx 0 x) (vtx s z)| - d)).mpr
          (by linarith only [hk])
      rw [min_eq_left hab, ite_eq_left hab] at hω
      exact hω ⟨x, z, p, hx, by linarith only [hp]⟩
    rw [passageTime_translate, add_zero_vtx, add_zero_vtx, zero_add, hs',
      regLow_transverse_eq, regLow_linear_eq] at Hfree
    rw [regForwardCharge, ite_eq_left hab, regLinear_vtx]
    have hsR : (s : ℝ) = (a' : ℝ) - a := by exact_mod_cast (show (s : ℤ) = a' - a by omega)
    rw [hsR] at Hfree
    convert Hfree using 2 <;> (try unfold regOffset) <;> ring_nf
  · have hba : a' ≤ a := le_of_not_ge hab
    have hs' : (s : ℤ) + a' = a := by rw [abs_of_nonpos (sub_nonpos.mpr hba)] at hs; omega
    have Hfree : c * |regTransverse t (vtx 0 z) (vtx s x)| - d ≤
        (passageTime (translate (vtx a' 0) ω) (vtx 0 z) (vtx s x) : ℝ) -
          regLinear μ t b (vtx 0 z) (vtx s x) := by
      apply le_of_not_gt
      intro hk
      obtain ⟨p, hp⟩ := (regLow_exists_walkCost_lt_iff _ _ _
        (regLinear μ t b (vtx 0 z) (vtx s x) + c * |regTransverse t (vtx 0 z) (vtx s x)| - d)).mpr
          (by linarith only [hk])
      rw [min_eq_right hba, ite_eq_right hab] at hω
      exact hω ⟨z, x, p, hx, by linarith only [hp]⟩
    rw [passageTime_translate, add_zero_vtx, add_zero_vtx, zero_add, hs',
      regLow_transverse_eq, regLow_linear_eq, passageTime_symm ω (vtx a' z) (vtx a x)] at Hfree
    rw [regForwardCharge, ite_eq_right hab, regLinear_vtx, ← abs_neg (regOffset t 0 a' z - _)]
    have hsR : (s : ℝ) = (a : ℝ) - a' := by exact_mod_cast (show (s : ℤ) = a - a' by omega)
    rw [hsR] at Hfree
    convert Hfree using 2 <;> (try unfold regOffset) <;> ring_nf

private theorem reg_soft_summable_exp_abs {d : ℝ} (hd : 0 < d) :
    Summable fun j : ℤ => Real.exp (-d * |(j : ℝ)|) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa only [Int.cast_neg, Int.cast_natCast, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_comm (-d)] using
      (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hd))

theorem reg_measure_deficit_gt (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) {c₁ c₂ C : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hC : 0 < C)
    (hlow : ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℕ, 1 ≤ s → ∀ h : ℝ,
      ∀ v : ℝ, 1 ≤ v →
        P (regLowFailure μ t (deriv (slopeCost μ) t) s h (c₂ / scaleR μ s t)
          (C * v * scaleR μ s t)) ≤ ENNReal.ofReal (C * Real.exp (-(c₁ * v))) ∧
        P (regLowTerminalFailure μ t (deriv (slopeCost μ) t) s h (c₂ / scaleR μ s t)
          (C * v * scaleR μ s t)) ≤ ENNReal.ofReal (C * Real.exp (-(c₁ * v)))) :
    ∃ a₀ A δ B : ℝ, 0 < a₀ ∧ 0 < A ∧ 0 < δ ∧ 0 < B ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ (s : ℕ) (hs : 2 ≤ s), ∀ h : ℝ, ∀ a a' : ℤ, |a' - a| = s →
        let b := deriv (slopeCost μ) t
        let q := scaleR μ s t
        let hq : 0 < q := (Provider.scaleR_spec μ (by exact_mod_cast (show 0 < s by omega)) t).1
        ∀ n : ℕ, P {ω | ((B + (n : ℝ) : ℝ) : EReal) < regDeficit μ t b a₀ h q hq a a' ω} ≤
          ENNReal.ofReal (A * Real.exp (-δ * n)) := by
  let ε := c₂ / (2 * C)
  have hε : 0 < ε := by dsimp [ε]; positivity
  let g (j : ℤ) := Real.exp (-(c₁ * ε) * |(j : ℝ)|)
  have hg := reg_soft_summable_exp_abs (mul_pos hc₁ hε)
  have hsum : 0 ≤ ∑' j, g j := tsum_nonneg fun j => (Real.exp_pos _).le
  let A := C * (1 + ∑' j, g j)
  refine ⟨c₂, A, c₁ / C, C + C * ε, hc₂, ?_, by positivity, add_pos_of_pos_of_nonneg hC (by
    positivity), ?_⟩
  · dsimp [A]
    positivity
  intro t ht s hs h a a' hdist b q hq n
  let W := q ^ 2
  have hW : 0 < W := sq_pos_of_pos hq
  have hwidth : 2 ≤ |a' - a| := by rw [hdist]; exact_mod_cast hs
  let v : ℝ := 1 + (n : ℝ) / C
  have hv : 1 ≤ v := le_add_of_nonneg_right (by positivity)
  let H (j : ℤ) := t * (a : ℝ) + h + (j : ℝ) * W
  let u (j : ℤ) := v + ε * |(j : ℝ)|
  let T (j : ℤ) := if a ≤ a' then
      regLowFailure μ t b s (H j) (c₂ / q) (C * u j * q)
    else regLowTerminalFailure μ t b s (H j) (c₂ / q) (C * u j * q)
  let E (j : ℤ) := translate (vtx (min a a') 0) ⁻¹' T j
  have hm (j : ℤ) : MeasurableSet (T j) := by
    by_cases hab : a ≤ a'
    · simpa only [T, ite_eq_left hab, Bool.false_eq_true, ↓reduceIte] using
        reg_soft_low_measurable μ t b s (H j) (c₂ / q) (C * u j * q) false
    · simpa only [T, ite_eq_right hab, ↓reduceIte] using
        reg_soft_low_measurable μ t b s (H j) (c₂ / q) (C * u j * q) true
  have hE (j : ℤ) : P (E j) ≤ ENNReal.ofReal ((C * Real.exp (-(c₁ * v))) * g j) := by
    rw [show P (E j) = P (T j) from
      (IsIIDWeights.measurePreserving_translate hP _).measure_preimage (hm j).nullMeasurableSet]
    have hu : 1 ≤ u j := hv.trans (le_add_of_nonneg_right (by positivity))
    have hj := hlow t ht s (by omega) (H j) (u j) hu
    have heq : -(c₁ * u j) = -(c₁ * v) + (-(c₁ * ε) * |(j : ℝ)|) := by dsimp [u]; ring
    simp only [heq, Real.exp_add, ← mul_assoc] at hj
    by_cases hab : a ≤ a'
    · simpa only [T, ite_eq_left hab] using hj.1
    · simpa only [T, ite_eq_right hab] using hj.2
  refine (measure_mono (show {ω | _ < regDeficit μ t b c₂ h q hq a a' ω} ⊆ ⋃ j, E j from ?_)).trans
    ((measure_iUnion_le E).trans ((tsum_le_tsum hE).trans ?_))
  · intro ω hω
    by_contra hb
    have hall (j : ℤ) : ω ∉ E j := fun hj => hb (mem_iUnion.mpr ⟨j, hj⟩)
    apply (not_lt_of_ge ((regDeficit_le_iff μ t b c₂ h q hq hwidth ω
      (show 0 ≤ C + C * ε + (n : ℝ) by positivity)).2 ?_)) hω
    intro x z
    let j : ℤ := ⌊regOffset t h a x / W⌋
    have hleft := (le_div_iff₀ hW).mp (Int.floor_le (regOffset t h a x / W))
    change (j : ℝ) * W ≤ _ at hleft
    have hright : regOffset t h a x < ((j : ℝ) + 1) * W :=
      (div_lt_iff₀ hW).mp (Int.lt_floor_add_one (regOffset t h a x / W))
    have hmem : (x : ℝ) ∈ Icc (H j) (H j + W) := by
      dsimp [H]
      unfold regOffset at hleft hright
      constructor <;> nlinarith only [hleft, hright]
    have hidx : |(j : ℝ)| ≤ |regOffset t h a x| / W + 1 := by
      have hh := abs_le.mp (le_refl |regOffset t h a x / W|)
      have him := Int.floor_le (regOffset t h a x / W)
      have hip := Int.lt_floor_add_one (regOffset t h a x / W)
      change (j : ℝ) ≤ _ at him
      change _ < (j : ℝ) + 1 at hip
      rw [abs_div, abs_of_pos hW] at hh
      exact abs_le.mpr ⟨by linarith only [hh.1, hip], by linarith only [hh.2, him]⟩
    have hc := reg_soft_low_strip μ t b (c₂ / q) (C * u j * q) (H j) s hdist
      hwidth x z ω hmem (hall j)
    have hdiff : regOffset t 0 a' z - regOffset t 0 a x =
        regOffset t h a' z - regOffset t h a x := by unfold regOffset; ring
    have htri := abs_sub_abs_le_abs_sub (regOffset t h a' z) (regOffset t h a x)
    have hscaled := mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hq.le)
    rw [hdiff] at hscaled
    have hscaled' : c₂ / W * |regOffset t h a' z - regOffset t h a x| - C * u j ≤
        q⁻¹ * (regStripCost μ t b a a' x z ω).toReal := by
      convert hscaled using 1
      dsimp [W]
      field_simp
    have hsmall : C * ε ≤ c₂ := by dsimp [ε]; field_simp; linarith only [hc₂]
    have hcV : C * v = C + (n : ℝ) := by dsimp [v]; field_simp
    have hi := mul_le_mul_of_nonneg_left hidx (mul_nonneg hC.le hε.le)
    have hj := mul_le_mul_of_nonneg_left htri (div_nonneg hc₂.le hW.le)
    have hk := mul_le_mul_of_nonneg_right hsmall
      (div_nonneg (abs_nonneg (regOffset t h a x)) hW.le)
    dsimp [u] at hscaled'
    change c₂ * |regOffset t h a' z| / W - 2 * c₂ * |regOffset t h a x| / W -
      (C + C * ε + n) ≤ _
    ring_nf at hscaled' hcV hi hj hk ⊢
    linarith only [hscaled', hcV, hi, hj, hk]
  · have hsumm := (show Summable g from hg).mul_left (C * Real.exp (-(c₁ * v)))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by dsimp [g]; positivity) hsumm,
      tsum_mul_left]
    apply ENNReal.ofReal_le_ofReal
    have he : -(c₁ * v) = -c₁ + (-(c₁ / C) * (n : ℝ)) := by dsimp [v]; ring
    rw [he, Real.exp_add]
    have hle : Real.exp (-c₁) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc₁.le)
    dsimp [A]
    calc
      _ = Real.exp (-c₁) * (C * (∑' j, g j) * Real.exp (-(c₁ / C) * n)) := by ring
      _ ≤ C * (∑' j, g j) * Real.exp (-(c₁ / C) * n) :=
        mul_le_of_le_one_left (by positivity) hle
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left zero_le_one

end FPPLattice

end
