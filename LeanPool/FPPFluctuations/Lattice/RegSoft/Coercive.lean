/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegSoft.Defs
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry

/-!
# Finiteness and minimizers of the soft strip cost

At width at least two all the individual terms are finite. A finite deficit
then provides coercivity in both face coordinates.
-/

public section

open MeasureTheory CurvatureVariance
open scoped NNReal ENNReal

namespace FPPLattice

theorem regSoft_measurable (μ : PtNorm 1) (t b M h q : ℝ) (hq : 0 < q)
    (a a' : ℤ) : Measurable (regSoft μ t b M h q hq a a') :=
  Measurable.iInf fun x => Measurable.iInf fun z =>
    ((regStripCost_measurable μ t b a a' x z).const_mul _).add_const _

theorem regDeficit_measurable (μ : PtNorm 1) (t b a₀ h q : ℝ) (hq : 0 < q)
    (a a' : ℤ) : Measurable (regDeficit μ t b a₀ h q hq a a') := by
  apply Measurable.iSup
  intro x
  apply Measurable.iSup
  intro z
  simp only [sub_eq_add_neg]
  exact measurable_const.max
    (((regStripCost_measurable μ t b a a' x z).const_mul _).neg.const_add _)

theorem regDeficit_nonneg (μ : PtNorm 1) (t b a₀ h q : ℝ) (hq : 0 < q)
    (a a' : ℤ) (ω : Config 1) : 0 ≤ regDeficit μ t b a₀ h q hq a a' ω := by
  let f (x z : ℤ) := max (0 : EReal)
    (((a₀ * |regOffset t h a' z| / q ^ 2 - 2 * a₀ * |regOffset t h a x| / q ^ 2 : ℝ) : EReal) -
      ((q⁻¹ : ℝ) : EReal) * regStripCost μ t b a a' x z ω)
  exact (le_max_left _ _).trans ((le_iSup (f 0) 0).trans (le_iSup (fun x => ⨆ z, f x z) 0))

theorem regStripCost_real_coe (μ : PtNorm 1) (t b : ℝ) {a a' : ℤ}
    (ha : 2 ≤ |a' - a|) (x z : ℤ) (ω : Config 1) :
    ((regStripCost μ t b a a' x z ω).toReal : EReal) = regStripCost μ t b a a' x z ω := by
  rw [regStripCost_eq_coe μ t b ha, EReal.toReal_coe]

theorem regDeficit_le_iff (μ : PtNorm 1) (t b a₀ h q : ℝ) (hq : 0 < q)
    {a a' : ℤ} (ha : 2 ≤ |a' - a|) (ω : Config 1) {v : ℝ} (hv : 0 ≤ v) :
    regDeficit μ t b a₀ h q hq a a' ω ≤ (v : EReal) ↔
      ∀ x z : ℤ, a₀ * |regOffset t h a' z| / q ^ 2 -
        2 * a₀ * |regOffset t h a x| / q ^ 2 - v ≤
          q⁻¹ * (regStripCost μ t b a a' x z ω).toReal := by
  simp only [regDeficit, iSup_le_iff, max_le_iff, ← EReal.coe_zero,
    EReal.coe_le_coe_iff, hv, true_and]
  apply forall_congr' fun x => forall_congr' fun z => ?_
  conv_lhs => rw [← regStripCost_real_coe μ t b ha x z ω, ← EReal.coe_mul,
    ← EReal.coe_sub, EReal.coe_le_coe_iff]
  constructor <;> intro H <;> linarith only [H]

private theorem reg_soft_finite_offset (t h : ℝ) (a : ℤ) (R : ℝ) :
    {x : ℤ | |regOffset t h a x| ≤ R}.Finite := by
  refine (Set.finite_Icc (a := ⌈t * (a : ℝ) + h - R⌉)
    (b := ⌊t * (a : ℝ) + h + R⌋)).subset ?_
  intro x hx
  obtain ⟨hl, hu⟩ := abs_le.mp (show |regOffset t h a x| ≤ R from hx)
  change ⌈t * (a : ℝ) + h - R⌉ ≤ x ∧ x ≤ ⌊t * (a : ℝ) + h + R⌋
  rw [Int.ceil_le, Int.le_floor]
  unfold regOffset at hl hu
  constructor <;> linarith

theorem regSoft_attains_of_deficit_lt_top (μ : PtNorm 1) (t b M a₀ h q : ℝ) (hq : 0 < q)
    {a a' : ℤ} (ha : 2 ≤ |a' - a|) (ω : Config 1) (ha₀ : 0 < a₀)
    (hM : 2 * a₀ < M) (hfin : regDeficit μ t b a₀ h q hq a a' ω < ⊤) :
    let G := regSoft μ t b M h q hq a a' ω
    let Z := (regDeficit μ t b a₀ h q hq a a' ω).toReal
    ⊥ < G ∧ G < ⊤ ∧ 0 ≤ Z ∧ -Z ≤ G.toReal ∧
      ∃ x z : ℤ, G.toReal = q⁻¹ * (regStripCost μ t b a a' x z ω).toReal +
        M * |regOffset t h a x| / q ^ 2 ∧
        (M - 2 * a₀) * |regOffset t h a x| / q ^ 2 ≤ G.toReal + Z := by
  intro G Z
  let D := regDeficit μ t b a₀ h q hq a a' ω
  have hn : 0 ≤ D := regDeficit_nonneg μ t b a₀ h q hq a a' ω
  have hZ : (Z : EReal) = D :=
    EReal.coe_toReal hfin.ne ((EReal.bot_lt_coe (0 : ℝ)).trans_le hn).ne'
  have hZn : 0 ≤ Z := EReal.coe_le_coe_iff.mp (by rw [hZ]; exact hn)
  have hl := (regDeficit_le_iff μ t b a₀ h q hq ha ω hZn).1 hZ.ge
  let f (p : ℤ × ℤ) : ℝ := q⁻¹ * (regStripCost μ t b a a' p.1 p.2 ω).toReal +
    M * |regOffset t h a p.1| / q ^ 2
  have hf (p : ℤ × ℤ) :
      (M - 2 * a₀) / q ^ 2 * |regOffset t h a p.1| +
        a₀ / q ^ 2 * |regOffset t h a' p.2| ≤ f p + Z := by
    have hh := hl p.1 p.2
    dsimp [f]
    convert add_le_add_right hh (M * |regOffset t h a p.1| / q ^ 2 + Z) using 1 <;> ring
  have hpos : 0 < (M - 2 * a₀) / q ^ 2 := div_pos (sub_pos.mpr hM) (sq_pos_of_pos hq)
  have hpos' : 0 < a₀ / q ^ 2 := div_pos ha₀ (sq_pos_of_pos hq)
  let R := f (0, 0) + Z
  let S := {p | f p ≤ f (0, 0)}
  have hS : S.Finite := by
    refine ((reg_soft_finite_offset t h a (R / ((M - 2 * a₀) / q ^ 2))).prod
      (reg_soft_finite_offset t h a' (R / (a₀ / q ^ 2)))).subset ?_
    intro p hp
    have H := (hf p).trans (add_le_add (show f p ≤ f (0, 0) from hp) (le_refl Z))
    refine ⟨(le_div_iff₀ hpos).2 ?_, (le_div_iff₀ hpos').2 ?_⟩
    · rw [mul_comm]
      exact (le_add_of_nonneg_right (mul_nonneg hpos'.le (abs_nonneg _))).trans H
    · rw [mul_comm]
      exact (le_add_of_nonneg_left (mul_nonneg hpos.le (abs_nonneg _))).trans H
  obtain ⟨p, hp, hmin⟩ := Set.exists_min_image S f hS ⟨(0, 0), show f (0, 0) ≤ f (0, 0) from le_rfl⟩
  have hleast (x z : ℤ) : f p ≤ f (x, z) := by
    by_cases hmem : (x, z) ∈ S
    · exact hmin _ hmem
    · exact (show f p ≤ f (0, 0) from hp).trans (le_of_not_ge hmem)
  have hG : G = (f p : EReal) := by
    have heq : G = ⨅ x : ℤ, ⨅ z : ℤ, (f (x, z) : EReal) := by
      unfold G regSoft
      congr 1
      funext x
      congr 1
      funext z
      dsimp only [f]
      rw [EReal.coe_add, EReal.coe_mul, regStripCost_real_coe μ t b ha]
    rw [heq]
    exact le_antisymm ((iInf_le _ p.1).trans (iInf_le _ p.2))
      (le_iInf fun x => le_iInf fun z => EReal.coe_le_coe_iff.mpr (hleast x z))
  have hs := hf p
  have hx := mul_nonneg hpos.le (abs_nonneg (regOffset t h a p.1))
  have hz := mul_nonneg hpos'.le (abs_nonneg (regOffset t h a' p.2))
  refine ⟨hG ▸ EReal.bot_lt_coe _, hG ▸ EReal.coe_lt_top _, hZn, ?_, p.1, p.2, ?_, ?_⟩
  · rw [hG, EReal.toReal_coe]
    linarith only [hs, hx, hz]
  · rw [hG, EReal.toReal_coe]
  · rw [hG, EReal.toReal_coe, ← div_mul_eq_mul_div]
    linarith only [hs, hz]

end FPPLattice

end
