/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Positivity

/-! # Exponential moments with independence within residue classes -/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace FPPFluctuations.Cells

private theorem amp_exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (Real.exp (∑ i ∈ s, f i)) =
      ∏ i ∈ s, ENNReal.ofReal (Real.exp (f i)) := by
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]

/-- Divide the sum into color classes, then use convexity of the exponential
with the same weight for every class. The within-class moments factor. -/
theorem amp_lintegral_exp_colored {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n b : ℕ} (hb : 0 < b) (color : Fin n → Fin b)
    (f : Fin n → Ω → ℝ) (hf : ∀ i, Measurable (f i))
    (hind : ∀ r : Fin b, iIndepFun (fun i : {i // color i = r} => f i.val) P)
    (hmom : ∀ i, ∫⁻ ω, ENNReal.ofReal (Real.exp ((b : ℝ) * f i ω)) ∂P ≤ 2) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i, f i ω)) ∂P ≤ (2 : ℝ≥0∞) ^ n := by
  classical
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  let g (r : Fin b) (ω : Ω) : ℝ := ∑ i : {i // color i = r}, (b : ℝ) * f i.val ω
  have hg (r : Fin b) : Measurable (fun ω => ENNReal.ofReal (Real.exp (g r ω))) :=
    (Finset.measurable_fun_sum _ fun i _ => (hf i.val).const_mul _).exp.ennreal_ofReal
  have hgm (r : Fin b) : ∫⁻ ω, ENNReal.ofReal (Real.exp (g r ω)) ∂P ≤ (2 : ℝ≥0∞) ^ n := by
    let h (i : {i // color i = r}) (ω : Ω) := ENNReal.ofReal (Real.exp ((b : ℝ) * f i.val ω))
    have hhm : ∀ i, Measurable (h i) := fun i => ((hf i.val).const_mul _).exp.ennreal_ofReal
    have hhi : iIndepFun h P := (hind r).comp
      (fun _ x => ENNReal.ofReal (Real.exp ((b : ℝ) * x)))
      (fun _ => (measurable_id.const_mul _).exp.ennreal_ofReal)
    simp_rw [g, amp_exp_sum]
    change (∫⁻ ω, ∏ i, h i ω ∂P) ≤ _
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hhi hhm]
    calc
      _ ≤ ∏ _i : {i // color i = r}, (2 : ℝ≥0∞) :=
        Finset.prod_le_prod fun i _ => hmom i.val
      _ ≤ _ := by
        rw [Finset.prod_const, Finset.card_univ]
        have hc : Fintype.card {i // color i = r} ≤ n := by
          simpa only [Fintype.card_fin] using (Fintype.card_subtype_le (fun i => color i = r))
        exact pow_le_pow_right₀ (by norm_num) hc
  have hweight : (∑ _r : Fin b, (b : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hb'.ne']
  have hsplit (ω : Ω) : (∑ r : Fin b, (b : ℝ)⁻¹ • g r ω) = ∑ i, f i ω := by
    simp only [g, smul_eq_mul, Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hb'.ne', one_mul]
    exact Fintype.sum_fiberwise color (fun i => f i ω)
  have hjensen (ω : Ω) : Real.exp (∑ i, f i ω) ≤
      (b : ℝ)⁻¹ * ∑ r : Fin b, Real.exp (g r ω) := by
    have h := convexOn_exp.map_sum_le (t := (univ : Finset (Fin b)))
      (w := fun _ => (b : ℝ)⁻¹) (p := fun r => g r ω)
      (fun _ _ => inv_nonneg.mpr hb'.le) hweight (fun _ _ => Set.mem_univ _)
    change _ ≤ ∑ r : Fin b, (b : ℝ)⁻¹ * Real.exp (g r ω) at h
    rwa [hsplit, ← Finset.mul_sum] at h
  calc
    _ ≤ ∫⁻ ω, ∑ r : Fin b, ENNReal.ofReal ((b : ℝ)⁻¹) *
        ENNReal.ofReal (Real.exp (g r ω)) ∂P := by
      apply lintegral_mono
      intro ω
      refine (ENNReal.ofReal_le_ofReal (hjensen ω)).trans_eq ?_
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      exact Finset.sum_congr rfl fun r _ => ENNReal.ofReal_mul (inv_nonneg.mpr hb'.le)
    _ ≤ _ := by
      rw [lintegral_finsetSum _ (fun r _ => (hg r).const_mul _)]
      simp_rw [lintegral_const_mul _ (hg _)]
      refine (Finset.sum_le_sum (fun r _ => mul_le_mul_right (hgm r) _)).trans_eq ?_
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => inv_nonneg.mpr hb'.le),
        hweight, ENNReal.ofReal_one, one_mul]

/-- Summing a product of identical jump weights over all finite vectors of jumps. -/
theorem amp_tsum_jump_prod (n : ℕ) (f : ℤ → ℝ≥0∞) :
    (∑' d : Fin n → ℤ, ∏ i, f (d i)) = (∑' d : ℤ, f d) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) := (Fin.consEquiv fun _ => ℤ)
    rw [← e.tsum_eq, tsum_prod']
    simp only [e, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right]
    exact (pow_succ' _ _).symm

/-- The exponentially penalized transverse jumps have a finite total weight. -/
theorem amp_summable_jump_weight {p : ℝ} (hp : 0 < p) :
    Summable (fun d : ℤ => Real.exp (-p * |(d : ℝ)|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [mul_comm p] using
    (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hp))

end FPPFluctuations.Cells
