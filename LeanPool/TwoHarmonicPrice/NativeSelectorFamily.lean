/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorMixtureEstimate

/-! An explicit positive finite family and its normalized law on the original samples. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped NNReal BoundedContinuousFunction Topology

namespace C201.AppendixB.Selector
open SpeedChange.OneSided

/-- Specifies selector rates, horizontal densities and parameterized mixture weights. -/
structure Blend (ι T : Type*) [Fintype ι] [TopologicalSpace T] where
  /-- Gives the nonnegative selector rate with Haar integral one for each component. -/
  a : ι → C(SelectorCircle, ℝ)
  ha : ∀ i s, 0 ≤ a i s
  ma : ∀ i, (∫ s, a i s ∂selectorHaar) = 1
  /-- Gives the bounded continuous horizontal density of each component. -/
  d : ι → T →ᵇ ℝ
  /-- Gives continuous nonnegative component weights that sum to one at each parameter. -/
  w : Plane → ι → ℝ≥0
  hw : Continuous w
  mw : ∀ p, ∑ i, (w p i : ℝ) = 1
  /-- Gives a common positive lower bound on the horizontal densities. -/
  lo : ℝ
  hl : 0 < lo
  hd : ∀ i y, lo ≤ d i y
  /-- Gives a uniform positive lower bound on the weighted selector rates. -/
  floor : ℝ
  hp : 0 < floor
  cover : ∀ p s, floor ≤ ∑ i, (w p i : ℝ) * a i s

namespace Blend
variable {ι κ T : Type*} [Fintype ι] [TopologicalSpace T] (D : Blend ι T)

/-- Sums the weighted products of selector rates and horizontal densities. -/
def density (κ : Type*) : (ℝ × Plane) × Sample ι κ T →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => blendValue D.a (D.w z.1.2) D.d z.2)
    (by
      unfold blendValue
      apply continuous_finsetSum
      intro i _
      have ha : Continuous (fun z : (ℝ × Plane) × Sample ι κ T => z.2.2.1.1) := by fun_prop
      exact
        (((NNReal.continuous_coe.comp
                  ((continuous_apply i).comp
                    (D.hw.comp (continuous_snd.comp continuous_fst)))).mul
              ((D.a i).continuous.comp ha)).mul
          ((D.d i).continuous.comp (continuous_fst.comp continuous_snd))))
    (∑ i, ‖D.a i‖ * ‖D.d i‖)
    (by
      intro z
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro i _
      have h1 : (D.w z.1.2 i : ℝ) ≤ 1 :=
        (Finset.single_le_sum (f := fun j => (D.w z.1.2 j : ℝ))
              (fun j _ => (D.w z.1.2 j).coe_nonneg) (Finset.mem_univ i)).trans_eq
          (D.mw _)
      rw [norm_mul, norm_mul, Real.norm_eq_abs (D.w z.1.2 i : ℝ),
        abs_of_nonneg (D.w z.1.2 i).coe_nonneg]
      exact
        mul_le_mul
          ((mul_le_of_le_one_left (norm_nonneg _) h1).trans ((D.a i).norm_coe_le_norm _))
          ((D.d i).norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))

theorem density_lower (z : (ℝ × Plane) × Sample ι κ T) : D.floor * D.lo ≤ D.density κ z := by
  refine (mul_le_mul_of_nonneg_right (D.cover z.1.2 z.2.2.1.1) D.hl.le).trans ?_
  rw [Finset.sum_mul]
  exact
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (D.hd i z.2.1)
        (mul_nonneg (D.w z.1.2 i).coe_nonneg (D.ha i z.2.2.1.1))

theorem rate_integrable (i : ι) :
    Integrable (fun s : SelectorState => D.a i s.1) selectorLaw :=
  ((D.a i).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).comp_fst
    _

theorem rate_mass (i : ι) : (∫ s, D.a i s.1 ∂selectorLaw) = 1 := by
  rw [selectorLaw, integral_fun_fst, D.ma]
  simp

variable [MeasurableSpace T] (η : Measure T) [IsProbabilityMeasure η] [Fintype κ]

/-- Gives the product law of the base sample, block Brownian paths and exponential lag. -/
abbrev drawLaw (ι κ : Type*) [Fintype ι] [Fintype κ] {T : Type*} [MeasurableSpace T]
    (η : Measure T) : Measure ((T × BlockNoise ι κ) × ℝ) :=
  (η.prod blockNoiseLaw).prod (expMeasure 1)

instance drawLaw_probability : IsProbabilityMeasure (drawLaw ι κ η) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  unfold drawLaw
  infer_instance

instance operationalLaw_probability :
    IsProbabilityMeasure (selectorOperationalLaw (ι := ι) (κ := κ) η) := by
  unfold selectorOperationalLaw
  infer_instance

variable [BorelSpace T]
theorem draw_integrable (i : ι) : Integrable (fun x => D.d i x.1.1) (drawLaw ι κ η) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  exact (((D.d i).integrable η).comp_fst _).comp_fst _

variable (md : ∀ i, (∫ y, D.d i y ∂η) = 1)

omit [BorelSpace T] in
include md in
theorem draw_mass (i : ι) : (∫ x, D.d i x.1.1 ∂drawLaw ι κ η) = 1 := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  rw [drawLaw, integral_fun_fst (fun z : T × BlockNoise ι κ => D.d i z.1), integral_fun_fst,
    md]
  simp

include md in
theorem density_mass (p : ℝ × Plane) :
    (∫ x, D.density κ (p, x) ∂selectorOperationalLaw η) = 1 := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  let f (x : Sample ι κ T × ℝ) := D.density κ (p, x.1)
  have e :
    (∫ z, f (assemble z) ∂selectorLaw.prod (drawLaw ι κ η)) =
      (∫ x, D.density κ (p, x) ∂selectorOperationalLaw η) := by
    rw [(assemble_preserves selectorLaw η blockNoiseLaw (expMeasure 1)).integral_comp' f]
    unfold f
    rw [integral_fun_fst (fun x => D.density κ (p, x))]
    simp [selectorOperationalLaw]
  rw [← e]
  change
    (∫ z,
        ∑ i,
          (D.w p.2 i : ℝ) * D.a i z.1.1 * D.d i z.2.1.1 ∂selectorLaw.prod (drawLaw ι κ η)) =
      1
  simp_rw [mul_assoc]
  rw [integral_finsetSum _
      (fun i _ =>
        ((D.rate_integrable i).mul_prod (D.draw_integrable (κ := κ) η i)).const_mul _)]
  refine Eq.trans (Finset.sum_congr rfl ?_) (D.mw p.2)
  intro i _
  rw [integral_const_mul,
    integral_prod_mul (fun s : SelectorState => D.a i s.1)
      (fun x : (T × BlockNoise ι κ) × ℝ => D.d i x.1.1),
    D.rate_mass, D.draw_mass η md, one_mul, mul_one]

end Blend
end C201.AppendixB.Selector
