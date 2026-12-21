/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Defs.Fredholm
import Mathlib.MeasureTheory.Integral.Pi

/-! Gaussian exponential moments and the fixed-anchor scattering transform. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open Classical in
/-- The coefficient of an increment in a sampled height. -/
noncomputable def scatterCell {J : Finset ℝ} (x j : J) : ℝ := by
  classical
  exact if 0 < (x : ℝ) * j ∧ |(j : ℝ)| ≤ |(x : ℝ)| then 1 else 0

open Classical in
theorem scatterCell_nonneg {J : Finset ℝ} (x j : J) : 0 ≤ scatterCell x j := by
  unfold scatterCell
  split_ifs <;> norm_num

open Classical in
theorem scatterCell_le_one {J : Finset ℝ} (x j : J) : scatterCell x j ≤ 1 := by
  unfold scatterCell
  split_ifs <;> norm_num

open Classical in
theorem scatterGridBrownian_eq_sum {J : Finset ℝ} (w : J → ℝ) (x : J) :
    gridBrownian J w x = ∑ j : J, scatterCell x j * w j := by
  classical
  unfold gridBrownian
  apply Finset.sum_congr rfl
  intro j _
  unfold scatterCell
  split_ifs <;> simp

open Classical in
/-- A real exponential of a linear form in the independent Gaussian increments. -/
noncomputable def scatterGaussianExp {J : Finset ℝ} (c w : J → ℝ) : ℝ :=
  Real.exp (∑ j : J, c j * w j)

open Classical in
private theorem scatterGaussianExp_eq_prod {J : Finset ℝ} (c w : J → ℝ) :
    scatterGaussianExp c w = ∏ j : J, Real.exp (c j * w j) := by
  classical
  exact Real.exp_sum _ _

open Classical in
theorem integrable_scatterGaussianExp {J : Finset ℝ} (c : J → ℝ) :
    Integrable (scatterGaussianExp c) (gridGaussian J) := by
  unfold gridGaussian
  simp_rw [show scatterGaussianExp c = (fun w => ∏ j : J, Real.exp (c j * w j)) from
    funext (scatterGaussianExp_eq_prod c)]
  exact Integrable.fintype_prod fun j => integrable_exp_mul_gaussianReal (c j)

open Classical in
theorem integral_scatterGaussianExp {J : Finset ℝ} (c : J → ℝ) :
    (∫ w, scatterGaussianExp c w ∂gridGaussian J) =
      Real.exp (∑ j : J, (gridIncrementVariance J j : ℝ) * c j ^ 2 / 2) := by
  simp only [scatterGaussianExp_eq_prod, gridGaussian]
  rw [integral_fintype_prod_eq_prod (fun j (x : ℝ) => Real.exp (c j * x)), Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  change mgf (fun x : ℝ => x) (gaussianReal 0 (gridIncrementVariance J j)) (c j) = _
  rw [mgf_fun_id_gaussianReal]
  simp

open Classical in
/-- The two terminal sites and the embedding of the observed sites. -/
noncomputable def scatterLeft (h : FiniteWedge) : wedgeGrid h :=
  ⟨-wedgeRadius h, by simp [wedgeGrid]⟩

open Classical in
/-- The right endpoint of the grid used for wedge scattering. -/
noncomputable def scatterRight (h : FiniteWedge) : wedgeGrid h :=
  ⟨wedgeRadius h, by simp [wedgeGrid]⟩

open Classical in
/-- A wedge site regarded as a point of the scattering grid. -/
def scatterSite (h : FiniteWedge) (i : h.sites) : wedgeGrid h :=
  ⟨i, by simp [wedgeGrid, i.property]⟩

open Classical in
/-- The hit event on the extended grid at the common anchor. -/
def scatterHit (h : FiniteWedge) (z : ℝ) (w : wedgeGrid h → ℝ) : Prop :=
  ∃ i : h.sites, z + gridBrownian (wedgeGrid h) w (scatterSite h i) ≤ h.height i

open Classical in
/-- The normalized terminal weight before imposing the hit event. -/
noncomputable def scatterWeight (h : FiniteWedge) (lam mu : ℂ) (z : ℝ)
    (w : wedgeGrid h → ℝ) : ℂ :=
  Complex.exp (lam * (↑(z + gridBrownian (wedgeGrid h) w (scatterLeft h)) : ℂ) +
    mu * (↑(z + gridBrownian (wedgeGrid h) w (scatterRight h)) : ℂ) -
    (wedgeRadius h : ℂ) * (lam ^ 2 + mu ^ 2))

open Classical in
theorem scatterTransform_eq_if (h : FiniteWedge) (lam mu : RightHalfPlane) (z : ℝ)
    (w : wedgeGrid h → ℝ) :
    wedgeTransformIntegrand h lam mu z w =
      if scatterHit h z w then scatterWeight h lam mu z w else 0 := by
  classical
  unfold wedgeTransformIntegrand scatterHit scatterWeight scatterLeft scatterRight scatterSite
  dsimp only
  split_ifs <;> rfl

open Classical in
theorem measurable_scatterGridHeight {Ω : Type*} [MeasurableSpace Ω] {J : Finset ℝ}
    {z : Ω → ℝ} {w : Ω → J → ℝ} (hz : Measurable z) (hw : Measurable w) (x : J) :
    Measurable (fun p => z p + gridBrownian J (w p) x) := by
  simp only [scatterGridBrownian_eq_sum]
  exact hz.add (Finset.measurable_sum _ fun j _ =>
    measurable_const.mul ((measurable_pi_apply j).comp hw))

open Classical in
theorem measurable_scatterTransform_of {Ω : Type*} [MeasurableSpace Ω] (h : FiniteWedge)
    {lam mu : Ω → RightHalfPlane} {z : Ω → ℝ} {w : Ω → wedgeGrid h → ℝ}
    (hl : Measurable (fun p => (lam p : ℂ))) (hm : Measurable (fun p => (mu p : ℂ)))
    (hz : Measurable z) (hw : Measurable w) :
    Measurable (fun p => wedgeTransformIntegrand h (lam p) (mu p) (z p) (w p)) := by
  classical
  simp only [scatterTransform_eq_if]
  have hs : MeasurableSet {p | scatterHit h (z p) (w p)} := by
    have he : {p | scatterHit h (z p) (w p)} = ⋃ i : h.sites,
        {p | z p + gridBrownian (wedgeGrid h) (w p) (scatterSite h i) ≤ h.height i} := by
      ext p
      simp only [scatterHit, mem_ofPred_eq, mem_iUnion]
    rw [he]
    exact MeasurableSet.iUnion fun i =>
      measurableSet_le (measurable_scatterGridHeight hz hw (scatterSite h i)) measurable_const
  apply Measurable.piecewise hs _ measurable_const
  unfold scatterWeight
  exact Complex.continuous_exp.measurable.comp
    (((hl.mul (Complex.continuous_ofReal.measurable.comp
      (measurable_scatterGridHeight hz hw (scatterLeft h)))).add
      (hm.mul (Complex.continuous_ofReal.measurable.comp
      (measurable_scatterGridHeight hz hw (scatterRight h))))).sub
      (measurable_const.mul ((hl.pow_const _).add (hm.pow_const _))))

open Classical in
/-- Real coefficients in the modulus of the terminal weight. -/
noncomputable def scatterTerminalCoeff (h : FiniteWedge) (lam mu : ℂ) (j : wedgeGrid h) : ℝ :=
  lam.re * scatterCell (scatterLeft h) j + mu.re * scatterCell (scatterRight h) j

open Classical in
theorem norm_scatterWeight_eq (h : FiniteWedge) (lam mu : ℂ) (z : ℝ)
    (w : wedgeGrid h → ℝ) :
    ‖scatterWeight h lam mu z w‖ =
      Real.exp ((lam.re + mu.re) * z - wedgeRadius h * ((lam ^ 2).re + (mu ^ 2).re) +
        ∑ j : wedgeGrid h, scatterTerminalCoeff h lam mu j * w j) := by
  unfold scatterWeight
  simp only [Complex.norm_exp, Complex.sub_re, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul,
    scatterGridBrownian_eq_sum, scatterTerminalCoeff, add_mul, Finset.sum_add_distrib]
  congr 1
  simp_rw [mul_add, Finset.mul_sum, mul_assoc]
  ring

open Classical in
/-- The fixed-anchor terminal weight is integrable under the finite Gaussian law. -/
theorem integrable_wedgeTransform_section (h : FiniteWedge) (lam mu : RightHalfPlane) (z : ℝ) :
    Integrable (wedgeTransformIntegrand h lam mu z) (gridGaussian (wedgeGrid h)) := by
  classical
  let c := scatterTerminalCoeff h lam mu
  let d := ((lam : ℂ).re + (mu : ℂ).re) * z -
    wedgeRadius h * (((lam : ℂ) ^ 2).re + ((mu : ℂ) ^ 2).re)
  refine ((integrable_scatterGaussianExp c).const_mul (Real.exp d)).mono'
    (measurable_scatterTransform_of h measurable_const measurable_const measurable_const
      measurable_id).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [scatterTransform_eq_if]
  split_ifs
  · rw [norm_scatterWeight_eq, Real.exp_add]
    rfl
  · rw [norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

end KPZDirectedLandscape.KPZFixedPoint
