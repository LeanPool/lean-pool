/-
Copyright (c) 2026 Mingchen Xia, Jian Wang, and Siqi He. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mingchen Xia, Jian Wang, Siqi He
-/

-- Modified for Lean Pool.

module

public import LeanPool.NonpluripolarProducts.Foundations.Analysis.Pending.LocalProductCurrents
public import LeanPool.NonpluripolarProducts.Foundations.Analysis.Pending.CoordinateWedgeAssoc
public import LeanPool.NonpluripolarProducts.Foundations.Analysis.Pending.ClosedProductCurrents
public import LeanPool.NonpluripolarProducts.Foundations.Analysis.DistributionDerivatives
public import LeanPool.NonpluripolarProducts.Foundations.Analysis.FirstPass.LocalPotentialIndependence
public import LeanPool.NonpluripolarProducts.Foundations.Analysis.FirstPass.CoordinateDensityGeometry
public import LeanPool.NonpluripolarProducts.Foundations.Analysis.FirstPass.SmoothPshHessian
public import Mathlib.Geometry.Manifold.PartitionOfUnity
import LeanPool.NonpluripolarProducts.Foundations.Analysis.FirstPass.PshRadialRegularization
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Estimates for compact tests and positive currents -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology Distributions ContDiff Manifold

namespace SGPT.Foundations.Analysis.Pending.LocalBedfordTaylorProducts

open FirstPass FirstPass.MongeAmpere FirstPass.PositiveClasses StronglyPositiveForms
  LocalProductCurrents CoordinateWedgeAssoc ClosedProductCurrents

variable {n : ℕ}

local notation "E" => ComplexModel n

variable {U : Opens (ComplexModel n)} {q : ℕ}

/-- A smooth cutoff taking values in `[0, 1]` and equal to one near a compact set. -/
theorem exists_cutoff_with_bounds {K W : Set E} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x ∈ K, χ =ᶠ[𝓝 x] 1) ∧ tsupport χ ⊆ W ∧
      ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := by
  obtain ⟨f, h0, h1, h01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓘(ℝ, E))
    (n := (⊤ : ℕ∞)) hW.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.mpr hKW)
  refine ⟨f, contMDiff_iff_contDiff.mp f.contMDiff, fun x hx => ?_, fun x hx => ?_, h01⟩
  · exact (eventually_nhdsSet_iff_forall.mp h1) x hx
  · by_contra hxW
    exact (notMem_tsupport_iff_eventuallyEq.mpr ((eventually_nhdsSet_iff_forall.mp h0) x hxW)) hx

/-- A smooth cutoff equal to one near a compact set, supported in an open neighbourhood. -/
theorem exists_cutoff {K W : Set E} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x ∈ K, χ =ᶠ[𝓝 x] 1) ∧ tsupport χ ⊆ W := by
  obtain ⟨χ, hχ, hone, hsupp, -⟩ := exists_cutoff_with_bounds hK hW hKW
  exact ⟨χ, hχ, hone, hsupp⟩

/-- The extension by zero of a locally bounded PSH function on `U` is measurable. -/
theorem measurable_indicator_of_isLocallyBoundedPshOn {u : E → ℝ}
    (hu : IsLocallyBoundedPshOn U u) : Measurable ((U : Set E).indicator u) := by
  apply measurable_of_restrict_of_restrict_compl U.isOpen.measurableSet
  · have husc : UpperSemicontinuous
        ((U : Set E).domRestrict (fun z => (u z : EReal))) :=
      upperSemicontinuousOn_iff_restrict.mpr hu.1.upperSemicontinuousOn
    have hm := husc.measurable
    have e : (U : Set E).domRestrict ((U : Set E).indicator u) =
        fun x => EReal.toReal ((U : Set E).domRestrict (fun z => (u z : EReal)) x) := by
      funext x
      simp
    rw [e]
    exact measurable_ereal_toReal.comp hm
  · have e : (U : Set E)ᶜ.domRestrict ((U : Set E).indicator u) = fun _ => 0 := by
      funext x
      exact Set.indicator_of_notMem x.2 _
    rw [e]
    exact measurable_const

theorem isLocallyBoundedOn_indicator {u : E → ℝ} (hu : IsLocallyBoundedPshOn U u) :
    IsLocallyBoundedOn ((U : Set E).indicator u) U := by
  intro K hK hKU
  obtain ⟨C, -, hC⟩ := hu.exists_compact_abs_bound hK hKU
  exact ⟨C, fun x hx => by rw [Set.indicator_of_mem (hKU hx)]; exact hC x hx⟩

/-- A compact smooth test integrates to zero after a directional derivative. -/
theorem integral_fderiv_testFunction_eq_zero (φ : 𝓓(U, ℝ)) (v : E) :
    ∫ x, fderiv ℝ (φ : E → ℝ) x v = 0 := by
  have hφ := φ.contDiff
  have hφc : Continuous (fun x => fderiv ℝ (φ : E → ℝ) x v) :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hint : Integrable (fun x => fderiv ℝ (φ : E → ℝ) x v) volume :=
    hφc.integrable_of_hasCompactSupport (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v)
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : E => (1 : ℝ)) (g := (φ : E → ℝ)) (v := v)
    (by simp) (by simpa using hint)
    (by simpa using (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport))
    (fun x _ => differentiableAt_const _)
    (fun x _ => (φ.contDiff.differentiable (by simp)).differentiableAt)
  simpa using hibp

/-- `u T` depends only on the values of `u` on `U`. -/
theorem mulBorel_congr {k : ℕ} {T : LocalProductCurrent n U k} (hT : IsPositive T)
    {u w : E → ℝ} (hu : Measurable u) (hub : IsLocallyBoundedOn u U) (hw : Measurable w)
    (hwb : IsLocallyBoundedOn w U) (h : ∀ x ∈ U, u x = w x) : mulBorel T u = mulBorel T w := by
  ext γ φ
  rw [mulBorel_apply hT hu hub, mulBorel_apply hT hw hwb]
  refine integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hT.traceMeasure_compl] with x hx
  have hxU : x ∈ U := by simpa using hx
  rw [h x hxU]

/-- Under uniform domination and pointwise convergence on the test's support, the weighted
coefficient integrals converge. -/
theorem IsPositive.tendsto_weighted_density_integral {T : LocalProductCurrent n U q}
    (hT : IsPositive T) (γ : formSpan n q) (ψ : 𝓓(U, ℝ))
    {K : Set E} (hψK : tsupport ψ ⊆ K) {g : ℕ → E → ℝ} {f : E → ℝ} {M : ℝ}
    (hg : ∀ j, Continuous (g j)) (hbound : ∀ j, ∀ x ∈ K, |g j x| ≤ M)
    (hlim : ∀ x ∈ K, Tendsto (fun j => g j x) atTop (𝓝 (f x))) :
    Tendsto (fun j => ∫ x, ψ x * (g j x * hT.density γ x) ∂hT.traceMeasure) atTop
      (𝓝 (∫ x, ψ x * (f x * hT.density γ x) ∂hT.traceMeasure)) := by
  obtain ⟨C, -, hC⟩ := hT.exists_abs_density_le γ
  have hψ0 : ∀ x, x ∉ K → ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hψK h)
  refine tendsto_integral_of_dominated_convergence (fun x => ‖ψ x * (M * C)‖) (fun j => ?_)
    ?_ (fun j => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · exact ψ.continuous.aestronglyMeasurable.mul
      ((hg j).aestronglyMeasurable.mul (hT.measurable_density γ).aestronglyMeasurable)
  · exact (hT.integrable_mul_of_bounded ψ.continuous ψ.hasCompactSupport ψ.tsupport_subset
      aestronglyMeasurable_const ⟨|M * C|, fun x _ => le_rfl⟩).norm
  · by_cases hx : x ∈ K
    · have h1 : |g j x * hT.density γ x| ≤ M * C := by
        rw [abs_mul]
        exact mul_le_mul (hbound j x hx) (hC x) (abs_nonneg _)
          ((abs_nonneg _).trans (hbound j x hx))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul (ψ x), abs_mul (ψ x)]
      exact mul_le_mul_of_nonneg_left (h1.trans (le_abs_self _)) (abs_nonneg _)
    · simp only [hψ0 x hx, zero_mul, norm_zero, le_rfl]
  · by_cases hx : x ∈ K
    · exact ((hlim x hx).mul_const (hT.density γ x)).const_mul (ψ x)
    · simp only [hψ0 x hx, zero_mul, tendsto_const_nhds]

/-- A current given by top degree density against volume is positive. -/
theorem isPositive_of_topDensity_integral (T : LocalProductCurrent n U n)
    (heval : ∀ (γ : formSpan n n) (φ : 𝓓(U, ℝ)),
      T γ φ = TopDegreeDensity.topDensity (γ : RealForm n (2 * n)) * ∫ x, φ x) :
    IsPositive T := by
  intro ι _ γ φ hγ
  simp only [heval]
  have hint : ∀ i, Integrable (fun x => (φ i : E → ℝ) x) volume := fun i =>
    (φ i).continuous.integrable_of_hasCompactSupport (φ i).hasCompactSupport
  have e : ∑ i, TopDegreeDensity.topDensity (γ i : RealForm n (2 * n)) * ∫ x, φ i x =
      ∫ x, TopDegreeDensity.topDensity (∑ i, φ i x • (γ i : RealForm n (2 * n))) := by
    rw [show (∑ i, TopDegreeDensity.topDensity (γ i : RealForm n (2 * n)) * ∫ x, φ i x) =
        ∑ i, ∫ x, TopDegreeDensity.topDensity (γ i : RealForm n (2 * n)) * φ i x from
      Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm,
      ← integral_finsetSum _ fun i _ => (hint i).const_mul _]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hlin := map_sum (TopDegreeDensity.topDensityLM n)
      (fun i => φ i x • (γ i : RealForm n (2 * n))) Finset.univ
    simp only [map_smul, smul_eq_mul] at hlin
    change _ = TopDegreeDensity.topDensityLM n _
    rw [hlin]
    refine Finset.sum_congr rfl fun i _ => ?_
    change TopDegreeDensity.topDensity _ * _ = φ i x * TopDegreeDensity.topDensity _
    exact mul_comm _ _
  rw [e]
  exact integral_nonneg fun x => TopDegreeDensity.topDensity_nonneg_of_mem_spCone (hγ x)

/-- A semipositive coordinate expansion acts nonnegatively on a strongly positive test form. -/
theorem IsPositive.sum_weighted_wedge_nonneg
    {q : ℕ} {T : LocalProductCurrent n U (q + 1)} (hT : IsPositive T)
    {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    (γ : ι → formSpan n q) (φ : ι → 𝓓(U, ℝ))
    (coeff : α → β → RealForm n 2) (hcoeff : ∀ a b, IsOneOne (coeff a b))
    (weight : α → β → E → ℝ) (test : α → β → 𝓓(U, ℝ) → 𝓓(U, ℝ))
    (htest : ∀ a b ψ x, test a b ψ x = ψ x * weight a b x) (scale : ℝ)
    (hγ : ∀ x, ∑ k, φ k x • (γ k : RealForm n (2 * q)) ∈ spCone q)
    (hsemi : ∀ x, (∃ k, φ k x ≠ 0) →
      IsSemipositiveOneOne (∑ a, ∑ b, (scale * weight a b x) • coeff a b)) :
    0 ≤ ∑ k, ∑ a, ∑ b, scale * T (wedgeLM q (hcoeff a b) (γ k)) (test a b (φ k)) := by
  classical
  let J := ι × α × β
  let γ' : J → formSpan n (q + 1) := fun j => wedgeLM q (hcoeff j.2.1 j.2.2) (γ j.1)
  let φ' : J → 𝓓(U, ℝ) := fun j => scale • test j.2.1 j.2.2 (φ j.1)
  have hpos := hT J γ' φ' (fun x => ?_)
  · have e : ∑ j : J, T (γ' j) (φ' j) = ∑ k, ∑ a, ∑ b, scale *
        T (wedgeLM q (hcoeff a b) (γ k)) (test a b (φ k))
          := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [γ', φ', map_smul, smul_eq_mul]
    rw [← e]
    exact hpos
  · have hsum : ∑ j : J, φ' j x • (γ' j : RealForm n (2 * (q + 1))) =
        coordinateWedge (∑ k, φ k x • (γ k : RealForm n (2 * q)))
          (∑ a, ∑ b, (scale * weight a b x) • coeff a b) := by
      have hL : ∑ j : J, φ' j x • (γ' j : RealForm n (2 * (q + 1))) =
          ∑ k, ∑ a, ∑ b, (φ k x * (scale * weight a b x)) •
            coordinateWedge (γ k : RealForm n (2 * q)) (coeff a b) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [γ', φ', coe_wedgeLM_apply, FunLike.coe_smul, Pi.smul_apply,
          htest, smul_eq_mul]
        congr 1
        ring
      have hR : coordinateWedge (∑ k, φ k x • (γ k : RealForm n (2 * q)))
          (∑ a, ∑ b, (scale * weight a b x) • coeff a b) =
          ∑ a, ∑ b, ∑ k, (φ k x * (scale * weight a b x)) •
            coordinateWedge (γ k : RealForm n (2 * q)) (coeff a b) := by
        rw [← wedgeBilin_apply, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_smul, map_sum, LinearMap.sum_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, LinearMap.smul_apply, wedgeBilin_apply, smul_smul]
        congr 1
        ring
      rw [hL, hR, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
    rw [hsum]
    by_cases hx : ∃ k, φ k x ≠ 0
    · exact wedge_mem_spCone (hγ x) (hsemi x hx)
    · push Not at hx
      simp only [hx, zero_smul, Finset.sum_const_zero]
      rw [← wedgeBilin_apply, map_zero, LinearMap.zero_apply]
      exact (spCone (n := n) (q + 1)).zero_mem

/-- Evaluating a current on a weighted test inserts the weight in its coefficient integral. -/
theorem IsPositive.apply_weighted_test_eq_integral {T : LocalProductCurrent n U q}
    (hT : IsPositive T) (γ : formSpan n q) (ψ : 𝓓(U, ℝ)) {weighted : 𝓓(U, ℝ)}
    {w : E → ℝ} (hweighted : ∀ x, weighted x = ψ x * w x) :
    T γ weighted = ∫ x, ψ x * (w x * hT.density γ x) ∂hT.traceMeasure := by
  rw [hT.apply_eq_integral_density]
  exact integral_congr_ae (Eventually.of_forall fun _ => by
    simp only [hweighted, mul_assoc])

/-- If the three cyclically relabelled sums add to zero, each sum is zero. -/
theorem sum_eq_zero_of_cyclic_sum_eq_zero {ι V : Type*} [Fintype ι]
    [AddCommMonoid V] [Module ℝ V] (F : ι → ι → ι → V)
    (h : (∑ c, ∑ a, ∑ b, F c a b) + (∑ c, ∑ a, ∑ b, F a b c) +
      (∑ c, ∑ a, ∑ b, F b c a) = 0) : ∑ c, ∑ a, ∑ b, F c a b = 0 := by
  have cycle (G : ι → ι → ι → V) :
      (∑ c, ∑ a, ∑ b, G c a b) = ∑ c, ∑ a, ∑ b, G a b c := by
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h₁ := cycle F
  have h₂ := cycle (fun c a b => F a b c)
  rw [← h₂, ← h₁] at h
  have hthree : (3 : ℝ) • (∑ c, ∑ a, ∑ b, F c a b) = 0 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    exact h
  have scaled := congrArg (fun v : V => (1 / 3 : ℝ) • v) hthree
  simpa [smul_smul] using scaled

theorem abs_le_max_of_between {lower upper x a b : ℝ} (hlower : |lower| ≤ a)
    (hupper : |upper| ≤ b) (hlx : lower ≤ x) (hxu : x ≤ upper) :
    |x| ≤ max a b := by
  rw [abs_le] at hlower hupper ⊢
  exact ⟨(neg_le_neg (le_max_left a b)).trans (hlower.1.trans hlx),
    hxu.trans (hupper.2.trans (le_max_right a b))⟩

/-- The four-form identity behind `d (dd^c) = 0`:
`∑_{cyc} (x_c ∧ ℓ + y_c ∧ m) ∧ (x_a ∧ y_b + x_b ∧ y_a) = 0` for one-forms. -/
theorem cyclic_four_identity (xa xb xc ya yb yc l m : RealForm n 1) :
    (coordinateWedge (coordinateWedge xc l + coordinateWedge yc m)
        (coordinateWedge xa yb + coordinateWedge xb ya) : RealForm n ((1 + 1) + (1 + 1))) +
      coordinateWedge (coordinateWedge xa l + coordinateWedge ya m)
        (coordinateWedge xb yc + coordinateWedge xc yb) +
      coordinateWedge (coordinateWedge xb l + coordinateWedge yb m)
        (coordinateWedge xc ya + coordinateWedge xa yc) = 0 := by
  simp only [coordinateWedge_add_left, coordinateWedge_add_right]
  rw [coordinateWedge_two_two_swap13 xa l xc yb, coordinateWedge_two_two_swap13 xb l xc ya,
    coordinateWedge_two_two_swap13 xb l xa yc, coordinateWedge_two_two_swap14 yb m xa yc,
    coordinateWedge_two_two_swap14 ya m xb yc, coordinateWedge_two_two_swap14 yb m xc ya]
  abel

end SGPT.Foundations.Analysis.Pending.LocalBedfordTaylorProducts
