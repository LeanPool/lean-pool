/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Modified for Lean Pool from the weighted equation in the cutoff-rigidity development.

module

public import LeanPool.CutoffRigidity.EllipticRegularity.LocalWeakFormulation
public import TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-! # Interior smoothness from the coordinate weak equation -/

public section

open MeasureTheory Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions InnerProductSpace

namespace CutoffRigidity.Riemann.Diff

variable {ι : Type*} [Fintype ι]

local notation "V" => EuclideanSpace ℝ ι
local notation "e" => EuclideanSpace.basisFun ι ℝ

/-- The weak equation in Euclidean coordinates, with the density already in the coefficients. -/
@[expose] def CoordinateWeakEquation (U : Opens V) (a : V → Matrix ι ι ℝ)
    (c f u : V → ℝ) (du : ι → V → ℝ) : Prop :=
  ∀ φ : 𝓓(U, ℝ),
    (∑ i, ∑ j, ∫ x in (U : Set V), a x i j * du j x * pd (e i) φ x) +
      (∫ x in (U : Set V), c x * u x * φ x) =
      ∫ x in (U : Set V), f x * φ x

private theorem energyForm_eq_coordinate (U : Opens V) (a : V → Matrix ι ι ℝ)
    (c u : V → ℝ) (du : ι → V → ℝ) (w : W1p volume U 2)
    (hvalue : W1p.value w =ᵐ[volume.restrict (U : Set V)] u)
    (hgradient : ∀ i, (fun x => ⟪W1p.gradient w x, e i⟫_ℝ) =ᵐ[volume.restrict (U : Set V)] du i)
    {K : Set V} (hK : IsCompact K) (hUK : (U : Set V) ⊆ K)
    (ha : ∀ i j, ContinuousOn (fun x => a x i j) K) (hc : ContinuousOn c K)
    (φ : 𝓓(U, ℝ)) :
    energyFormH1 a (fun _ => 0) c w (W1p.ofTestFunctionₗ volume U 2 φ) =
      (∑ i, ∑ j, ∫ x in (U : Set V), a x i j * du j x * pd (e i) φ x) +
        ∫ x in (U : Set V), c x * u x * φ x := by
  classical
  let μ := volume.restrict (U : Set V)
  have hu : MemLp u 2 μ := (Lp.memLp (W1p.value w)).ae_eq hvalue
  have hdu (i : ι) : MemLp (du i) 2 μ :=
    ((innerSLFlip ℝ (e i)).comp_memLp (W1p.gradient w)).ae_eq (hgradient i)
  have hp (i : ι) : Continuous (pd (e i) (φ : V → ℝ)) :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hterms (i j : ι) : Integrable (fun x => a x i j * du j x * pd (e i) φ x) μ := by
    have hproduct : MemLp (fun x => a x i j * du j x) 2 μ :=
      ((ha i j).memLp_restrict_of_subset_isCompact hK U.isOpen.measurableSet hUK ⊤).fun_mul (hdu j)
    exact hproduct.integrable_mul
      ((hp i).continuousOn.memLp_restrict_of_subset_isCompact hK U.isOpen.measurableSet hUK 2)
  have hmass : MemLp (fun x => c x * u x) 2 μ :=
    (hc.memLp_restrict_of_subset_isCompact hK U.isOpen.measurableSet hUK ⊤).fun_mul hu
  have htest : MemLp (φ : V → ℝ) 2 μ :=
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict (U : Set V)
  have hm : Integrable (fun x => c x * u x * φ x) μ :=
    hmass.integrable_mul htest
  rw [energyFormH1_def]
  calc
    _ = ∫ x in (U : Set V), (∑ i, ∑ j, a x i j * du j x * pd (e i) φ x) + c x * u x * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [hvalue, ae_all_iff.mpr hgradient,
        W1p.value_ofTestFunctionₗ_ae (p := 2) (mu := volume) φ,
        gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hux hdx hφx hgradφ
      have hpd (i : ι) : (_root_.gradient (φ : V → ℝ) x) i = pd (e i) φ x := by
        rw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left]
        rfl
      simp only [energyIntegrand_apply, jetField_apply, W1p.gradient_ofTestFunctionₗ,
        driftForm_apply, inner_zero_left, zero_mul, add_zero, massForm_apply, hux, hφx, hgradφ,
        matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hpd i, ← EuclideanSpace.inner_basisFun_real, hdx j]
      ring
    _ = _ := by
      rw [integral_add (integrable_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => hterms i j) hm]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterms i j]
      simp only [integral_finsetSum _ fun j _ => hterms _ j]
      rfl

/-- Extend the weak equation against smooth tests to all zero-boundary Sobolev tests. -/
theorem energyForm_eq_of_coordinateWeakEquation {Ω K : Set V} {U : Opens V}
    (hK : IsCompact K) (hUK : (U : Set V) ⊆ K) (hKΩ : K ⊆ Ω)
    {a : V → Matrix ι ι ℝ} {c f u : V → ℝ} {du : ι → V → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω) (hc : ContDiffOn ℝ ∞ c Ω)
    (hfLp : MemLp f 2 (volume.restrict (U : Set V)))
    (w : W1p volume U 2) (hvalue : W1p.value w =ᵐ[volume.restrict (U : Set V)] u)
    (hgradient : ∀ i, (fun x => ⟪W1p.gradient w x, e i⟫_ℝ) =ᵐ[volume.restrict (U : Set V)] du i)
    (hweak : CoordinateWeakEquation U a c f u du) (v : W1p0 volume U 2) :
    energyFormH1 a (fun _ => 0) c w (v : W1p volume U 2) =
      ∫ x in (U : Set V), f x * W1p.value (v : W1p volume U 2) x := by
  classical
  have haK (i j : ι) : ContinuousOn (fun x => a x i j) K := ((ha i j).mono hKΩ).continuousOn
  have hcK : ContinuousOn c K := (hc.mono hKΩ).continuousOn
  have hmatrix : ContinuousOn a K :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 (haK i)
  let coefficient : V → ((ℝ × V) →L[ℝ] (ℝ × V) →L[ℝ] ℝ) :=
    fun x => energyIntegrand (a x) 0 (c x)
  have hcontinuous : ContinuousOn coefficient K :=
    hmatrix.energyIntegrand (b := fun _ => (0 : V)) continuousOn_const hcK
  have hcoeff : MemLp coefficient ⊤ (volume.restrict (U : Set V)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact (μ := (volume : Measure V))
      (f := coefficient) hcontinuous hK U.isOpen.measurableSet hUK ⊤
  have hforce (v : W1p volume U 2) :
      ∫ x in (U : Set V), (hfLp.toLp f) x * W1p.value v x =
        ∫ x in (U : Set V), f x * W1p.value v x :=
    integral_congr_ae (hfLp.coeFn_toLp.mono fun _ hx => congrArg (· * _) hx)
  refine ((forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff (hfLp.toLp f) w).2
    (fun φ => ?_) v).trans (hforce v)
  rw [energyForm_eq_coordinate U a c u du w hvalue hgradient hK hUK haK hcK φ, hweak φ]
  exact integral_congr_ae (hfLp.coeFn_toLp.mono fun _ hx => congrArg (· * _) hx.symm)

/-- Use Tau Ceti's interior theorem on an open set contained in a compact subset of the
coefficient domain. The input uses smooth tests and componentwise gradient data. -/
theorem smooth_of_coordinate_weakEquation [DecidableEq ι] {Ω K : Set V} {U : Opens V}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hUK : (U : Set V) ⊆ K) (hKΩ : K ⊆ Ω)
    {a : V → Matrix ι ι ℝ} {c f u : V → ℝ} {du : ι → V → ℝ} {lower upper : ℝ}
    (hell : UniformlyEllipticOn (U : Set V) a lower upper)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω)
    (hc : ContDiffOn ℝ ∞ c Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (w : W1p volume U 2) (hvalue : W1p.value w =ᵐ[volume.restrict (U : Set V)] u)
    (hgradient : ∀ i, (fun x => ⟪W1p.gradient w x, e i⟫_ℝ) =ᵐ[volume.restrict (U : Set V)] du i)
    (hweak : CoordinateWeakEquation U a c f u du) :
    ∃ g : V → ℝ, ContDiffOn ℝ ∞ g U ∧ u =ᵐ[volume.restrict (U : Set V)] g := by
  classical
  have hfLp : MemLp f 2 (volume.restrict (U : Set V)) :=
    (hf.continuousOn.mono hKΩ).memLp_restrict_of_subset_isCompact hK U.isOpen.measurableSet hUK 2
  have henergy :=
    energyForm_eq_of_coordinateWeakEquation hK hUK hKΩ ha hc hfLp w hvalue hgradient hweak
  obtain ⟨g, hg, hwg⟩ := hell.exists_contDiffOn_ae_eq_of_contDiffOn
    (fun i j => (ha i j).mono (hUK.trans hKΩ)) contDiffOn_const (hc.mono (hUK.trans hKΩ))
    (fun x hx => ⟨U, hx, fun k =>
      Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (p := 2) k hΩ
        (hf.of_le (by simp)) hK hUK hKΩ⟩) henergy
  exact ⟨g, hg, hvalue.symm.trans hwg⟩

end CutoffRigidity.Riemann.Diff
