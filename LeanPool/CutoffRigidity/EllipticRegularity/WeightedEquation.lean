/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Modified for Lean Pool to use the interior regularity theorem in Tau Ceti.

module

public import LeanPool.CutoffRigidity.EllipticRegularity.LocalWeakFormulation
import LeanPool.CutoffRigidity.EllipticRegularity.BallRegularity
import LeanPool.CutoffRigidity.EllipticRegularity.CompactEllipticity
import LeanPool.CutoffRigidity.EllipticRegularity.CoordinateChange
import TauCeti.MeasureTheory.Function.LocalRepresentative

/-! # Smooth representatives for weighted divergence-form equations -/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Topology

namespace CutoffRigidity.Riemann.Diff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

local notation "V" => EuclideanSpace ℝ ι

/-- The weighted weak equation against all compactly supported smooth tests in the domain. -/
@[expose] def WeightedWeakEquation (b : OrthonormalBasis ι ℝ E) (Ω : Set E) (A : ι → ι → E → ℝ)
    (density : E → ℝ) (parameter : ℝ) (forcing u : E → ℝ) (du : ι → E → ℝ) : Prop :=
  ∀ φ, IsTest Ω φ →
    (∑ i, ∑ j, ∫ x, A i j x * du j x * pd (b i) φ x * density x) +
      parameter * ∫ x, u x * φ x * density x =
      ∫ x, forcing x * φ x * density x

private theorem coordinate_equation (b : OrthonormalBasis ι ℝ E) {Ω : Set E} {U : Opens V}
    (hU : b.repr ⁻¹' (U : Set V) ⊆ Ω)
    {A : ι → ι → E → ℝ} {density forcing u : E → ℝ} {du : ι → E → ℝ} {parameter : ℝ}
    (hweak : WeightedWeakEquation b Ω A density parameter forcing u du) :
    CoordinateWeakEquation U (fun y i j => density (b.repr.symm y) * A i j (b.repr.symm y))
      (fun y => parameter * density (b.repr.symm y))
      (fun y => density (b.repr.symm y) * forcing (b.repr.symm y))
      (u ∘ b.repr.symm) (fun i => du i ∘ b.repr.symm) := by
  classical
  intro φ
  let ψ : E → ℝ := (φ : V → ℝ) ∘ b.repr
  have htest : IsTest (b.repr ⁻¹' (U : Set V)) ψ :=
    IsTest.comp_repr b ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩
  have hψ (x : E) (hx : x ∉ b.repr ⁻¹' (U : Set V)) : ψ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (htest.2.2 h))
  have hpd (x : E) (hx : x ∉ b.repr ⁻¹' (U : Set V)) (i : ι) : pd (b i) ψ x = 0 := by
    unfold pd
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (htest.2.2 h)), zero_apply]
  have hprime (i j : ι) :
      ∫ y in (U : Set V), density (b.repr.symm y) * A i j (b.repr.symm y) *
          du j (b.repr.symm y) * pd (EuclideanSpace.basisFun ι ℝ i) φ y =
        ∫ x, A i j x * du j x * pd (b i) ψ x * density x := by
    rw [← (b.measurePreserving_repr.restrict_preimage U.isOpen.measurableSet).integral_comp
      b.repr.toHomeomorph.measurableEmbedding]
    calc
      _ = ∫ x in b.repr ⁻¹' (U : Set V), A i j x * du j x * pd (b i) ψ x * density x := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [LinearIsometryEquiv.symm_apply_apply, ψ]
        rw [pd_comp_repr b φ.contDiff i x]
        ring
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hpd x hx i]
        simp
  have hmass :
      ∫ y in (U : Set V), (parameter * density (b.repr.symm y)) * u (b.repr.symm y) * φ y =
        parameter * ∫ x, u x * ψ x * density x := by
    rw [← integral_const_mul]
    rw [← (b.measurePreserving_repr.restrict_preimage U.isOpen.measurableSet).integral_comp
      b.repr.toHomeomorph.measurableEmbedding]
    calc
      _ = ∫ x in b.repr ⁻¹' (U : Set V), parameter * (u x * ψ x * density x) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [LinearIsometryEquiv.symm_apply_apply, ψ, Function.comp_apply]
        ring
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hψ x hx]
  have hforce :
      ∫ y in (U : Set V), (density (b.repr.symm y) * forcing (b.repr.symm y)) * φ y =
        ∫ x, forcing x * ψ x * density x := by
    rw [← (b.measurePreserving_repr.restrict_preimage U.isOpen.measurableSet).integral_comp
      b.repr.toHomeomorph.measurableEmbedding]
    calc
      _ = ∫ x in b.repr ⁻¹' (U : Set V), forcing x * ψ x * density x := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [LinearIsometryEquiv.symm_apply_apply, ψ, Function.comp_apply]
        ring
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hψ x hx]
  simp only [Function.comp_apply]
  rw [hmass, hforce]
  simp_rw [hprime]
  exact hweak ψ ⟨htest.1, htest.2.1, htest.2.2.trans hU⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weighted_pointwise_ellipticity (b : OrthonormalBasis ι ℝ E) {Ω : Set E}
    {A : ι → ι → E → ℝ} {density : E → ℝ}
    (hA : ∀ x ∈ Ω, ∃ c > 0, ∀ ξ : ι → ℝ,
      c * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A i j x * ξ j * ξ i)
    (hpositive : ∀ x ∈ Ω, 0 < density x)
    (y : V) (hy : y ∈ b.repr.symm ⁻¹' Ω) : ∃ c > 0, ∀ ξ : ι → ℝ,
      c * ∑ i, ξ i ^ 2 ≤
        ∑ i, ∑ j, (density (b.repr.symm y) * A i j (b.repr.symm y)) * ξ j * ξ i := by
  let x := b.repr.symm y
  obtain ⟨c, hc, hquad⟩ := hA x hy
  refine ⟨density x * c, mul_pos (hpositive x hy) hc, fun ξ => ?_⟩
  calc
    _ = density x * (c * ∑ i, ξ i ^ 2) := mul_assoc _ _ _
    _ ≤ density x * ∑ i, ∑ j, A i j x * ξ j * ξ i :=
      mul_le_mul_of_nonneg_left (hquad ξ) (hpositive x hy).le
    _ = _ := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring

/-- Local H¹ weak solutions of a weighted divergence-form elliptic equation with smooth
coefficients, positive smooth density and smooth forcing have a smooth representative. -/
theorem weak_solution_smooth (b : OrthonormalBasis ι ℝ E) {Ω : Set E} (hΩ : IsOpen Ω)
    {A : ι → ι → E → ℝ} (hAs : ∀ i j, ContDiffOn ℝ ∞ (A i j) Ω)
    (hAell : ∀ x ∈ Ω, ∃ c > 0, ∀ ξ : ι → ℝ,
      c * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A i j x * ξ j * ξ i)
    {ϱ : E → ℝ} (hϱ : ContDiffOn ℝ ∞ ϱ Ω) (hϱpos : ∀ x ∈ Ω, 0 < ϱ x) (lam : ℝ)
    {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g Ω) {u : E → ℝ} {u' : ι → E → ℝ}
    (hu : LocH1 b Ω u u') (hweak : WeightedWeakEquation b Ω A ϱ lam g u u') :
    ∃ ū : E → ℝ, ContDiffOn ℝ ∞ ū Ω ∧ u =ᵐ[volume.restrict Ω] ū := by
  classical
  let repr := b.repr
  let Ω' : Set V := repr.symm ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage repr.symm.continuous
  refine TauCeti.exists_contDiffOn_ae_eq_of_locally fun x hx => ?_
  have hx' : repr x ∈ Ω' := by simpa [Ω'] using hx
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ'.mem_nhds hx')
  let U : Opens V := ⟨ball (repr x) r, isOpen_ball⟩
  let K : Set V := closedBall (repr x) r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hUK : (U : Set V) ⊆ K := ball_subset_closedBall
  let W : Opens E := ⟨repr ⁻¹' (U : Set V), U.isOpen.preimage repr.continuous⟩
  have hKΩ : repr ⁻¹' K ⊆ Ω := fun z hz => by simpa [Ω'] using hrΩ hz
  have hW : (W : Set E) ⊆ Ω := (preimage_mono hUK).trans hKΩ
  have hU : (U : Set V) = repr.symm ⁻¹' (W : Set E) := by
    ext y
    simp [W]
  obtain ⟨w, hw, hw'⟩ := hu.exists_sobolev b (U := W)
    (repr.toHomeomorph.isCompact_preimage.2 hK) (preimage_mono hUK) hKΩ
  obtain ⟨v, hv, hv'⟩ := exists_sobolev_repr b hU w hw hw'
  let a : V → Matrix ι ι ℝ := fun y i j => ϱ (repr.symm y) * A i j (repr.symm y)
  have hcoord : ContDiffOn ℝ ∞ repr.symm Ω' :=
    repr.symm.toContinuousLinearEquiv.contDiff.contDiffOn
  have hmaps : MapsTo repr.symm Ω' Ω := mapsTo_preimage repr.symm Ω
  have ha (i j : ι) : ContDiffOn ℝ ∞ (fun y => a y i j) Ω' :=
    (hϱ.comp hcoord hmaps).mul ((hAs i j).comp hcoord hmaps)
  obtain ⟨lower, upper, hell⟩ :=
    uniformlyEllipticOn_of_isCompact (fun i j => (ha i j).continuousOn)
      (weighted_pointwise_ellipticity b hAell hϱpos) hK hrΩ
  have hmass : ContDiffOn ℝ ∞ (fun y => lam * ϱ (repr.symm y)) Ω' :=
    contDiffOn_const.mul (hϱ.comp hcoord hmaps)
  have hforce : ContDiffOn ℝ ∞ (fun y => ϱ (repr.symm y) * g (repr.symm y)) Ω' :=
    (hϱ.comp hcoord hmaps).mul (hg.comp hcoord hmaps)
  obtain ⟨vSmooth, hsmooth, haew⟩ := smooth_of_coordinate_weakEquation hΩ' hK hUK hrΩ
    (hell.mono_set hUK) ha hmass hforce v hv hv' (coordinate_equation b hW hweak)
  refine ⟨W, W.isOpen.mem_nhds (mem_ball_self hr), vSmooth ∘ repr,
    hsmooth.comp repr.toContinuousLinearEquiv.contDiff.contDiffOn
      (mapsTo_preimage repr (U : Set V)), ?_⟩
  have hm := b.measurePreserving_repr.restrict_preimage U.isOpen.measurableSet
  filter_upwards [hm.quasiMeasurePreserving.ae haew] with y hy
  simpa only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply, repr] using hy

end CutoffRigidity.Riemann.Diff
