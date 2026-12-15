/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Modified for Lean Pool to transport the cutoff-rigidity weak equation into Tau Ceti coordinates.

module

public import LeanPool.CutoffRigidity.EllipticRegularity.LocalWeakFormulation
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

/-! # Orthonormal coordinates for local weak formulations -/

public section

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff InnerProductSpace

namespace CutoffRigidity.Riemann.Diff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

local notation "V" => EuclideanSpace ℝ ι
local notation "e" => EuclideanSpace.basisFun ι ℝ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The pullback of a test function by an orthonormal coordinate map is a test function. -/
theorem IsTest.comp_repr (b : OrthonormalBasis ι ℝ E) {U : Set V} {φ : V → ℝ}
    (hφ : IsTest U φ) : IsTest (b.repr ⁻¹' U) (φ ∘ b.repr) := by
  refine ⟨hφ.1.comp b.repr.toContinuousLinearEquiv.contDiff,
    hφ.2.1.comp_homeomorph b.repr.toHomeomorph, ?_⟩
  exact (tsupport_comp_subset_preimage φ b.repr.continuous).trans (preimage_mono hφ.2.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The coordinate map transports the directional derivative along the i-th basis vector. -/
theorem pd_comp_repr (b : OrthonormalBasis ι ℝ E) {φ : V → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (i : ι) (x : E) :
    pd (b i) (φ ∘ b.repr) x = pd (e i) φ (b.repr x) := by
  classical
  have h := (b.repr : E →L[ℝ] V).hasFDerivAt (x := x)
  have hcomp := ((hφ.differentiable (by simp) (b.repr x)).hasFDerivAt.comp x h).fderiv
  rw [pd, hcomp, ContinuousLinearMap.comp_apply]
  change fderiv ℝ φ (b.repr x) (b.repr (b i)) = _
  rw [b.repr_self, EuclideanSpace.basisFun_apply]
  rfl

/-- A local Sobolev object with coordinate derivatives transports to the model Euclidean space. -/
theorem exists_sobolev_repr (b : OrthonormalBasis ι ℝ E) {W : Opens E} {U : Opens V}
    (hU : (U : Set V) = b.repr.symm ⁻¹' (W : Set E))
    {u : E → ℝ} {du : ι → E → ℝ} (w : W1p volume W 2)
    (hw : W1p.value w =ᵐ[volume.restrict (W : Set E)] u)
    (hw' : ∀ i, (fun x => ⟪W1p.gradient w x, b i⟫_ℝ) =ᵐ[volume.restrict (W : Set E)] du i) :
    ∃ v : W1p volume U 2, W1p.value v =ᵐ[volume.restrict (U : Set V)] u ∘ b.repr.symm ∧
      ∀ i, (fun y => ⟪W1p.gradient v y, e i⟫_ℝ) =ᵐ[volume.restrict (U : Set V)]
        du i ∘ b.repr.symm := by
  classical
  let repr := b.repr
  let iso := repr.symm.toAffineIsometryEquiv
  have hm := b.measurePreserving_repr_symm.restrict_preimage W.isOpen.measurableSet
  rw [← hU] at hm
  let v := W1p.compAffineIsometryEquivL iso hU w
  refine ⟨v, (W1p.value_compAffineIsometryEquivL_ae iso hU w).trans ?_, fun i => ?_⟩
  · exact hm.quasiMeasurePreserving.ae hw
  · have hp := W1p.gradient_compAffineIsometryEquivL_ae iso hU w
    filter_upwards [hp, hm.quasiMeasurePreserving.ae (hw' i)] with y hgrad hcoord
    change ⟪W1p.gradient v y, e i⟫_ℝ = du i (repr.symm y)
    rw [hgrad, LinearIsometryEquiv.toAffineIsometryEquiv_linearIsometryEquiv,
      LinearIsometryEquiv.symm_symm]
    change ⟪repr (W1p.gradient w (repr.symm y)), e i⟫_ℝ = _
    have hb : repr (b i) = e i := (b.repr_self i).trans (EuclideanSpace.basisFun_apply ι ℝ i).symm
    rw [← hb, repr.inner_map_map]
    exact hcoord

end CutoffRigidity.Riemann.Diff
