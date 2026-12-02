/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Modified for Lean Pool from the local weak formulation in the cutoff-rigidity development.

module

public import LeanPool.CutoffRigidity.EllipticRegularity.WeakDerivative
public import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-! # Local weak solutions and their Sobolev representatives -/

@[expose] public section

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff Distributions InnerProductSpace Topology

namespace CutoffRigidity.Riemann.Diff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

/-- Local square integrability, tested on every compact subset of the domain. -/
def LocL2 (Ω : Set E) (f : E → ℝ) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ Ω → MemLp f 2 (volume.restrict K)

/-- Local H¹ data in the directions of an orthonormal basis. -/
structure LocH1 (b : OrthonormalBasis ι ℝ E) (Ω : Set E) (u : E → ℝ) (u' : ι → E → ℝ) : Prop where
  /-- The value is locally square integrable. -/
  l2 : LocL2 Ω u
  /-- Each weak partial derivative is locally square integrable. -/
  l2' : ∀ j, LocL2 Ω (u' j)
  /-- The coordinate functions satisfy the weak derivative identities. -/
  wd : ∀ j, HasWDeriv Ω (b j) u (u' j)

/-- Restrict the unbundled weak formulation to an open subset. -/
theorem HasWDeriv.restrictTo {Ω : Set E} {U : Opens E} {v : E} {u w : E → ℝ}
    (h : HasWDeriv Ω v u w) (hU : (U : Set E) ⊆ Ω) :
    HasWeakLineDerivOn volume U u w v := by
  refine hasWeakLineDerivOn_iff_testFunction.mpr
    ⟨inferInstance, h.1.mono_set hU, h.2.1.mono_set hU, fun φ => ?_⟩
  have hderiv (x : E) : lineDeriv ℝ (φ : E → ℝ) x v = pd v φ x :=
    (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
  simpa only [hderiv, smul_eq_mul, mul_comm] using
    h.2.2 φ ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hU⟩

/-- Local square integrability gives square integrability on every relatively compact open set. -/
theorem LocL2.memLp_restrict {Ω : Set E} {U : Opens E} {f : E → ℝ}
    (hf : LocL2 Ω f) {K : Set E} (hK : IsCompact K) (hUK : (U : Set E) ⊆ K) (hKΩ : K ⊆ Ω) :
    MemLp f 2 (volume.restrict (U : Set E)) :=
  (hf K hK hKΩ).mono_measure (Measure.restrict_mono hUK le_rfl)

/-- On a relatively compact open subset, the local coordinate data determine a Sobolev function
whose value is the original function and whose weak gradient has the prescribed coordinates. -/
theorem LocH1.exists_sobolev (b : OrthonormalBasis ι ℝ E) {Ω : Set E} {U : Opens E}
    {u : E → ℝ} {u' : ι → E → ℝ} (hu : LocH1 b Ω u u') {K : Set E}
    (hK : IsCompact K) (hUK : (U : Set E) ⊆ K) (hKΩ : K ⊆ Ω) :
    ∃ w : W1p volume U 2, W1p.value w =ᵐ[volume.restrict (U : Set E)] u ∧
      ∀ i, (fun x => ⟪W1p.gradient w x, b i⟫_ℝ) =ᵐ[volume.restrict (U : Set E)] u' i := by
  classical
  let gradient : E → E := fun x => ∑ i, u' i x • b i
  have hgradient : MemLp gradient 2 (volume.restrict (U : Set E)) := by
    simpa only [gradient, Finset.sum_apply, Function.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply] using
      (memLp_finsetSum Finset.univ fun i _ =>
        (ContinuousLinearMap.toSpanSingleton ℝ (b i)).comp_memLp'
          ((hu.l2' i).memLp_restrict hK hUK hKΩ))
  have hvalue := hu.l2.memLp_restrict hK hUK hKΩ
  have hloc : LocallyIntegrableOn u (U : Set E) volume :=
    (Lp.locallyIntegrableOn (hvalue.toLp u) (by norm_num)).congr hvalue.coeFn_toLp
  have hcoordinate (i : ι) (x : E) : ⟪gradient x, b i⟫_ℝ = u' i x := by
    simp [gradient, sum_inner, real_inner_smul_left, OrthonormalBasis.inner_eq_ite]
  have hFDeriv : HasWeakFDerivOn volume U u
      (fun x => InnerProductSpace.toDual ℝ E (gradient x)) := by
    refine b.toBasis.hasWeakFDerivOn_of_forall hloc fun i => ?_
    simpa only [OrthonormalBasis.coe_toBasis, InnerProductSpace.toDual_apply_apply, hcoordinate]
      using (hu.wd i).restrictTo (hUK.trans hKΩ)
  obtain ⟨w, hw, hgrad⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    hvalue
    ((InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      hgradient)
    hFDeriv
  refine ⟨w, hw, fun i => ?_⟩
  filter_upwards [hgrad] with x hx
  rw [hx]
  change ⟪(InnerProductSpace.toDual ℝ E).symm
    ((InnerProductSpace.toDual ℝ E) (gradient x)), b i⟫_ℝ = u' i x
  rw [LinearIsometryEquiv.symm_apply_apply, hcoordinate]

end CutoffRigidity.Riemann.Diff
