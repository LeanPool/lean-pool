/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187WeakProduct
public import LeanPool.C187.C187ACLProduct
public import LeanPool.C187.C187PhysicalForm
import Mathlib.Analysis.Calculus.FDeriv.Const

/-! The Sobolev nodal restriction and its join to the Pass B form tiling. -/

@[expose] public section

open MeasureTheory Set Function
open scoped ContDiff InnerProductSpace

namespace C187

variable {ι : Type*} [Fintype ι]

/-- Zero extension on any union of actual nodal domains has weak partials
given by the same indicator applied to the original weak partials. -/
theorem hasWeakPartials_nodalRestriction {f : EuclideanSpace ℝ ι → ℝ}
    {D : ι → EuclideanSpace ℝ ι → ℝ}
    (hf : Continuous f) (hD : HasWeakPartials f D) (hL2 : ∀ i, MemLp (D i) 2 volume)
    (S : Set (NodalDomains f)) :
    HasWeakPartials ((nodalUnion f S).indicator f) (fun i => (nodalUnion f S).indicator (D i)) := by
  classical
  intro i
  let e := coordinateChart i
  have he : MeasurePreserving e := measurePreserving_coordinateChart i
  have he' : MeasurePreserving e.symm :=
    MeasurePreserving.symm e.toHomeomorph.toMeasurableEquiv he
  have hei : e (EuclideanSpace.basisFun ι ℝ i) = (0, 1) := coordinateChart_basis i
  have hw : HasWeakDirection f (D i) (EuclideanSpace.basisFun ι ℝ i) := hD i
  have hw' := hw.chart e he
  rw [hei] at hw'
  have hA := ae_acl_of_hasWeakDirection_snd (hf.comp e.symm.continuous)
    ((hL2 i).comp_measurePreserving he') hw'
  let U := nodalUnion f S
  have hU : MeasurableSet U := (isOpen_nodalUnion hf S).measurableSet
  have hc : Continuous (U.indicator f) := continuous_nodalRestriction hf S
  have hg : MemLp (U.indicator (D i) ∘ e.symm) 2 volume :=
    ((hL2 i).indicator hU.nullMeasurableSet).comp_measurePreserving he'
  have HA := ae_acl_nodalRestriction hf S e.symm
    (fun y => e.symm.continuous.comp (continuous_const.prodMk continuous_id)) hA
  have hcut : HasWeakDirection (U.indicator f ∘ e.symm)
      (U.indicator (D i) ∘ e.symm) (0, 1) := by
    intro q hq hcs
    have h₁ : Integrable (fun z =>
        (U.indicator f ∘ e.symm) z * (fderiv ℝ q z) (0, 1)) volume := by
      apply Continuous.integrable_of_hasCompactSupport
      · exact (hc.comp e.symm.continuous).mul ((hq.continuous_fderiv_apply (by simp)).comp
            (continuous_id.prodMk continuous_const))
      · exact (hcs.fderiv_apply ℝ (0, 1)).mul_left
    have h₂ : Integrable (fun z => (U.indicator (D i) ∘ e.symm) z * q z) volume := by
      simpa only [smul_eq_mul] using (hg.locallyIntegrable (by norm_num))
        |>.integrable_smul_right_of_hasCompactSupport hq.continuous hcs
    rw [Measure.volume_eq_prod] at h₁ h₂ ⊢
    exact integral_mul_fderiv_snd_of_acl HA hq hcs h₁ h₂
  have hback := hcut.chart e.symm he'
  have hbacki : e.symm (0, 1) = EuclideanSpace.basisFun ι ℝ i := by
    rw [← hei, e.symm_apply_apply]
  have hfBack : (U.indicator f ∘ e.symm) ∘ e = U.indicator f := by
    funext x
    simp
  have hgBack : (U.indicator (D i) ∘ e.symm) ∘ e = U.indicator (D i) := by
    funext x
    simp
  change HasWeakDirection ((U.indicator f ∘ e.symm) ∘ e)
    ((U.indicator (D i) ∘ e.symm) ∘ e) (e.symm (0, 1)) at hback
  rw [hfBack, hgBack, hbacki] at hback
  exact hback

namespace PassB

/-- Pass B Lemma 7 for the actual many-body form, from an existing continuous
weak ground state and uniqueness of the minimizing ray. -/
theorem physical_groundState_nodal_tiling {N M : ℕ} {ωx ωy g E : ℝ}
    {w : KatoPlane → ℝ} {f : Configuration N M → ℝ}
    (hf : Continuous f) (hL2 : MemLp f 2 volume)
    (hform : hL2.toLp f ∈ physicalFormDomain ωx ωy w)
    (hweak : ∀ v ∈ physicalFormDomain ωx ωy w,
      physicalForm ωx ωy g w (hL2.toLp f) v = E * ⟪hL2.toLp f, v⟫_ℝ)
    (hsimple : ∀ v ∈ physicalFormDomain ωx ωy w,
      physicalForm ωx ωy g w v v = E * ‖v‖ ^ 2 → ∃ c : ℝ, v = c • hL2.toLp f)
    (base : {x : Configuration N M // f x ≠ 0}) :
    permutationNodalOrbit (separatelyAntisymmetric_of_mem_formDomain hf hL2 hform) base = univ :=
  physical_permutationNodalOrbit_eq_univ hf hL2 hform
    (fun S _ hD hDL2 => hasWeakPartials_nodalRestriction hf hD hDL2 S) hweak hsimple base

end PassB

end C187

end
