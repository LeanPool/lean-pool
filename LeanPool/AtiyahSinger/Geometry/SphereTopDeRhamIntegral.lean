/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.CompactSupportFormExtension
public import LeanPool.AtiyahSinger.Geometry.EuclideanTopFormGenerator
public import LeanPool.AtiyahSinger.Geometry.EuclideanTopFormPrimitive
public import LeanPool.AtiyahSinger.Geometry.SphereDeRhamExactLocalization
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Top-degree integration on the original sphere de Rham quotient

Public module ID: M1441.

Closed forms vanishing near a fixed point surject onto the original sphere
quotient. Their compactly supported native-chart integral has exactly the same
kernel: zero integral gives a compact primitive, and an original global
primitive can be adjusted to compact support. A normalized original top form
makes the integral surjective. Thus it descends to a linear equivalence on
the original quotient, retaining its actual value on every localized class.

Source: the compact-support de Rham computation of spheres, Bott--Tu, Chapter I.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

private theorem deRhamClass_surjective_on_sphere {n : ℕ} (pole : OrthogonalSphere (n + 1))
    (a : DeRhamCohomology (n := n + 1) (OrthogonalSphere (n + 1)) (n + 1)) :
    ∃ u : deRhamClosedForms (n := n + 1) (M := OrthogonalSphere (n + 1)) (n + 1),
      (∀ᶠ y in 𝓝 pole, u.val.val y = 0) ∧ deRhamClass (n := n + 1) (n + 1) u = a := by
  let S := OrthogonalSphere (n + 1)
  let J := (deRhamExactForms (n := n + 1) (M := S) (n + 1)).comap
    (deRhamClosedForms (n := n + 1) (M := S) (n + 1)).subtype
  have hq : Function.Surjective (Submodule.Quotient.mk (p := J)) :=
    Submodule.Quotient.mk_surjective J
  obtain ⟨u, hu⟩ := hq a
  obtain ⟨v, hv, hnear, _⟩ := exists_sphereDeRhamRepresentative_compactSupport (n + 1) n u pole
  exact ⟨v, hnear, hv.trans hu⟩

private def sphereLocalizedForms (n : ℕ) (pole : OrthogonalSphere (n + 1)) :
    Submodule ℂ (deRhamClosedForms (n := n + 1) (M := OrthogonalSphere (n + 1)) (n + 1)) := by
  let S := OrthogonalSphere (n + 1)
  exact {
    carrier := {u | ∀ᶠ y in 𝓝 pole, u.val.val y = 0}
    zero_mem' := Filter.Eventually.of_forall (fun _ ↦ rfl)
    add_mem' := by
      intro u v hu hv
      filter_upwards [hu, hv] with y hyu hyv
      change u.val.val y + v.val.val y = 0
      rw [hyu, hyv, add_zero]
    smul_mem' := by
      intro z u hu
      filter_upwards [hu] with y hy
      change z • u.val.val y = 0
      rw [hy, smul_zero] }

private theorem hasCompactSupport_sphereLocalizedChart (n : ℕ) (pole : OrthogonalSphere (n + 1))
    (u : sphereLocalizedForms n pole) :
    HasCompactSupport (differentialFormInChart u.val.val.val (stereographic' (n + 1) pole)) := by
  let S := OrthogonalSphere (n + 1)
  let c := stereographic' (n + 1) pole
  have hct : c.target = univ := stereographic'_target pole
  let K : Set S := closure {y : S | u.val.val.val y ≠ 0}
  have hK : IsCompact K := isClosed_closure.isCompact
  have hpK : pole ∉ K := by
    intro h
    obtain ⟨y, hy, hyK⟩ := mem_closure_iff_nhds.mp h
      {y : S | u.val.val.val y = 0} u.property
    exact hyK hy
  have hKc : K ⊆ c.source := by
    intro y hy
    rw [stereographic'_source]
    intro hyp
    exact hpK (show pole ∈ K from (mem_singleton_iff.mp hyp) ▸ hy)
  have hi : IsCompact (c '' K) := hK.image_of_continuousOn (c.continuousOn.mono hKc)
  apply hi.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hi.isClosed
  intro z hz
  have hzK : c.symm z ∈ K := by
    apply subset_closure
    intro hz0
    apply hz
    change (u.val.val.val (c.symm z)).compContinuousLinearMap _ = 0
    rw [hz0]
    ext v
    rfl
  exact ⟨c.symm z, hzK, c.right_inv (hct.symm ▸ mem_univ z)⟩

private theorem sphereLocalizedIntegral_eq_zero_of_exact
    (n : ℕ) (pole : OrthogonalSphere (n + 1)) (u : sphereLocalizedForms n pole)
    (hu : deRhamClass (n := n + 1) (n + 1) u.val = 0) :
    euclideanTopFormIntegral (n + 1)
      (differentialFormInChart u.val.val.val (stereographic' (n + 1) pole)) = 0 := by
  let S := OrthogonalSphere (n + 1)
  have h := (Submodule.Quotient.eq _).mp hu
  change ∃ primitive : SmoothDifferentialForm (n := n + 1) S n,
    smoothFormExteriorDerivative (n := n + 1) n primitive = u.val.val - 0 at h
  obtain ⟨primitive, hprimitive⟩ := h
  rw [sub_zero] at hprimitive
  obtain ⟨η, hη, hηc, hdη⟩ := exists_sphereExactForm_compactlySupported_primitive
    (n + 1) n u.val.val pole u.property primitive hprimitive
  have heq : differentialFormInChart u.val.val.val (stereographic' (n + 1) pole) =
      extDeriv η := funext (fun z ↦ (hdη z).symm)
  rw [heq, euclideanTopFormIntegral_extDeriv n η hη hηc]

private theorem sphereLocalizedClass_eq_zero_of_integral
    (n : ℕ) (pole : OrthogonalSphere (n + 1)) (u : sphereLocalizedForms n pole)
    (hu : euclideanTopFormIntegral (n + 1)
      (differentialFormInChart u.val.val.val (stereographic' (n + 1) pole)) = 0) :
    deRhamClass (n := n + 1) (n + 1) u.val = 0 := by
  let S := OrthogonalSphere (n + 1)
  let V := EuclideanSpace ℝ (Fin (n + 1))
  let I := 𝓘(ℝ, V)
  let c := stereographic' (n + 1) pole
  have hc : c ∈ atlas V S := ⟨pole, rfl⟩
  have hct : c.target = univ := stereographic'_target pole
  let coeff := differentialFormInChart u.val.val.val c
  have hsmooth : ContDiff ℝ ∞ coeff :=
    contDiffOn_univ.mp (hct ▸ u.val.val.property c hc)
  have hcompact : HasCompactSupport coeff := hasCompactSupport_sphereLocalizedChart n pole u
  obtain ⟨η, hη, hηc, hdη⟩ := exists_smooth_compactlySupported_topFormPrimitive n
    coeff hsmooth hcompact hu
  obtain ⟨primitive, hcoeff, _, hdoutside⟩ :=
    exists_smoothFormExtension_of_compactSupport n c hc hct η hη hηc
  have hdu : smoothFormExteriorDerivative (n := n + 1) n primitive = u.val.val := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ c.source
    · have h := smoothFormExteriorDerivative_inChart primitive c hc (c x) (c.map_source hx)
      rw [hcoeff, hdη] at h
      have hval (a : SmoothDifferentialForm (n := n + 1) S (n + 1)) :
          (differentialFormInChart a.val c (c x)).compContinuousLinearMap
            (mfderiv I I c x) = a.val x := by
        ext v
        change a.val (c.symm (c x))
          (fun i ↦ mfderiv I I c.symm (c x) (mfderiv I I c x (v i))) = a.val x v
        rw [c.left_inv hx]
        apply congrArg (a.val x)
        funext i
        exact congrArg (fun L ↦ L (v i))
          ((mdifferentiable_of_mem_atlas (I := I) hc).symm_comp_deriv hx)
      have heq := congrArg (fun a : V [⋀^Fin (n + 1)]→L[ℝ] ℂ ↦
        a.compContinuousLinearMap (mfderiv I I c x)) h
      exact (hval _).symm.trans (heq.trans (hval u.val.val))
    · have hxp : x = pole := by
        simpa only [c, stereographic'_source, mem_compl_iff, mem_singleton_iff, not_not] using hx
      rw [hdoutside x hx, hxp]
      exact u.property.self_of_nhds.symm
  apply (Submodule.Quotient.eq _).mpr
  change ∃ a : SmoothDifferentialForm (n := n + 1) S n,
    smoothFormExteriorDerivative (n := n + 1) n a = u.val.val - 0
  exact ⟨primitive, hdu.trans (sub_zero _).symm⟩

private theorem sphereLocalizedIntegral_exists_one (n : ℕ) (pole : OrthogonalSphere (n + 1)) :
    ∃ u : sphereLocalizedForms n pole, euclideanTopFormIntegral (n + 1)
      (differentialFormInChart u.val.val.val (stereographic' (n + 1) pole)) = 1 := by
  let S := OrthogonalSphere (n + 1)
  let V := EuclideanSpace ℝ (Fin (n + 1))
  let c := stereographic' (n + 1) pole
  let C := sphereLocalizedForms n pole
  have hc : c ∈ atlas V S := ⟨pole, rfl⟩
  have hct : c.target = univ := stereographic'_target pole
  have hpole : pole ∉ c.source := by simp [c, stereographic'_source]
  obtain ⟨α, hα, hαc, hαi⟩ := exists_smooth_compactlySupported_topForm_integral_one (n + 1)
  obtain ⟨form, hcoeff, hnear, _⟩ :=
    exists_smoothFormExtension_of_compactSupport (n + 1) c hc hct α hα hαc
  have hclosed : form ∈ deRhamClosedForms (n := n + 1) (M := S) (n + 1) := by
    change smoothFormExteriorDerivative (n := n + 1) (n + 1) form = 0
    apply Subtype.ext
    funext y
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.ext_alternating
    intro v hv
    have hcard := Fintype.card_le_of_injective v hv
    simp only [Fintype.card_fin] at hcard
    omega
  let u : C := ⟨⟨form, hclosed⟩, hnear pole hpole⟩
  refine ⟨u, ?_⟩
  change euclideanTopFormIntegral (n + 1) (differentialFormInChart form.val c) = 1
  rw [hcoeff]
  exact hαi

private def sphereLocalizedIntegral (n : ℕ) (pole : OrthogonalSphere (n + 1)) :
    sphereLocalizedForms n pole →ₗ[ℂ] ℂ := by
  classical
  let S := OrthogonalSphere (n + 1)
  let V := EuclideanSpace ℝ (Fin (n + 1))
  let P := Fin (n + 1) → ℝ
  let c := stereographic' (n + 1) pole
  have hc : c ∈ atlas V S := ⟨pole, rfl⟩
  have hct : c.target = univ := stereographic'_target pole
  let : AddCommGroup (SmoothDifferentialForm (n := n + 1) S (n + 1)) :=
    Submodule.addCommGroup (smoothDifferentialForms (n := n + 1) (M := S) (n + 1))
  let : AddCommGroup (deRhamClosedForms (n := n + 1) (M := S) (n + 1)) :=
    Submodule.addCommGroup (deRhamClosedForms (n := n + 1) (M := S) (n + 1))
  let C := sphereLocalizedForms n pole
  let : AddCommGroup C := Submodule.addCommGroup C
  let coeff (u : C) : V → V [⋀^Fin (n + 1)]→L[ℝ] ℂ :=
    differentialFormInChart u.val.val.val c
  have hsmooth (u : C) : ContDiff ℝ ∞ (coeff u) :=
    contDiffOn_univ.mp (hct ▸ u.val.val.property c hc)
  have hcompact (u : C) : HasCompactSupport (coeff u) :=
    hasCompactSupport_sphereLocalizedChart n pole u
  let E : P ≃L[ℝ] V := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let ev : (V [⋀^Fin (n + 1)]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousAlternatingMap.apply ℝ V ℂ b
  have hint (u : C) : Integrable (fun x : P ↦ ev (coeff u (E x))) := by
    have hcont := ev.continuous.comp ((hsmooth u).continuous.comp E.continuous)
    exact hcont.integrable_of_hasCompactSupport
      (((hcompact u).comp_homeomorph E.toHomeomorph).comp_left ev.map_zero)
  have hcoeffAdd (u v : C) (y : V) : coeff (u + v) y = coeff u y + coeff v y := by
    ext w
    rfl
  have hcoeffSmul (z : ℂ) (u : C) (y : V) : coeff (z • u) y = z • coeff u y := by
    ext w
    rfl
  exact {
    toFun u := euclideanTopFormIntegral (n + 1) (coeff u)
    map_add' := by
      intro u v
      unfold euclideanTopFormIntegral
      simp_rw [hcoeffAdd]
      exact integral_add (hint u) (hint v)
    map_smul' := by
      intro z u
      unfold euclideanTopFormIntegral
      simp_rw [hcoeffSmul]
      exact integral_smul z _ }

private theorem sphereLocalizedIntegral_surjective (n : ℕ) (pole : OrthogonalSphere (n + 1)) :
    Function.Surjective (sphereLocalizedIntegral n pole) := by
  let L := sphereLocalizedIntegral n pole
  obtain ⟨u, hu⟩ := sphereLocalizedIntegral_exists_one n pole
  have hLu : L u = 1 := hu
  intro z
  refine ⟨z • u, ?_⟩
  change L (z • u) = z
  rw [map_smul, hLu, smul_eq_mul, mul_one]

private theorem linearEquiv_of_surjective_same_kernel
    {A B C : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
    (f : A →ₗ[ℂ] B) (g : A →ₗ[ℂ] C)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : f.ker = g.ker) :
    ∃ e : B ≃ₗ[ℂ] C, ∀ a, e (f a) = g a := by
  let e := (f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ h).trans (g.quotKerEquivOfSurjective hg))
  refine ⟨e, fun a ↦ ?_⟩
  simp only [e, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

private def sphereLocalizedClass (n : ℕ) (pole : OrthogonalSphere (n + 1)) :
    sphereLocalizedForms n pole →ₗ[ℂ] DeRhamCohomology (n := n + 1)
      (OrthogonalSphere (n + 1)) (n + 1) :=
  (deRhamClass (n := n + 1) (n + 1)).comp (sphereLocalizedForms n pole).subtype

private theorem sphereLocalizedClass_surjective (n : ℕ) (pole : OrthogonalSphere (n + 1)) :
    Function.Surjective (sphereLocalizedClass n pole) := by
  intro a
  obtain ⟨u, hnear, hu⟩ := deRhamClass_surjective_on_sphere pole a
  exact ⟨⟨u, hnear⟩, hu⟩

private theorem sphereLocalizedClass_ker (n : ℕ) (pole : OrthogonalSphere (n + 1)) :
    (sphereLocalizedClass n pole).ker = (sphereLocalizedIntegral n pole).ker := by
  apply le_antisymm
  · intro u hu
    exact sphereLocalizedIntegral_eq_zero_of_exact n pole u hu
  · intro u hu
    exact sphereLocalizedClass_eq_zero_of_integral n pole u hu

-- The two kernels and their common specified localized representatives are checked explicitly.
/-- The actual top sphere quotient is identified by the native-chart integral of localized forms. -/
theorem exists_sphereTopDeRhamIntegral (n : ℕ) (pole : OrthogonalSphere (n + 1)) :
    ∃ e : DeRhamCohomology (n := n + 1) (OrthogonalSphere (n + 1)) (n + 1) ≃ₗ[ℂ] ℂ,
      ∀ u : deRhamClosedForms (n := n + 1) (M := OrthogonalSphere (n + 1)) (n + 1),
        (∀ᶠ y in 𝓝 pole, u.val.val y = 0) →
        e (deRhamClass (n := n + 1) (n + 1) u) =
          euclideanTopFormIntegral (n + 1)
            (differentialFormInChart u.val.val (stereographic' (n + 1) pole)) := by
  let S := OrthogonalSphere (n + 1)
  let : AddCommGroup (SmoothDifferentialForm (n := n + 1) S (n + 1)) :=
    Submodule.addCommGroup (smoothDifferentialForms (n := n + 1) (M := S) (n + 1))
  let : AddCommGroup (deRhamClosedForms (n := n + 1) (M := S) (n + 1)) :=
    Submodule.addCommGroup (deRhamClosedForms (n := n + 1) (M := S) (n + 1))
  let : AddCommGroup (sphereLocalizedForms n pole) := Submodule.addCommGroup _
  obtain ⟨e, he⟩ := linearEquiv_of_surjective_same_kernel
    (sphereLocalizedClass n pole) (sphereLocalizedIntegral n pole)
    (sphereLocalizedClass_surjective n pole) (sphereLocalizedIntegral_surjective n pole)
    (sphereLocalizedClass_ker n pole)
  exact ⟨e, fun u hu ↦ he ⟨u, hu⟩⟩

end AtiyahSinger
