/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixGap
public import LeanPool.Hilbert16.Proof.Analysis.EmbeddedRegularTube
public import LeanPool.Hilbert16.Proof.Analysis.ContinuousEndpointUniqueness

/-! # Uniform finite-time nonreturn to a small transverse section
Source: manuscript §2.4, lines 269–274; the regular-leg step of PROOF_ROUTE §2.4–5.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16
open Hilbert16Target (Plane)

/-- A globally injective regular reference orbit through a transverse signed section
has a smaller closed section patch which no nearby finite trajectory revisits before
any prescribed finite time bound.

Source: manuscript §2.4, lines 269–274, expanding the regular-leg nonreturn argument.
DAG: G11_RegularSectionFiniteNoReturn.
Proof: use the reference orbit on a buffered interval containing `[0,F]` to construct
an embedded regular tube. Its slices through the section solve the ODE and never
return to the tube's central section at nonzero time, by injectivity. Global smoothness
and closed-interval uniqueness identify every supplied trajectory with its tube slice.
Halve the tube's transverse radius to obtain the requested closed patch. -/
theorem regularSectionFiniteNoReturn
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (X : Q → Plane → Plane)
    (hX : ContDiff ℝ ∞ (fun z : Q × Plane ↦ X z.1 z.2))
    (S : SeparatrixGap.SignedSection) (γ : ℝ → Plane)
    (hstart : γ 0 = S.parametrization 0)
    (hγ : ∀ t, HasDerivAt γ (X 0 (γ t)) t)
    (hreg : ∀ t, X 0 (γ t) ≠ 0) (hinj : Function.Injective γ)
    (htrans : (deriv S.parametrization 0) 0 * X 0 (S.parametrization 0) 1 -
      (deriv S.parametrization 0) 1 * X 0 (S.parametrization 0) 0 ≠ 0)
    (F : ℝ) (hF : 0 < F) :
    ∃ r : ℝ, 0 < r ∧ r < S.radius ∧ ∀ᶠ p in 𝓝 (0 : Q),
      ∀ x ∈ Ioo (-r) r, ∀ l ∈ Ioc 0 F, ∀ α : ℝ → Plane,
        IsIntegralCurveOn α (fun _ ↦ X p) (Icc 0 l) →
        α 0 = S.parametrization x →
        ∀ t ∈ Ioc 0 l, α t ∉ S.parametrization '' Icc (-r) r := by
  let C := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  let Y : Q → (ℝ × ℝ) → ℝ × ℝ := fun p z ↦ C.symm (X p (C z))
  let σ : ℝ → ℝ × ℝ := fun r ↦ C.symm (S.parametrization r)
  let η : ℝ → ℝ × ℝ := fun t ↦ C.symm (γ t)
  have hY : ContDiff ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ Y z.1 z.2) := by
    exact C.symm.contDiff.comp (hX.comp (contDiff_fst.prodMk
      (C.contDiff.comp contDiff_snd)))
  have hη (t : ℝ) : HasDerivAt η (Y 0 (η t)) t := by
    simpa only [η, Y, C.apply_symm_apply, Function.comp_def, ContinuousLinearEquiv.coe_coe] using!
      C.symm.hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hηreg (t : ℝ) : Y 0 (η t) ≠ 0 := by
    dsimp only [Y, η]
    rw [C.apply_symm_apply]
    exact fun h ↦ hreg t (C.symm.injective (h.trans (map_zero C.symm).symm))
  have hηinj : Function.Injective η := C.symm.injective.comp hinj
  have hσ : ContDiffOn ℝ ∞ σ (Ioo (-S.radius) S.radius) :=
    C.symm.contDiff.comp_contDiffOn S.parametrization_smooth
  let f : Ioo (-S.radius) S.radius → S.coordinateDomain :=
    fun r ↦ ⟨S.parametrization r, S.image_in_domain r r.property⟩
  have hf : Continuous f := S.parametrization_smooth.continuousOn.domRestrict.subtype_mk _
  have hcomp : (fun z : S.coordinateDomain ↦ S.coordinate z) ∘ f =
      (fun r : Ioo (-S.radius) S.radius ↦ (r : ℝ)) := by
    funext r
    exact S.left_inverse r r.property
  have hemb : Topology.IsEmbedding f := Topology.IsEmbedding.of_comp hf
    S.coordinate_smooth.continuousOn.domRestrict (by
      change Topology.IsEmbedding ((fun z : S.coordinateDomain ↦ S.coordinate z) ∘ f)
      rw [hcomp]
      exact Topology.IsEmbedding.subtypeVal)
  have hσemb : Topology.IsEmbedding (fun r : Ioo (-S.radius) S.radius ↦ σ r) :=
    C.symm.toHomeomorph.isEmbedding.comp (Topology.IsEmbedding.subtypeVal.comp hemb)
  have hz : (0 : ℝ) ∈ Ioo (-S.radius) S.radius :=
    ⟨neg_lt_zero.mpr S.radius_pos, S.radius_pos⟩
  have hσderiv : deriv σ 0 = C.symm (deriv S.parametrization 0) :=
    (C.symm.hasFDerivAt.comp_hasDerivAt 0
      ((S.parametrization_smooth.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioo.mem_nhds hz)).hasDerivAt).deriv
  have ht : (Y 0 (σ 0)).1 * (deriv σ 0).2 -
      (Y 0 (σ 0)).2 * (deriv σ 0).1 ≠ 0 := by
    rw [hσderiv]
    dsimp only [Y, σ]
    rw [C.apply_symm_apply]
    change X 0 (S.parametrization 0) 0 * deriv S.parametrization 0 1 -
      X 0 (S.parametrization 0) 1 * deriv S.parametrization 0 0 ≠ 0
    intro heq
    apply htrans
    nlinarith
  obtain ⟨V, δ, A, B, Ψ, e, hV, h0V, hδ, hδR, _, hA, hB, _,
    hsource, hforward, hback, he, hei, hΨ, hinit, href, hode, hslices,
    hsection, himage, havoid, hcoords⟩ :=
    embeddedRegularTube univ univ Y isOpen_univ hY.contDiffOn (by simp)
      (-1) F 1 (by norm_num) hF zero_lt_one univ isOpen_univ (subset_univ _) η
      (fun t _ ↦ hη t) (mapsTo_univ _ _) (fun t _ ↦ hηreg t) hηinj.injOn
      S.radius S.radius_pos σ hσ hσemb (mapsTo_univ _ _)
      (by dsimp [σ, η]; rw [hstart]) ht univ isOpen_univ (mapsTo_univ _ _)
  refine ⟨δ / 2, half_pos hδ, (half_lt_self hδ).trans hδR, ?_⟩
  filter_upwards [hV.mem_nhds h0V] with p hp
  intro x hx l hl α hα hα0 t ht'
  have hxδ : x ∈ Ioo (-δ) δ := by constructor <;> linarith [hx.1, hx.2]
  have htime (t : ℝ) (ht : t ∈ Icc 0 l) : t ∈ Ioo A B := by
    constructor <;> linarith [ht.1, ht.2, hl.2]
  let β : ℝ → Plane := fun t ↦ C (Ψ p t x)
  have hβ (t : ℝ) (ht : t ∈ Icc 0 l) : HasDerivAt β (X p (β t)) t := by
    simpa only [β, Y, Function.comp_def, ContinuousLinearEquiv.coe_coe, C.apply_symm_apply] using!
      C.hasFDerivAt.comp_hasDerivAt t (hode p hp t (htime t ht) x hxδ).1
  have heq : EqOn α β (Icc 0 l) :=
    continuousEndpointUniqueness univ (X p) isOpen_univ
      ((hX.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)).contDiffOn
      (Icc 0 l) ordConnected_Icc 0 ⟨le_rfl, hl.1.le⟩ α β hα.continuousOn
      (fun t ht ↦ (hβ t ht).continuousAt.continuousWithinAt)
      (mapsTo_univ _ _) (mapsTo_univ _ _)
      (fun t ht ↦ (hα t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht))
      (fun t ht ↦ hβ t (interior_subset ht)) (by
        dsimp [β]
        rw [hinit p hp x hxδ]
        exact hα0.trans (C.apply_symm_apply _).symm)
  intro hhit
  obtain ⟨y, hy, hyα⟩ := hhit
  have hyδ : y ∈ Ioo (-δ) δ := by constructor <;> linarith [hy.1, hy.2]
  apply havoid p hp t (htime t ⟨ht'.1.le, ht'.2⟩) x hxδ (ne_of_gt ht'.1)
  refine ⟨y, hyδ, ?_⟩
  have hh := congrArg C.symm (hyα.trans (heq ⟨ht'.1.le, ht'.2⟩))
  simpa only [β, C.symm_apply_apply] using hh

end Hilbert16
