/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.CotangentMetric
public import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentAction

import LeanPool.AtiyahSinger.Geometry.CompactParameterIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Invariant cotangent metrics without a finite-dimensional group model

Public module ID: M1284.

A compact Hausdorff group with a specified smooth manifold model, acting
smoothly on a Hausdorff second-countable finite-dimensional manifold, admits
an invariant smooth metric on its original cotangent bundle. The conclusion fixes
the existing inverse-differential lift and the native Riemannian metric type;
it does not replace the cotangent topology or choose a new fiber norm.

This is the real cotangent version of the compact-group averaging in SG III.9,
pp.211--214. It supplies invariant radial coordinates for the equivariant
extension of III.13 Lemma 13.3. The precise native-bundle formulation is a
standard supplement, not a separately numbered theorem in the book.
No finite-dimensional group-model premise is required.
Only the finite-dimensional spatial variable is differentiated under the Haar
integral; the compact parameter manifold may have an arbitrary model.

The base need not be compact. Smoothness of group inversion is unnecessary:
the given jointly smooth action already gives the smooth cotangent lift.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle MeasureTheory Set
open scoped Manifold ContDiff Topology

variable {V HG : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace HG]
  (IG : ModelWithCorners ℝ V HG)
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [hTG : T2Space G] [hCG : CompactSpace G] [ChartedSpace HG G]
  [hG : IsManifold IG ∞ G]
  {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hT : T2Space M] [hS : SecondCountableTopology M]
  [MulAction G M] [ContinuousSMul G M]
  [ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]


private theorem isVonNBounded_positiveForm_sublevel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (q : E →L[ℝ] E →L[ℝ] ℝ) (hpos : ∀ u, u ≠ 0 → 0 < q u u) :
    Bornology.IsVonNBounded ℝ {v : E | q v v < 1} := by
  have hcompact : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere _ _
  have hcontinuous : Continuous (fun u : E ↦ q u u) := q.continuous.clm_apply continuous_id
  obtain ⟨a, ha, hlower⟩ := hcompact.exists_forall_le' hcontinuous.continuousOn (a := 0)
    (fun u hu ↦ hpos u (by
      intro hz
      subst u
      simp at hu))
  apply (NormedSpace.isVonNBounded_iff ℝ).mpr
  refine (Metric.isBounded_ball (x := (0 : E)) (r := max 1 a⁻¹)).subset ?_
  intro x hx
  change q x x < 1 at hx
  rw [Metric.mem_ball, dist_zero_right]
  by_contra hn
  have hge := le_of_not_gt hn
  have hx1 : 1 ≤ ‖x‖ := (le_max_left 1 a⁻¹).trans hge
  have hxpos : 0 < ‖x‖ := zero_lt_one.trans_le hx1
  let u := ‖x‖⁻¹ • x
  have hu : u ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]
    change ‖‖x‖⁻¹ • x‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hxpos.le),
      inv_mul_cancel₀ hxpos.ne']
  have huScale : ‖x‖ • u = x := smul_inv_smul₀ hxpos.ne' x
  have hscale : q x x = ‖x‖ ^ 2 * q u u := by
    calc
      q x x = q (‖x‖ • u) (‖x‖ • u) := by rw [huScale]
      _ = _ := by
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring
  have hax : 1 ≤ a * ‖x‖ := by
    have := mul_le_mul_of_nonneg_left ((le_max_right 1 a⁻¹).trans hge) ha.le
    rwa [mul_inv_cancel₀ ha.ne'] at this
  have hsq : 1 ≤ ‖x‖ ^ 2 * a := by
    calc
      1 ≤ a * ‖x‖ := hax
      _ ≤ (a * ‖x‖) * ‖x‖ := le_mul_of_one_le_right (by positivity) hx1
      _ = ‖x‖ ^ 2 * a := by ring
  have : 1 ≤ q x x := hsq.trans
    ((mul_le_mul_of_nonneg_left (hlower u hu) (sq_nonneg ‖x‖)).trans_eq hscale.symm)
  exact (not_lt_of_ge this) hx

private theorem isVonNBounded_positiveForm_of_model {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃L[ℝ] F) (q : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ u, u ≠ 0 → 0 < q u u) :
    Bornology.IsVonNBounded ℝ {u : E | q u u < 1} := by
  let : IsNormableSpace ℝ E := e.isNormableSpace
  let qF := q.bilinearComp e.symm.toContinuousLinearMap e.symm.toContinuousLinearMap
  have hF (u : F) (hu : u ≠ 0) : 0 < qF u u :=
    hpos (e.symm u) (fun h ↦ hu (e.symm.injective (h.trans e.symm.map_zero.symm)))
  have h := (isVonNBounded_positiveForm_sublevel qF hF).image e.symm.toContinuousLinearMap
  have heq : e.symm '' {u : F | qF u u < 1} = {u : E | q u u < 1} := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hu
      refine ⟨e u, ?_, e.symm_apply_apply u⟩
      change q (e.symm (e u)) (e.symm (e u)) < 1
      rwa [e.symm_apply_apply]
  exact heq ▸ h

private def cotangentLiftLinearMap (g : G) (x : M) :
    CotangentFiber (n := n) x →ₗ[ℝ] CotangentFiber (n := n) (g • x) where
  toFun ξ := ξ.comp (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
    𝓘(ℝ, EuclideanSpace ℝ (Fin n))
    (Diffeomorph.smul (M := M) IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ g).symm (g • x))
  map_add' ξ η := by ext v; rfl
  map_smul' a ξ := by ext v; rfl

private theorem integral_bilinear_apply {Ω W : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (μ : Measure Ω)
    (f : Ω → W →L[ℝ] W →L[ℝ] ℝ) (hf : Integrable f μ) (u v : W) :
    (∫ a, f a ∂μ) u v = ∫ a, f a u v ∂μ := by
  rw [ContinuousLinearMap.integral_apply hf]
  exact ContinuousLinearMap.integral_apply
    ((ContinuousLinearMap.apply ℝ (W →L[ℝ] ℝ) u).integrable_comp hf) v

private theorem bilinear_trivialization_apply
    {B F H : Type*} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {E D : B → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    [∀ x, AddCommGroup (D x)] [∀ x, Module ℝ (D x)]
    [∀ x, TopologicalSpace (D x)] [∀ x, IsTopologicalAddGroup (D x)]
    [∀ x, ContinuousSMul ℝ (D x)] [TopologicalSpace (TotalSpace H D)]
    [FiberBundle H D] [VectorBundle ℝ H D]
    (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
    (t : Trivialization H (π H D)) [MemTrivializationAtlas t]
    (x : B) (hx : x ∈ e.baseSet ∩ t.baseSet) (q : E x →L[ℝ] E x →L[ℝ] D x) (u v : F) :
    let f := e.continuousLinearMap (RingHom.id ℝ) (e.continuousLinearMap (RingHom.id ℝ) t)
    (f ⟨x, q⟩).2 u v = t.continuousLinearMapAt ℝ x (q (e.symmL ℝ x u) (e.symmL ℝ x v)) := by
  let d := e.continuousLinearMap (RingHom.id ℝ) t
  change (d.continuousLinearMapAt ℝ x) (q (e.symmL ℝ x u)) v = _
  rw [d.continuousLinearMapAt_apply_of_mem ℝ hx]
  rfl

private theorem bilinear_trivialization_real_apply
    {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
    (x₀ x : B) (hx : x ∈ e.baseSet) (q : E x →L[ℝ] E x →L[ℝ] ℝ) (u v : F) :
    let t := trivializationAt ℝ (Bundle.Trivial B ℝ) x₀
    let f := e.continuousLinearMap (RingHom.id ℝ) (e.continuousLinearMap (RingHom.id ℝ) t)
    (f ⟨x, q⟩).2 u v = q (e.symmL ℝ x u) (e.symmL ℝ x v) := by
  let t := trivializationAt ℝ (Bundle.Trivial B ℝ) x₀
  have ht : t.continuousLinearMapAt ℝ x = ContinuousLinearMap.id ℝ ℝ :=
    Bundle.Trivial.continuousLinearMapAt_trivialization _ _ _ _
  have h := bilinear_trivialization_apply e t x ⟨hx, by simp [t]⟩ q u v
  exact h.trans (congrArg (fun l : ℝ →L[ℝ] ℝ ↦ l (q (e.symmL ℝ x u) (e.symmL ℝ x v))) ht)

private theorem bilinear_trivialization_integral_eq
    {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
    (x₀ x : B) (hx : x ∈ e.baseSet) (q : E x →L[ℝ] E x →L[ℝ] ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (φ : Ω → F →L[ℝ] F →L[ℝ] ℝ) (hint : Integrable φ μ)
    (hq : ∀ u v, q (e.symmL ℝ x u) (e.symmL ℝ x v) = ∫ a, φ a u v ∂μ) :
    let t := trivializationAt ℝ (Bundle.Trivial B ℝ) x₀
    let f := e.continuousLinearMap (RingHom.id ℝ) (e.continuousLinearMap (RingHom.id ℝ) t)
    (f ⟨x, q⟩).2 = ∫ a, φ a ∂μ := by
  ext u v
  exact (bilinear_trivialization_real_apply e x₀ x hx q u v).trans
    ((hq u v).trans (integral_bilinear_apply μ φ hint u v).symm)

private theorem exists_integral_bilinear_form {Ω W : Type*} [MeasurableSpace Ω]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
    (μ : Measure Ω) (P : Ω → W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hint : ∀ u v, Integrable (fun a ↦ P a u v) μ) :
    ∃ q : W →L[ℝ] W →L[ℝ] ℝ, ∀ u v, q u v = ∫ a, P a u v ∂μ := by
  let qL : W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
    { toFun u :=
        { toFun v := ∫ a, P a u v ∂μ
          map_add' v w := by
            simp only [map_add]
            exact integral_add (hint u v) (hint u w)
          map_smul' r v := by
            simp only [map_smul, smul_eq_mul]
            exact integral_const_mul r _ }
      map_add' u v := by
        ext w
        simp only [map_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        exact integral_add (hint u w) (hint v w)
      map_smul' r u := by
        ext v
        simp only [map_smul, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, RingHom.id_apply]
        exact integral_const_mul r _ }
  let q : W →L[ℝ] W →L[ℝ] ℝ :=
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := W) (F' := ℝ)).toLinearMap.comp
      qL).toContinuousLinearMap
  exact ⟨q, fun _ _ ↦ rfl⟩

private theorem pairing_congr_of_totalSpaceMk_eq {B F : Type*} {E : B → Type*}
    (q : ∀ x, E x → E x → ℝ) {x y : B} {u v : E x} {u' v' : E y}
    (hu : (⟨x, u⟩ : TotalSpace F E) = ⟨y, u'⟩)
    (hv : (⟨x, v⟩ : TotalSpace F E) = ⟨y, v'⟩) :
    q x u v = q y u' v' := by
  obtain ⟨hxy, huu⟩ := TotalSpace.mk.inj hu
  cases hxy
  rw [eq_of_heq huu, TotalSpace.mk_injective x hv]

omit [TopologicalSpace G] [IsTopologicalGroup G] hTG hCG in
private theorem pairing_integral_right_invariant [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulRightInvariant] (a b : G → ℝ) (g : G)
    (h : ∀ x, a x = b (x * g)) : (∫ x, a x ∂μ) = ∫ x, b x ∂μ := by
  simp_rw [h]
  exact integral_mul_right_eq_self (μ := μ) b g

omit [Group G] [IsTopologicalGroup G] hTG in
private theorem integrable_of_continuousOn_product_section
    {Y W : Type*} [TopologicalSpace Y] [NormedAddCommGroup W]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    {s : Set Y} {f : G × Y → W} (hf : ContinuousOn f (univ ×ˢ s)) {y : Y} (hy : y ∈ s) :
    Integrable (fun a ↦ f (a, y)) μ := by
  let sectionMap : G → G × Y := fun a ↦ (a, y)
  have hMaps : MapsTo sectionMap (univ : Set G) (univ ×ˢ s) :=
    fun a _ ↦ ⟨mem_univ a, hy⟩
  have hSection : Continuous sectionMap := continuous_id.prodMk continuous_const
  have hc : Continuous (fun a : G ↦ f (a, y)) :=
    continuousOn_univ.mp (hf.comp hSection.continuousOn hMaps)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [Group G] [IsTopologicalGroup G] hTG in
private theorem eventuallyEq_bilinear_trivialization_integral
    {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    (e : Trivialization F (π F E)) [MemTrivializationAtlas e] (x : B) (hx : x ∈ e.baseSet)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    (q : ∀ x, E x →L[ℝ] E x →L[ℝ] ℝ) (Φ : G × B → F →L[ℝ] F →L[ℝ] ℝ)
    (hΦ : ContinuousOn Φ (univ ×ˢ e.baseSet))
    (hq : ∀ y u v, q y (e.symmL ℝ y u) (e.symmL ℝ y v) = ∫ a, Φ (a, y) u v ∂μ) :
    let t := trivializationAt ℝ (Bundle.Trivial B ℝ) x
    let f := e.continuousLinearMap (RingHom.id ℝ) (e.continuousLinearMap (RingHom.id ℝ) t)
    (fun y ↦ (f ⟨y, q y⟩).2) =ᶠ[𝓝 x] (fun y ↦ ∫ a, Φ (a, y) ∂μ) := by
  intro t f
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hey
  have hp := integrable_of_continuousOn_product_section μ hΦ hey
  exact bilinear_trivialization_integral_eq e x y hey (q y) μ (fun a ↦ Φ (a, y)) hp (hq y)

omit hTG hCG hT hS in
private theorem contMDiffOn_cotangentPairing_in_trivialization
    (h : SmoothCotangentMetric (n := n) (M := M)) (x : M) :
    let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
    let E := CotangentFiber (n := n) (M := M)
    let F := CotangentModel n
    letI : ∀ y, IsNormableSpace ℝ (E y) := fun y ↦
      (VectorBundle.continuousLinearEquivAt ℝ F E y).isNormableSpace
    let e := trivializationAt F E x
    let L := cotangentLiftLinearMap IG (G := G) (n := n) (M := M)
    let Φ (p : G × M) : F →L[ℝ] F →L[ℝ] ℝ :=
      (h.inner (p.1 • p.2)).bilinearComp
        ((L p.1 p.2).toContinuousLinearMap.comp (e.symmL ℝ p.2))
        ((L p.1 p.2).toContinuousLinearMap.comp (e.symmL ℝ p.2))
    ContMDiffOn (IG.prod I) 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞ Φ (univ ×ˢ e.baseSet) := by
  intro I E F e L Φ
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  -- Finite-dimensional operator coordinates are smooth once all scalar evaluations are smooth.
  have hclm {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      {f : G × M → F →L[ℝ] W} {s : Set (G × M)}
      (hf : ∀ v, ContMDiffOn (IG.prod I) 𝓘(ℝ, W) ∞ (fun p ↦ f p v) s) :
      ContMDiffOn (IG.prod I) 𝓘(ℝ, F →L[ℝ] W) ∞ f s := by
    let d := Module.finrank ℝ F
    let e₁ : F ≃L[ℝ] (Fin d → ℝ) :=
      ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
    let e₂ := (e₁.arrowCongr (1 : W ≃L[ℝ] W)).trans
      (ContinuousLinearEquiv.piRing (Fin d))
    rw [← Function.id_comp f, ← e₂.symm_comp_self]
    exact e₂.symm.contDiff.contMDiff.comp_contMDiffOn
      (contMDiffOn_pi_module_iff.mpr fun i ↦ hf _)
  apply hclm
  intro u
  apply hclm
  intro v
  have hvectors (w : F) : ContMDiffOn (IG.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun p : G × M ↦ (⟨p.1 • p.2,
        L p.1 p.2 (e.symmL ℝ p.2 w)⟩ : TotalSpace F E)) (univ ×ˢ e.baseSet) := by
    have hw : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
        (fun y ↦ (⟨y, e.symmL ℝ y w⟩ : TotalSpace F E)) e.baseSet := by
      apply (e.contMDiffOn_section_iff e.open_baseSet (subset_rfl)).mpr
      apply (contMDiffOn_const (c := w)).congr
      intro y hy
      simp only [e.symmL_apply hy, e.apply_mk_symm hy]
    change ContMDiffOn (IG.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun p : G × M ↦ p.1 • (⟨p.2, e.symmL ℝ p.2 w⟩ : TotalSpace F E))
      (univ ×ˢ e.baseSet)
    exact contMDiff_smul.comp_contMDiffOn
      (contMDiffOn_fst.prodMk (hw.comp contMDiffOn_snd
        (fun p (hp : p ∈ (univ : Set G) ×ˢ e.baseSet) ↦ hp.2)))
  have hb : ContMDiff (IG.prod I) I ∞ (fun p : G × M ↦ p.1 • p.2) :=
    contMDiff_smul
  have hpair : ContMDiffOn (IG.prod I) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : G × M ↦ (⟨p.1 • p.2, Φ p u v⟩ :
        TotalSpace ℝ (Bundle.Trivial M ℝ))) (univ ×ˢ e.baseSet) :=
    (h.contMDiff.comp hb).contMDiffOn.clm_bundle_apply₂ (hvectors u) (hvectors v)
  intro p hp
  have heval := (contMDiffWithinAt_totalSpace_iff.mp (hpair p hp)).2
  simpa using heval

omit hTG hT hS in
private theorem contMDiff_averagedCotangentPairing
    [MeasurableSpace G] [BorelSpace G]
    (h : SmoothCotangentMetric (n := n) (M := M)) (μ : Measure G) [IsFiniteMeasure μ]
    (q : ∀ x : M, CotangentFiber (n := n) x →L[ℝ] CotangentFiber (n := n) x →L[ℝ] ℝ)
    (hq : ∀ (x : M) (ξ η : CotangentFiber (n := n) x), q x ξ η =
      ∫ a : G, h.inner (a • x) (cotangentLiftLinearMap IG a x ξ)
        (cotangentLiftLinearMap IG a x η) ∂μ) :
    let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
    let F := CotangentModel n
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) x (q x)) := by
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
  let E := CotangentFiber (n := n) (M := M)
  let F := CotangentModel n
  let : ∀ x, IsNormableSpace ℝ (E x) := fun x ↦
    (VectorBundle.continuousLinearEquivAt ℝ F E x).isNormableSpace
  let L := cotangentLiftLinearMap IG (G := G) (n := n) (M := M)
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  change ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) x (q x))
  intro x
  let e := trivializationAt F E x
  let t := trivializationAt ℝ (Bundle.Trivial M ℝ) x
  let d := e.continuousLinearMap (RingHom.id ℝ) t
  let f := e.continuousLinearMap (RingHom.id ℝ) d
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  let Φ (p : G × M) : F →L[ℝ] F →L[ℝ] ℝ :=
    (h.inner (p.1 • p.2)).bilinearComp
      ((L p.1 p.2).toContinuousLinearMap.comp (e.symmL ℝ p.2))
      ((L p.1 p.2).toContinuousLinearMap.comp (e.symmL ℝ p.2))
  have hΦ : ContMDiffOn (IG.prod I) 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞
      Φ (univ ×ˢ e.baseSet) := contMDiffOn_cotangentPairing_in_trivialization IG h x
  have hlocal := contMDiffAt_integral_of_compact_manifold IG μ e.open_baseSet hx hΦ
  -- Evaluation commutes with integration in each local trivialization.
  have hxF : x ∈ f.baseSet := ⟨hx, hx, by simp [t]⟩
  have hsection := f.contMDiffAt_section_iff (IB := I) (n := ∞) (s := q) hxF
  have hcoordinates := eventuallyEq_bilinear_trivialization_integral e x hx μ q Φ
    hΦ.continuousOn (fun y u v ↦ hq y (e.symmL ℝ y u) (e.symmL ℝ y v))
  exact hsection.mpr (hlocal.congr_of_eventuallyEq hcoordinates)

-- The original geometric hypotheses are kept, with no condition on the group-model dimension.

omit hTG in
include hCG hG hM hT hS in
/-- A smooth cotangent metric invariant under the given original inverse-differential action. -/
theorem exists_invariant_smoothCotangentMetric_of_compact_action :
    ∃ h : SmoothCotangentMetric (n := n) (M := M),
      ∀ (g : G) (x : M) (ξ η : CotangentFiber (n := n) x),
        h.inner (g • x)
            (cotangentDiffeomorphMap
              (Diffeomorph.smul (M := M) IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ g)
              ⟨x, ξ⟩).snd
            (cotangentDiffeomorphMap
              (Diffeomorph.smul (M := M) IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ g)
              ⟨x, η⟩).snd = h.inner x ξ η := by
  /- Average the original lifted scalar pairing, then prove smoothness in native local
  Hom coordinates. The same total-space action law and right Haar invariance give the
  final invariance identity; the original cotangent topology is retained throughout. -/
  classical
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
  let E := CotangentFiber (n := n) (M := M)
  let F := CotangentModel n
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  let : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let : μ.IsMulRightInvariant := ⟨fun g ↦
    Measure.isHaarMeasure_eq_of_isProbabilityMeasure (μ.map (· * g)) μ⟩
  obtain ⟨h⟩ := SmoothCotangentMetric.nonempty (n := n) (M := M)
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let L := cotangentLiftLinearMap IG (G := G) (n := n) (M := M)
  have hlift (g : G) (x : M) (ξ : E x) :
      (g • (⟨x, ξ⟩ : TotalSpace F E)) = ⟨g • x, L g x ξ⟩ := rfl
  let P (g : G) (x : M) (ξ η : E x) : ℝ := h.inner (g • x) (L g x ξ) (L g x η)
  -- Smoothness is checked on the original bundle, with both vectors over the same moving base.
  have hp (x : M) (ξ η : E x) : Continuous (fun g : G ↦ P g x ξ η) := by
    have hξ : ContMDiff IG (I.prod 𝓘(ℝ, F)) ∞
        (fun g : G ↦ (⟨g • x, L g x ξ⟩ : TotalSpace F E)) := by
      change ContMDiff IG (I.prod 𝓘(ℝ, F)) ∞
        (fun g : G ↦ g • (⟨x, ξ⟩ : TotalSpace F E))
      exact contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)
    have hη : ContMDiff IG (I.prod 𝓘(ℝ, F)) ∞
        (fun g : G ↦ (⟨g • x, L g x η⟩ : TotalSpace F E)) := by
      change ContMDiff IG (I.prod 𝓘(ℝ, F)) ∞
        (fun g : G ↦ g • (⟨x, η⟩ : TotalSpace F E))
      exact contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)
    have hb : ContMDiff IG I ∞ (fun g : G ↦ g • x) :=
      contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)
    have hs : ContMDiff IG (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun g : G ↦ (⟨g • x, P g x ξ η⟩ : TotalSpace ℝ (Bundle.Trivial M ℝ))) :=
      (h.contMDiff.comp hb).clm_bundle_apply₂ hξ hη
    apply continuous_iff_continuousAt.mpr
    intro g
    have hc := (contMDiffAt_totalSpace_iff.mp (hs g)).2.continuousAt
    simpa using hc
  have hint (x : M) (ξ η : E x) : Integrable (fun g : G ↦ P g x ξ η) μ :=
    (hp x ξ η).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let : ∀ x, FiniteDimensional ℝ (E x) := fun x ↦
    (VectorBundle.continuousLinearEquivAt ℝ F E x).symm.toLinearEquiv.finiteDimensional
  let : ∀ x, IsNormableSpace ℝ (E x) := fun x ↦
    (VectorBundle.continuousLinearEquivAt ℝ F E x).isNormableSpace
  let bilinear (x : M) (g : G) : E x →ₗ[ℝ] E x →ₗ[ℝ] ℝ :=
    (ContinuousLinearMap.coeLM ℝ).comp
      ((h.inner (g • x)).bilinearComp (L g x).toContinuousLinearMap
        (L g x).toContinuousLinearMap).toLinearMap
  have hexists (x : M) : ∃ q : E x →L[ℝ] E x →L[ℝ] ℝ,
      ∀ u v, q u v = ∫ a, P a x u v ∂μ :=
    exists_integral_bilinear_form μ (bilinear x) (hint x)
  choose q hq using hexists
  have hsymm (x : M) (ξ η : E x) : q x ξ η = q x η ξ := by
    rw [hq, hq]
    exact integral_congr_ae (.of_forall fun g ↦ h.symm _ _ _)
  have hpos (x : M) (ξ : E x) (hξ : ξ ≠ 0) : 0 < q x ξ ξ := by
    have hinj (g : G) : L g x ξ ≠ 0 := by
      intro hz
      have heq : g • (⟨x, ξ⟩ : TotalSpace F E) = g • (⟨x, 0⟩ : TotalSpace F E) := by
        rw [hlift, hlift, hz, map_zero]
      exact hξ (TotalSpace.mk_injective x ((MulAction.injective g) heq))
    have hpositive (g : G) : 0 < P g x ξ ξ := h.pos _ _ (hinj g)
    rw [hq]
    exact integral_pos_of_integrable_nonneg_ne_zero (hp x ξ ξ) (hint x ξ ξ)
      (fun g ↦ (hpositive g).le) (hpositive 1).ne'
  have hsmooth := contMDiff_averagedCotangentPairing IG h μ q hq
  have hbounded (x : M) : Bornology.IsVonNBounded ℝ {v : E x | q x v v < 1} :=
    isVonNBounded_positiveForm_of_model
      (VectorBundle.continuousLinearEquivAt ℝ F E x) (q x) (hpos x)
  let hInvariant : SmoothCotangentMetric (n := n) (M := M) :=
    { inner := q
      symm := hsymm
      pos := hpos
      isVonNBounded := hbounded
      contMDiff := hsmooth }
  refine ⟨hInvariant, ?_⟩
  intro g x ξ η
  change q (g • x) (L g x ξ) (L g x η) = q x ξ η
  rw [hq, hq]
  apply pairing_integral_right_invariant μ _ _ g
  intro a
  exact pairing_congr_of_totalSpaceMk_eq (fun y u v ↦ h.inner y u v)
    ((mul_smul a g (⟨x, ξ⟩ : TotalSpace F E)).symm)
    ((mul_smul a g (⟨x, η⟩ : TotalSpace F E)).symm)

end AtiyahSinger
