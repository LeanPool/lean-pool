/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.NativeAtlasDifferentialOperator
public import LeanPool.AtiyahSinger.Geometry.AtlasComplexConnection
public import LeanPool.AtiyahSinger.Geometry.ComplexConnection

/-!
# The original native connection in its original atlas

Public module ID: M1304.

A01: over a Hausdorff smooth manifold, every supplied smooth complex native
connection admits local connection forms in the atlas of that same bundle.
Their d + Gamma action agrees with the
native connection on every original smooth section and tangent vector.
The section equivalence preserves all fiber values. This is the standard local
connection-form description underlying SG III.2, p.170, (2.1), not an assumption
that two independently selected higher-derivative families agree.

Only existence is asserted: coefficients outside valid chart domains have no
mathematical meaning and need not be unique. The theorem does not select a new
connection on the original bundle or alter its topology or smooth structure.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle
open scoped Manifold ContDiff


attribute [local instance] complexBundleRealNormedSpace vectorBundle_real_of_complex
  contMDiffVectorBundle_real_of_complex

variable {n r : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : M → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  [IsSmoothComplexBundle (n := n) (r := r) E]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hT : T2Space M] [hSC : SecondCountableTopology M]

local notation "I" => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
local notation "H" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℂ (Fin r)

omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] hT hSC in
/-- A native frame sends a differentiable section to differentiable coordinates. -/
theorem native_frame_coordinates_mdifferentiableAt
    (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
    (σ : ∀ x, E x) (x : M) (hx : x ∈ e.baseSet)
    (hσ : MDifferentiableAt I ((I).prod 𝓘(ℝ, F))
      (fun y ↦ (⟨y, σ y⟩ : TotalSpace F E)) x) :
    MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ e.continuousLinearMapAt ℝ y (σ y)) x := by
  apply ((e.mdifferentiableAt_section_iff I σ hx).mp hσ).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact e.continuousLinearMapAt_apply_of_mem ℝ hy (σ y)

omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] hT hSC in
private theorem native_atlas_section_contMDiff
    (u : letI := ComplexBundle.modelTopology F E
      (nativeSmoothComplexBundleAtlas (n := n) (r := r) E).smoothSections) :
    ContMDiff I ((I).prod 𝓘(ℝ, F)) ∞ (fun y ↦ (⟨y, u.val y⟩ : TotalSpace F E)) := by
  intro x
  let t := trivializationAt F E x
  have ht : x ∈ t.baseSet := mem_baseSet_trivializationAt F E x
  have hu := (isSmoothSection_nativeSmoothComplexBundleAtlas_iff
    (n := n) (r := r) E u.val).mp u.property
  exact (t.contMDiffAt_section_iff ht).mpr
    ((hu t inferInstance).contMDiffAt (t.open_baseSet.mem_nhds ht))

omit hT hSC in
/-- Atlas coordinates agree locally with the corresponding native frame. -/
theorem native_atlas_section_coordinates_eventuallyEq
    (c : OpenPartialHomeomorph M H) (hc : c ∈ atlas H M)
    (i : letI := ComplexBundle.modelTopology F E
      (nativeSmoothComplexBundleAtlas (n := n) (r := r) E).Index)
    (u : ∀ y, E y) (x : M) (hx : x ∈ c.source ∩ i.val.baseSet) :
    letI := ComplexBundle.modelTopology F E
    letI : MemTrivializationAtlas i.val := i.property
    atlasSectionInChart (nativeSmoothComplexBundleAtlas (n := n) (r := r) E) c i u =ᶠ[nhds (c x)]
      (fun z ↦ i.val.continuousLinearMapAt ℝ (c.symm z) (u (c.symm z))) := by
  let := ComplexBundle.modelTopology F E
  let e := i.val
  let := i.property
  have hsymm := contMDiffAt_symm_of_mem_maximalAtlas
    («I» := I) (n := ∞) (IsManifold.subset_maximalAtlas hc) (c.map_source hx.1)
  have hnear := hsymm.continuousAt.preimage_mem_nhds (by
    rw [c.left_inv hx.1]
    exact e.open_baseSet.mem_nhds hx.2)
  filter_upwards [hnear] with z hz
  change (e ⟨c.symm z, u (c.symm z)⟩).2 = e.continuousLinearMapAt ℝ (c.symm z) (u (c.symm z))
  exact (e.continuousLinearMapAt_apply_of_mem ℝ hz _).symm

omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] hT hSC in
/-- Differentiation of native frame coordinates defines a connection on the frame domain. -/
theorem nativeFrameFlat_isCovariantDerivative
    (e : Trivialization F (π F E)) [MemTrivializationAtlas e] :
    IsCovariantDerivativeOn F
      (fun σ x ↦ (e.symmL ℝ x).comp (mvfderiv I (fun y ↦ e.continuousLinearMapAt ℝ y (σ y)) x))
      e.baseSet := by
  let coordinates (σ : ∀ x, E x) (x : M) : F := e.continuousLinearMapAt ℝ x (σ x)
  let flat (σ : ∀ x, E x) (x : M) : TangentSpace I x →L[ℝ] E x :=
    (e.symmL ℝ x).comp (mvfderiv I (coordinates σ) x)
  change IsCovariantDerivativeOn F flat e.baseSet
  have hcoordinateDiff := native_frame_coordinates_mdifferentiableAt (n := n) (r := r) e
  constructor
  · intro σ τ x hσ hτ hx
    have hσc := hcoordinateDiff σ x hx hσ
    have hτc := hcoordinateDiff τ x hx hτ
    have hsum : coordinates (σ + τ) = coordinates σ + coordinates τ := by
      funext y
      exact map_add (e.continuousLinearMapAt ℝ y) (σ y) (τ y)
    dsimp only [flat]
    rw [hsum, mvfderiv_add hσc hτc, ContinuousLinearMap.comp_add]
  · intro σ g x hσ hg hx
    have hσc := hcoordinateDiff σ x hx hσ
    have hsmul : coordinates (g • σ) = g • coordinates σ := by
      funext y
      exact map_smul (e.continuousLinearMapAt ℝ y) (g y) (σ y)
    dsimp only [flat]
    rw [hsmul, mvfderiv_smul hg hσc]
    ext v
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply,
      map_add, map_smul]
    change g x • e.symmL ℝ x (mvfderiv I (coordinates σ) x v) +
      mvfderiv I g x v • e.symmL ℝ x
        (e.continuousLinearMapAt ℝ x (σ x)) = _
    rw [e.symmL_continuousLinearMapAt hx]

private def frameDifferenceLinearMap
    (e : Trivialization F (π F E)) [MemTrivializationAtlas e] (x : M)
    (D : E x →L[ℝ] TangentSpace I x →L[ℝ] E x)
    (hD : ∀ (c : ℂ) (v : E x), D (c • v) = c • D v) : F →ₗ[ℂ] (H →L[ℝ] F) := {
  toFun := fun a ↦ (e.continuousLinearMapAt ℂ x).restrictScalars ℝ |>.comp
    (D (e.symmL ℂ x a))
  map_add' := by
    intro a b
    apply ContinuousLinearMap.ext
    intro v
    change e.continuousLinearMapAt ℂ x
        (D (e.symmL ℂ x (a + b)) v) =
      e.continuousLinearMapAt ℂ x (D (e.symmL ℂ x a) v) +
        e.continuousLinearMapAt ℂ x (D (e.symmL ℂ x b) v)
    rw [map_add, map_add]
    exact map_add (e.continuousLinearMapAt ℂ x) _ _
  map_smul' := by
    intro c a
    apply ContinuousLinearMap.ext
    intro v
    change e.continuousLinearMapAt ℂ x
      (D (e.symmL ℂ x (c • a)) v) =
        c • e.continuousLinearMapAt ℂ x
          (D (e.symmL ℂ x a) v)
    rw [map_smul, hD]
    exact map_smul (e.continuousLinearMapAt ℂ x) c _ }

include hT in
omit [IsSmoothComplexBundle (n := n) (r := r) E] hSC in
private theorem contMDiffAt_covariantDerivative_of_contMDiffOn
    (covE : CovariantDerivative I F E)
    (hcovE : CovariantDerivative.ContMDiffCovariantDerivative covE ∞)
    (s : ∀ x, E x) {U : Set M} (hU : IsOpen U)
    (hs : ∀ x ∈ U, ContMDiffAt I ((I).prod 𝓘(ℝ, F)) ∞
      (fun y ↦ (⟨y, s y⟩ : TotalSpace F E)) x)
    {x : M} (hx : x ∈ U) :
    ContMDiffAt I ((I).prod 𝓘(ℝ, H →L[ℝ] F)) ∞
      (fun y ↦ (⟨y, covE s y⟩ :
        TotalSpace (H →L[ℝ] F) (fun z ↦ TangentSpace I z →L[ℝ] E z))) x := by
  obtain ⟨ψ, _, hψ⟩ := (SmoothBumpFunction.nhds_basis_tsupport («I» := I) x).mem_iff.mp
    (hU.mem_nhds hx)
  let σ := (ψ : M → ℝ) • s
  have hσ : ContMDiff I ((I).prod 𝓘(ℝ, F)) ∞
      (fun y ↦ (⟨y, σ y⟩ : TotalSpace F E)) := by
    exact ContMDiffOn.smul_section_of_tsupport ψ.contMDiff.contMDiffOn
      hU hψ (fun y hy ↦ (hs y hy).contMDiffWithinAt)
  have houtput := hcovE.contMDiff.contMDiff (by simpa using hσ.contMDiffOn)
  have houtputAt := (contMDiffOn_univ.mp houtput).contMDiffAt (x := x)
  apply houtputAt.congr_of_eventuallyEq
  filter_upwards [ψ.eventuallyEq_one.eventually_nhds, hU.mem_nhds hx]
    with y hψy hy
  congr 1
  apply (covE.isCovariantDerivativeOn (s := Set.univ)).congr_of_eventuallyEq
    ((hs y hy).mdifferentiableAt (by simp))
    (hσ.mdifferentiableAt (by simp)) Filter.univ_mem
  filter_upwards [hψy] with z hz
  change s z = (ψ : M → ℝ) z • s z
  rw [show (ψ : M → ℝ) z = 1 from hz, one_smul]

omit hT hSC in
private theorem contDiffAt_covariant_frame_column
    (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
    (c : OpenPartialHomeomorph M H) (hc : c ∈ atlas H M)
    (D : ∀ x, TangentSpace I x →L[ℝ] E x)
    (z : H) (hz : z ∈ c.target ∩ c.symm ⁻¹' e.baseSet)
    (hs : ContMDiffAt I ((I).prod 𝓘(ℝ, H →L[ℝ] F)) ∞
      (fun y ↦ (⟨y, D y⟩ : TotalSpace (H →L[ℝ] F)
        (fun w ↦ TangentSpace I w →L[ℝ] E w))) (c.symm z)) :
    ContDiffAt ℝ ∞ (fun w : H ↦ (e.continuousLinearMapAt ℝ (c.symm w)).comp
      ((D (c.symm w)).comp (show H →L[ℝ] TangentSpace I (c.symm w) from
        mfderiv I I c.symm w))) z := by
  let x := c.symm z
  let e₀ := trivializationAt F E x
  let t₀ := trivializationAt H (TangentSpace I) x
  have he₀ : x ∈ e₀.baseSet := mem_baseSet_trivializationAt F E x
  have ht₀ : x ∈ t₀.baseSet := mem_baseSet_trivializationAt H (TangentSpace I) x
  have hsymm := contMDiffAt_symm_of_mem_maximalAtlas
    («I» := I) (n := ∞) (IsManifold.subset_maximalAtlas hc) hz.1
  have hout := ((contMDiffAt_hom_bundle _).mp hs).2
  have hchange := contMDiffAt_coordChangeL (IB := I) (n := ∞) he₀ hz.2
  have hderivative := hsymm.mfderiv_const (m := ∞) (by simp)
  have hproduct := (hchange.comp z hsymm).clm_comp
    ((hout.comp z hsymm).clm_comp hderivative)
  apply (contMDiffAt_iff_contDiffAt.mp hproduct).congr_of_eventuallyEq
  have hnear := hsymm.continuousAt.preimage_mem_nhds
    (((e₀.open_baseSet.inter t₀.open_baseSet).inter e.open_baseSet).mem_nhds
      ⟨⟨he₀, ht₀⟩, hz.2⟩)
  filter_upwards [hnear] with w hw
  apply ContinuousLinearMap.ext
  intro v
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    TangentBundle.symmL_model_space, Function.comp_def]
  change e.continuousLinearMapAt ℝ (c.symm w)
    (D (c.symm w)
      (mfderiv I I c.symm w v)) =
        e₀.coordChangeL ℝ e (c.symm w)
          (e₀.continuousLinearMapAt ℝ (c.symm w)
            (D (c.symm w)
              (t₀.symmL ℝ (c.symm w) (t₀.continuousLinearMapAt ℝ (c.symm w)
                (mfderiv I I c.symm w v)))))
  rw [t₀.symmL_continuousLinearMapAt hw.1.2]
  rw [e₀.coordChangeL_apply e ⟨hw.1.1, hw.2⟩]
  rw [e.continuousLinearMapAt_apply_of_mem ℝ hw.2,
    e₀.continuousLinearMapAt_apply_of_mem ℝ hw.1.1,
    e₀.symm_apply_apply_mk hw.1.1]

omit hT hSC in
/-- Chart differentiation computes the native derivative of locally matching coordinates. -/
theorem fderiv_in_chart_of_eventuallyEq (c : OpenPartialHomeomorph M H)
    (hc : c ∈ atlas H M) (x : M) (hx : x ∈ c.source) {g : H → F} {f : M → F}
    (heq : g =ᶠ[nhds (c x)] (fun z ↦ f (c.symm z))) (hu : MDifferentiableAt I 𝓘(ℝ, F) f x)
    (v : TangentSpace I x) :
    fderiv ℝ g (c x) (mfderiv I I c x v) = mvfderiv I f x v := by
  have hchart := mdifferentiable_of_mem_atlas («I» := I) hc
  have hc' := hchart.mdifferentiableAt_symm (c.map_source hx)
  have hchain := mvfderiv_comp («I» := I) (I' := I) (c x)
    (by simpa only [c.left_inv hx] using hu) hc'
  have hlocal : fderiv ℝ (g) (c x) =
      (mvfderiv I (f) x).comp (mfderiv I I c.symm (c x)) := by
    rw [heq.fderiv_eq]
    rw [mvfderiv_eq_fderiv, c.left_inv hx] at hchain
    exact hchain
  rw [hlocal]
  change (mvfderiv I (f) x)
    (((mfderiv I I c.symm (c x)).comp (mfderiv I I c x)) v) = _
  rw [hchart.symm_comp_deriv hx]
  rfl

include hT in
-- Human-verified.
-- - Smooth complex connections. The review covers the theorem statement and its documented
--   mathematical correspondence.
-- - General smooth complex connections on the given coefficient bundle. The review covers the
--   theorem statement and its documented mathematical correspondence.
omit hSC in
/-- The given native complex connection has connection forms with the same original action. -/
theorem exists_atlasComplexConnection_native
    (covE : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℂ (Fin r)) E)
    (hcovE : CovariantDerivative.ContMDiffCovariantDerivative covE ∞)
    (hcomplex : IsComplexLinearConnectionOn (n := n) (r := r) E covE) :
    letI := ComplexBundle.modelTopology (EuclideanSpace ℂ (Fin r)) E
    ∃ covA : AtlasComplexConnection (nativeSmoothComplexBundleAtlas (n := n) (r := r) E),
      ∀ (u : smoothSections (n := n) (r := r) E) (x : M)
        (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x),
        covA.covariantDerivative
          ((nativeSmoothSectionLinearEquiv (n := n) (r := r) E).symm u) x v =
          covE u.val x v := by
  /- Stage 1: fix an original manifold chart and original native bundle frame.
  Apply covE to the local frame vectors using smooth supported extensions near
  each point. The native connection axioms give locality, so the resulting
  coefficients do not depend on the extension. Their tangent argument is real
  linear and hcomplex makes the fiber argument complex linear. The finite
  dimensional models give continuous linear maps in both arguments.
  Stage 2: subtract frame differentiation from covE. The real Leibniz terms
  cancel, so the difference is tensorial. Its values on the local constant
  frame sections and hcomplex identify a complex-linear fiber map. Its finite
  frame expansion gives the usual d + Gamma formula. Supported extensions
  and hcovE prove smoothness in the genuine native Hom/tangent coordinates.
  Total native chart functions merely give arbitrary values outside valid
  chart/frame domains. The section equivalence changes no fiber values.
  Stage 3: on chart overlaps both local expressions equal covE on the same
  original section and tangent vector. They therefore satisfy the atlas
  compatibility field. Its chosen-chart derivative consequently equals covE
  everywhere. The argument also covers rank zero and the empty base. -/
    classical
    let := ComplexBundle.modelTopology F E
    let A := nativeSmoothComplexBundleAtlas (n := n) (r := r) E
    let e (i : A.Index) := i.val
    let (i : A.Index) : MemTrivializationAtlas (e i) := i.property
    -- First compare the native derivative with differentiation in one original frame.
    let coordinates (i : A.Index) (σ : ∀ x, E x) (x : M) : F :=
      (e i).continuousLinearMapAt ℝ x (σ x)
    let flat (i : A.Index) (σ : ∀ x, E x) (x : M) : TangentSpace I x →L[ℝ] E x :=
      ((e i).symmL ℝ x).comp (mvfderiv I (coordinates i σ) x)
    have hflat (i : A.Index) := nativeFrameFlat_isCovariantDerivative (n := n) (r := r) (e i)
    -- The difference is tensorial on the original open frame domain.
    let difference (i : A.Index) (x : M) : E x →L[ℝ] TangentSpace I x →L[ℝ] E x :=
      (covE.isCovariantDerivativeOn (s := (e i).baseSet)).difference (hflat i) x
    have hdifference (i : A.Index) (σ : ∀ x, E x) (x : M)
        (hx : x ∈ (e i).baseSet)
        (hσ : MDifferentiableAt I ((I).prod 𝓘(ℝ, F))
          (fun y ↦ (⟨y, σ y⟩ : TotalSpace F E)) x) :
        difference i x (σ x) = covE σ x - flat i σ x := by
      exact IsCovariantDerivativeOn.difference_apply _ _ hx hσ
    let localSection (i : A.Index) (a : F) (x : M) : E x := (e i).symmL ℂ x a
    have hlocalCoordinates (i : A.Index) (a : F) (x : M)
        (hx : x ∈ (e i).baseSet) :
        coordinates i (localSection i a) =ᶠ[nhds x] (fun _ ↦ a) := by
      filter_upwards [(e i).open_baseSet.mem_nhds hx] with y hy
      dsimp only [coordinates, localSection]
      rw [(e i).symmL_apply hy,
        (e i).continuousLinearMapAt_apply_of_mem ℝ hy,
        (e i).apply_mk_symm hy]
    have hlocalSmooth (i : A.Index) (a : F) (x : M)
        (hx : x ∈ (e i).baseSet) :
        ContMDiffAt I ((I).prod 𝓘(ℝ, F)) ∞
          (fun y ↦ (⟨y, localSection i a y⟩ : TotalSpace F E)) x := by
      apply ((e i).contMDiffAt_section_iff hx).mpr
      apply (contMDiffAt_const (c := a)).congr_of_eventuallyEq
      filter_upwards [(e i).open_baseSet.mem_nhds hx] with y hy
      change (e i ⟨y, (e i).symmL ℂ y a⟩).2 = a
      rw [(e i).symmL_apply hy, (e i).apply_mk_symm hy]
    have hflatLocal (i : A.Index) (a : F) (x : M)
        (hx : x ∈ (e i).baseSet) : flat i (localSection i a) x = 0 := by
      dsimp only [flat]
      have hd := (hlocalCoordinates i a x hx).mfderiv_eq («I» := I) (I' := 𝓘(ℝ, F))
      simp only [mvfderiv, hd, mfderiv_const, ContinuousLinearMap.comp_zero]
    have hdifferenceLocal (i : A.Index) (a : F) (x : M)
        (hx : x ∈ (e i).baseSet) :
        difference i x (localSection i a x) = covE (localSection i a) x := by
      rw [hdifference i (localSection i a) x hx
        ((hlocalSmooth i a x hx).mdifferentiableAt (by simp)), hflatLocal i a x hx,
        sub_zero]
    have hscalarMaps (i : A.Index) (x : M) (hx : x ∈ (e i).baseSet) (w : E x) :
        (e i).continuousLinearMapAt ℝ x w = (e i).continuousLinearMapAt ℂ x w :=
      ((e i).continuousLinearMapAt_apply_of_mem ℝ hx w).trans
        ((e i).continuousLinearMapAt_apply_of_mem ℂ hx w).symm
    have hcoordinateInverse (i : A.Index) (σ : ∀ x, E x) (x : M)
        (hx : x ∈ (e i).baseSet) :
        (e i).symmL ℂ x (coordinates i σ x) = σ x := by
      dsimp only [coordinates]
      rw [hscalarMaps i x hx, (e i).symmL_continuousLinearMapAt hx]
    -- Tensoriality and complex linearity identify the whole fiber map from its frame values.
    have hdifferenceComplex (i : A.Index) (x : M) (hx : x ∈ (e i).baseSet)
        (c : ℂ) (w : E x) : difference i x (c • w) = c • difference i x w := by
      let a := (e i).continuousLinearMapAt ℂ x w
      have ha : localSection i a x = w := (e i).symmL_continuousLinearMapAt hx w
      have hca : localSection i (c • a) = c • localSection i a := by
        funext y
        exact (e i).symmL ℂ y |>.map_smul c a
      have hcaValue : localSection i (c • a) x = c • w := by rw [hca, Pi.smul_apply, ha]
      rw [← hcaValue, hdifferenceLocal i (c • a) x hx, ← ha,
        hdifferenceLocal i a x hx]
      ext v
      rw [hca]
      exact hcomplex (localSection i a) x
        ((hlocalSmooth i a x hx).mdifferentiableAt (by simp)) (Set.mem_univ x) c v
    let fiberDifference (i : A.Index) (x : M) (hx : x ∈ (e i).baseSet) :=
      frameDifferenceLinearMap (n := n) (r := r) (e i) x (difference i x)
        (hdifferenceComplex i x hx)
    let column (c : OpenPartialHomeomorph M H) (i : A.Index) (a : Fin r) (z : H) :
        H →L[ℝ] F :=
      ((e i).continuousLinearMapAt ℝ (c.symm z)).comp
        ((covE (localSection i (EuclideanSpace.single a 1)) (c.symm z)).comp
          (mfderiv I I c.symm z))
    let Γ (c : OpenPartialHomeomorph M H) (i : A.Index) (z : H) :
        H →L[ℝ] (F →L[ℂ] F) :=
      ∑ a : Fin r,
        ((ContinuousLinearMap.smulRightL ℂ F F (EuclideanSpace.proj a)).restrictScalars ℝ).comp
          (column c i a z)
    have hΓaction (c : OpenPartialHomeomorph M H) (hc : c ∈ atlas H M)
        (i : A.Index) (σ : ∀ x, E x) (x : M)
        (hx : x ∈ c.source ∩ (e i).baseSet) (v : TangentSpace I x) :
        Γ c i (c x) (mfderiv I I c x v) (coordinates i σ x) =
          (e i).continuousLinearMapAt ℝ x (difference i x (σ x) v) := by
      let w : H := mfderiv I I c x v
      change Γ c i (c x) w (coordinates i σ x) = _
      let L := fiberDifference i x hx.2
      have hchart := mdifferentiable_of_mem_atlas («I» := I) hc
      have hcolumn (a : Fin r) :
          column c i a (c x) w = L (EuclideanSpace.single a 1) v := by
        dsimp only [column]
        rw [c.left_inv hx.1]
        change (e i).continuousLinearMapAt ℝ x
          (covE (localSection i (EuclideanSpace.single a 1)) x
            (((mfderiv I I c.symm (c x)).comp (mfderiv I I c x)) v)) = _
        rw [hchart.symm_comp_deriv hx.1]
        change (e i).continuousLinearMapAt ℝ x
          (covE (localSection i (EuclideanSpace.single a 1)) x v) =
            (e i).continuousLinearMapAt ℂ x
              (difference i x (localSection i (EuclideanSpace.single a 1) x) v)
        rw [hdifferenceLocal i (EuclideanSpace.single a 1) x hx.2, hscalarMaps i x hx.2]
      have hsum := congrArg L ((EuclideanSpace.basisFun (Fin r) ℂ).sum_repr
        (coordinates i σ x))
      simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr] at hsum
      let v₀ : H := v
      have heval := congrArg (fun f : H →L[ℝ] F ↦ f v₀) hsum
      change (∑ a : Fin r, coordinates i σ x a • L (EuclideanSpace.single a 1)) v₀ =
        (L (coordinates i σ x)) v₀ at heval
      simp only [sum_apply, smul_apply] at heval
      dsimp only [Γ]
      simp only [sum_apply, ContinuousLinearMap.comp_apply]
      change (∑ a : Fin r, coordinates i σ x a •
        column c i a (c x) w) = _
      simp only [hcolumn]
      rw [heval]
      change (e i).continuousLinearMapAt ℂ x
        (difference i x ((e i).symmL ℂ x (coordinates i σ x)) v) = _
      rw [hcoordinateInverse i σ x hx.2, hscalarMaps i x hx.2]
    -- Local frame vectors may be globalized near a point under the original T2 hypothesis.
    have hlocalCovSmooth (i : A.Index) (a : F) (x : M) (hx : x ∈ (e i).baseSet) :=
      contMDiffAt_covariantDerivative_of_contMDiffOn (n := n) (r := r) covE hcovE (localSection i a)
        (e i).open_baseSet (fun y hy ↦ hlocalSmooth i a y hy) hx
    have hcolumnSmooth (c : OpenPartialHomeomorph M H) (hc : c ∈ atlas H M)
        (i : A.Index) (a : Fin r) (z : H)
        (hz : z ∈ c.target ∩ c.symm ⁻¹' (e i).baseSet) : ContDiffAt ℝ ∞ (column c i a) z :=
      contDiffAt_covariant_frame_column (n := n) (r := r) (e i) c hc
        (covE (localSection i (EuclideanSpace.single a 1)))
        z hz (hlocalCovSmooth i (EuclideanSpace.single a 1) (c.symm z) hz.2)
    have hΓsmooth (c : OpenPartialHomeomorph M H) (hc : c ∈ atlas H M)
        (i : A.Index) :
        ContDiffOn ℝ ∞ (Γ c i) (c.target ∩ c.symm ⁻¹' (A.chart i).baseSet) := by
      intro z hz
      have hs : ContDiffAt ℝ ∞ (Γ c i) z := by
        apply ContDiffAt.sum
        intro a _
        exact contDiffAt_const.clm_comp (hcolumnSmooth c hc i a z hz)
      exact hs.contDiffWithinAt
    -- The identity section equivalence gives the same native smooth section and first jet.
    have hnativeSmooth := native_atlas_section_contMDiff (n := n) (r := r) (E := E)
    have hatlasCoordinates (c : OpenPartialHomeomorph M H) (hc : c ∈ atlas H M)
        (i : A.Index) (u : A.smoothSections) (x : M) (hx : x ∈ c.source ∩ (e i).baseSet) :=
      native_atlas_section_coordinates_eventuallyEq (n := n) (r := r) c hc i u.val x hx
    have hchartDerivative (c : OpenPartialHomeomorph M H) (hc : c ∈ atlas H M)
        (i : A.Index) (u : A.smoothSections) (x : M)
        (hx : x ∈ c.source ∩ (e i).baseSet) (v : TangentSpace I x) :
        fderiv ℝ (atlasSectionInChart A c i u.val) (c x) (mfderiv I I c x v) =
          mvfderiv I (coordinates i u.val) x v :=
      fderiv_in_chart_of_eventuallyEq (n := n) (r := r) c hc x hx.1
        (hatlasCoordinates c hc i u x hx)
        (native_frame_coordinates_mdifferentiableAt (n := n) (r := r) (e i)
          u.val x hx.2 ((hnativeSmooth u).mdifferentiableAt (by simp))) v
    -- The local formula is the supplied connection, so all overlap comparisons share it.
    have hexpression (c : OpenPartialHomeomorph M H) (hc : c ∈ atlas H M)
        (i : A.Index) (u : A.smoothSections) (x : M)
        (hx : x ∈ c.source ∩ (A.chart i).baseSet) (v : TangentSpace I x) :
        atlasConnectionExpression A c i (Γ c i) u x hx.2 v = covE u.val x v := by
      have hvalue : atlasSectionInChart A c i u.val (c x) = coordinates i u.val x := by
        exact (hatlasCoordinates c hc i u x hx).self_of_nhds.trans
          (congrArg (coordinates i u.val) (c.left_inv hx.1))
      have hd : (e i).continuousLinearMapAt ℝ x (difference i x (u.val x) v) =
          (e i).continuousLinearMapAt ℝ x (covE u.val x v) -
            mvfderiv I (coordinates i u.val) x v := by
        rw [hdifference i u.val x hx.2 ((hnativeSmooth u).mdifferentiableAt (by simp)),
          sub_apply, map_sub]
        change _ - (e i).continuousLinearMapAt ℝ x
          ((e i).symmL ℝ x (mvfderiv I (coordinates i u.val) x v)) = _
        rw [(e i).continuousLinearMapAt_symmL hx.2]
      let correction : F := Γ c i (c x) (mfderiv I I c x v)
        (atlasSectionInChart A c i u.val (c x))
      have hcorrection : correction =
          (e i).continuousLinearMapAt ℝ x (difference i x (u.val x) v) := by
        dsimp only [correction]
        rw [hvalue]
        exact hΓaction c hc i u.val x hx v
      apply (A.frameLinearEquiv i x hx.2).injective
      unfold atlasConnectionExpression
      rw [LinearEquiv.apply_symm_apply]
      change (EuclideanSpace.equiv (Fin r) ℂ)
        ((show F from fderiv ℝ (atlasSectionInChart A c i u.val) (c x) (mfderiv I I c x v)) +
          correction) =
          (EuclideanSpace.equiv (Fin r) ℂ) (e i ⟨x, covE u.val x v⟩).2
      rw [hchartDerivative c hc i u x hx v, hcorrection,
        ← (e i).continuousLinearMapAt_apply_of_mem ℝ hx.2]
      apply congrArg (EuclideanSpace.equiv (Fin r) ℂ)
      rw [hd]
      abel
    let covA : AtlasComplexConnection A := {
      connectionForm := Γ
      smooth_connectionForm := hΓsmooth
      compatible := by
        intro c d hc hd i j u x hx hy v
        exact (hexpression c hc i u x hx v).trans (hexpression d hd j u x hy v).symm }
    refine ⟨covA, ?_⟩
    intro u x v
    exact hexpression (chartAt H x) (chart_mem_atlas H x) (Classical.choose (A.covers x))
      ((nativeSmoothSectionLinearEquiv (n := n) (r := r) E).symm u) x
      ⟨mem_chart_source H x, Classical.choose_spec (A.covers x)⟩ v

end AtiyahSinger
