/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorChartCutoff
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalCutoff
public import LeanPool.AtiyahSinger.Analysis.ProductTensorSchwartzSlice

/-!
# Full joint Fourier coordinates of the associated horizontal action

Public module ID: M0167.

The associated tensor chart input has a full joint Schwartz output under the
amplified horizontal lift. Its support lies in the product of the base output
cutoff support and the sphere cutoff support. Each sphere-frame column equals
the specified horizontal family in the original output frame, with the output
cutoff included exactly once.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap Topology

private theorem exists_liftedProduct_schwartz_of_slice_support
    {n m r q : ℕ} (a : SymbolFunction n r q)
    (ha : IsSymbol Set.univ 1 a) (haK : HasCompactSupport a)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχK : HasCompactSupport χ)
    (w : 𝓢(EuclideanSpace ℝ (Fin (n + m)), EuclideanSpace ℂ (Fin r))) (hw : HasCompactSupport w)
    (A : Set (EuclideanSpace ℝ (Fin n))) (hA : tsupport a ⊆ A)
    (B : Set (EuclideanSpace ℝ (Fin m))) (hB : IsClosed B)
    (hzero : ∀ y ∉ B, ∀ x, w (EuclideanSpace.finAddEquivProd.symm (x, y)) = 0) :
    ∃ v : 𝓢(EuclideanSpace ℝ (Fin (n + m)), EuclideanSpace ℂ (Fin q)),
      (∀ z, quantize (liftedProductSymbol a χ) w z = v z) ∧
      tsupport v ⊆ EuclideanSpace.finAddEquivProd.symm '' (A ×ˢ B) := by
  let e := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)
  obtain ⟨v, hv, hs⟩ := exists_schwartz_quantize_liftedProductSymbol_of_hasCompactSupport
    a ha haK χ hχ hχK w hw
  have hsecond : tsupport v ⊆ (fun z ↦ (e z).2) ⁻¹' B := by
    apply closure_minimal _ (hB.preimage (continuous_snd.comp e.continuous))
    intro z hz
    by_contra hy
    have hslice (x : EuclideanSpace ℝ (Fin n)) :
        (0 : 𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin r))) x =
          w (e.symm (x, (e z).2)) := (hzero (e z).2 hy x).symm
    have hvalue := quantize_liftedProductSymbol_eq_slice a ha haK χ w
      (e z).2 0 hslice (e z).1
    rw [e.symm_apply_apply, hv, ← quantizeSchwartz_apply 1 a ha haK, map_zero, zero_apply,
      smul_zero] at hvalue
    exact hz hvalue
  refine ⟨v, hv, fun z hz ↦ ⟨e z, ⟨?_, hsecond hz⟩, e.symm_apply_apply z⟩⟩
  obtain ⟨y, hy, rfl⟩ := hs hz
  rw [e.apply_symm_apply]
  exact hA hy.1

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere

variable {n r a : ℕ} {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  (E : B → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin a)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a)) E]
  [IsSmoothComplexBundle (n := n) (r := a) E]
  {F : OrthogonalSphere r → Type*} [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)]
  [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
  (A : SmoothComplexBundleAtlas (n := r) F)
  (σ : EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F)

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)
local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "πS" => associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z

variable [T2Space B]

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Xp" => Fin n → ℝ


variable {a' : ℕ}
  (E' : B → Type*) [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace ℂ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a')) E')]
  [FiberBundle (EuclideanSpace ℂ (Fin a')) E']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a')) E']
  [IsSmoothComplexBundle (n := n) (r := a') E']

local notation "Y" => EuclideanSpace ℝ (Fin r)
local notation "XY" => EuclideanSpace ℝ (Fin (n + r))
local notation "V₀" => EuclideanSpace ℂ (Fin a)
local notation "V₁" => EuclideanSpace ℂ (Fin a')


omit [T2Space B] [(x : B) → NormedSpace ℂ (E' x)]
  [VectorBundle ℂ V₁ E'] [IsSmoothComplexBundle (n := n) (r := a') E'] in
private theorem exists_associatedSphereTensorHorizontalQuantization
    (L : PseudodifferentialPiece (n := n) (r := a) (q := a') E E' 1)
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A) (b : B)
    (hinput : L.chart.symm '' tsupport L.input.cutoff ⊆ (S.trivialization b).baseSet)
    (c : OpenPartialHomeomorph (OrthogonalSphere r) Y)
    (C : AtlasChartCutoff A c)
    (ρ : Y → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρK : HasCompactSupport ρ) :
    letI := modelTopology V₀ E
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    let Din := associatedSphereTensorChartCutoff S E A σ hσ b
      L.chart L.input hinput c C
    let α := zeroExtendedSymbol Set.univ L.output.cutoff L.symbol
    ∀ I : AT.smoothSections →ₗ[ℂ] 𝓢(XY, EuclideanSpace ℂ (Fin (a * A.rank C.frameIndex))),
      (∀ w z, I w z = Din.localizedFunction w z) →
      ∀ w : AT.smoothSections,
        ∃ v : 𝓢(XY, EuclideanSpace ℂ (Fin (a' * A.rank C.frameIndex))),
          (∀ z, quantize (liftedProductSymbol
            (fun x ξ ↦ tensorIdentitySymbolMap a a' (A.rank C.frameIndex) (α x ξ)) ρ)
              (I w) z = v z) ∧
          tsupport v ⊆ EuclideanSpace.finAddEquivProd.symm ''
            (tsupport L.output.cutoff ×ˢ tsupport C.cutoff) := by
  classical
  let := modelTopology V₀ E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let := associatedSphereChartedSpace S
  let e := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  let := linearModelChartedSpace e.symm Z
  let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
  let Din := associatedSphereTensorChartCutoff S E A σ hσ b L.chart L.input hinput c C
  let α := zeroExtendedSymbol Set.univ L.output.cutoff L.symbol
  let hα := isSymbol_zeroExtendedSymbol Set.univ isOpen_univ 1 L.output.cutoff
    L.output.smooth_cutoff L.output.compact_support (Set.subset_univ _) L.symbol L.isSymbol
  let hαK := hasCompactSupport_zeroExtendedSymbol Set.univ L.output.cutoff L.symbol
    L.output.compact_support
  dsimp only
  intro I hI w
  change AT.smoothSections →ₗ[ℂ] 𝓢(XY, EuclideanSpace ℂ (Fin (a * A.rank C.frameIndex))) at I
  change ∀ w z, I w z = Din.localizedFunction w z at hI
  let β : SymbolFunction n (a * A.rank C.frameIndex) (a' * A.rank C.frameIndex) :=
    fun x ξ ↦ tensorIdentitySymbolMap a a' (A.rank C.frameIndex) (α x ξ)
  have hβ : IsSymbol Set.univ 1 β := isSymbol_continuousLinearMap 1 α hα
    ((tensorIdentitySymbolMap a a' (A.rank C.frameIndex)).restrictScalars ℝ)
  have hβK : HasCompactSupport β :=
    hasCompactSupport_tensorIdentitySymbolMap (A.rank C.frameIndex) α hαK
  have hIK : HasCompactSupport (I w) := by
    apply Din.compact_support.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport Din.cutoff)
    intro z hz
    by_contra hout
    apply hz
    rw [hI]
    exact Din.localizedFunction_eq_zero_of_cutoff_eq_zero w z
      (image_eq_zero_of_notMem_tsupport hout)
  let amplify (f : X → EuclideanSpace ℂ (Fin a) →L[ℂ] EuclideanSpace ℂ (Fin a')) (ξ : X) :=
    tensorIdentitySymbolMap a a' (A.rank C.frameIndex) (f ξ)
  have hamplify : amplify 0 = 0 := funext fun _ ↦ map_zero _
  have hβout : tsupport β ⊆ tsupport L.output.cutoff :=
    (tsupport_comp_subset hamplify α).trans (tsupport_zeroExtendedSymbol_subset Set.univ _ _)
  have hzero (y : Y) (hy : y ∉ tsupport C.cutoff) (x : X) : I w (e.symm (x, y)) = 0 := by
    have hcut : Din.cutoff (e.symm (x, y)) = L.input.cutoff x * C.cutoff y := by
      change L.input.cutoff (e (e.symm (x, y))).1 * C.cutoff (e (e.symm (x, y))).2 = _
      rw [e.apply_symm_apply]
    have hzero : C.cutoff y = 0 := image_eq_zero_of_notMem_tsupport hy
    exact (hI w _).trans (Din.localizedFunction_eq_zero_of_cutoff_eq_zero w _
      (hcut.trans ((congrArg (L.input.cutoff x * ·) hzero).trans (mul_zero _))))
  obtain ⟨v, hv, hsupport⟩ := exists_liftedProduct_schwartz_of_slice_support β hβ hβK
    ρ hρ hρK (I w) hIK (tsupport L.output.cutoff) hβout
    (tsupport C.cutoff) (isClosed_tsupport C.cutoff) hzero
  exact ⟨v, hv, hsupport⟩

/-- Full joint quantization retains every original horizontal output column. -/
theorem exists_associatedSphereTensorHorizontalJointCutoff
    (L : PseudodifferentialPiece (n := n) (r := a) (q := a') E E' 1)
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A) (b : B)
    (hinput : L.chart.symm '' tsupport L.input.cutoff ⊆ (S.trivialization b).baseSet)
    (χ : B → ℝ) (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hχsupport : tsupport χ ⊆ (S.trivialization b).baseSet)
    (hχone : ∀ x ∈ L.chart.symm '' tsupport L.input.cutoff, χ x = 1)
    (c : OpenPartialHomeomorph (OrthogonalSphere r) Y)
    (hc : c ∈ atlas Y (OrthogonalSphere r)) (C : AtlasChartCutoff A c)
    (ρ : Y → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρK : HasCompactSupport ρ)
    (hρone : ∀ y ∈ tsupport C.cutoff, ρ y = 1) :
    letI := modelTopology V₀ E
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    let Din := associatedSphereTensorChartCutoff S E A σ hσ b
      L.chart L.input hinput c C
    let α := zeroExtendedSymbol Set.univ L.output.cutoff L.symbol
    ∀ I : AT.smoothSections →ₗ[ℂ] 𝓢(XY, EuclideanSpace ℂ (Fin (a * A.rank C.frameIndex))),
      (∀ w z, I w z = Din.localizedFunction w z) →
      ∀ w : AT.smoothSections,
        ∃ v : 𝓢(XY, EuclideanSpace ℂ (Fin (a' * A.rank C.frameIndex))),
          (∀ z, quantize (liftedProductSymbol
            (fun x ξ ↦ tensorIdentitySymbolMap a a' (A.rank C.frameIndex) (α x ξ)) ρ)
              (I w) z = v z) ∧
          tsupport v ⊆ EuclideanSpace.finAddEquivProd.symm ''
            (tsupport L.output.cutoff ×ˢ tsupport C.cutoff) ∧
          ∀ (y : Y) (hy : y ∈ tsupport C.cutoff) (x : B)
            (_hx : x ∈ L.chart.source) (_hf : x ∈ L.output.frame.baseSet)
            (j : Fin (A.rank C.frameIndex)) (i : Fin a'),
            let l := (C.cutoff y : ℂ) • (LinearMap.proj j).comp
              (A.frameLinearEquiv C.frameIndex (c.symm y) (C.support_subset hy).2).toLinearMap
            v (EuclideanSpace.finAddEquivProd.symm (L.chart x, y))
                (finProdFinEquiv (i, j)) =
              (L.output.frame ⟨x, TensorProduct.lid ℂ (E' x)
                (TensorProduct.map l LinearMap.id
                  ((associatedSphereTensorHorizontalFamily (a := a) S E A σ E' L hσ b χ
                    hχ hχsupport (c.symm y) w).val x))⟩).2 i := by
  classical
  let := modelTopology V₀ E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let := associatedSphereChartedSpace S
  let e := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  let := linearModelChartedSpace e.symm Z
  let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
  let Din := associatedSphereTensorChartCutoff S E A σ hσ b L.chart L.input hinput c C
  let α := zeroExtendedSymbol Set.univ L.output.cutoff L.symbol
  let hα := isSymbol_zeroExtendedSymbol Set.univ isOpen_univ 1 L.output.cutoff
    L.output.smooth_cutoff L.output.compact_support (Set.subset_univ _) L.symbol L.isSymbol
  let hαK := hasCompactSupport_zeroExtendedSymbol Set.univ L.output.cutoff L.symbol
    L.output.compact_support
  dsimp only
  intro I hI w
  change AT.smoothSections →ₗ[ℂ] 𝓢(XY, EuclideanSpace ℂ (Fin (a * A.rank C.frameIndex))) at I
  change ∀ w z, I w z = Din.localizedFunction w z at hI
  obtain ⟨v, hv, hsupport⟩ := exists_associatedSphereTensorHorizontalQuantization
    S E A σ E' L hσ b hinput c C ρ hρ hρK I hI w
  refine ⟨v, hv, hsupport, ?_⟩
  -- The actual tensor input columns are exactly the normalized original whole-sphere family.
  have hcutoff := exists_associatedSphereTensorHorizontalCutoff (a := a)
    S E A σ E' L hσ b hinput χ hχ hχsupport hχone c hc C ρ hρ hρK hρone
  obtain ⟨u, hu, f, g, hf, _hfK, hg, _hR, hH⟩ := hcutoff.choose_spec.1 w
  have hcolumn (j : Fin (A.rank C.frameIndex)) (z : XY) (i : Fin a) :
      f j z i = I w z (finProdFinEquiv (i, j)) := by
    have hleft := hf (e z).1 (e z).2 i j
    rw [e.symm_apply_apply] at hleft
    have hright := associatedSphereTensorChartCutoff_localizedFunction (a := a)
      S E A σ hσ b L.chart L.input hinput c hc C w (e z).1 (e z).2 i j
    let coord (u : EuclideanSpace ℂ (Fin (a * A.rank C.frameIndex))) := u (finProdFinEquiv (i, j))
    let value (p : XY) := coord (Din.localizedFunction w p)
    have hreindex : e.symm ((e z).1, (e z).2) = z := e.symm_apply_apply z
    have heval := congrArg value hreindex
    have htransport := congrArg coord (hI w z).symm
    let localize (s : A.smoothSections) := C.localize hc s (e z).2 j
    have hsection := hu ((EuclideanSpace.equiv (Fin n) ℝ) (e z).1) i
    have hnormalized := congrArg localize hsection
    exact hleft.trans (hnormalized.trans (hright.symm.trans (heval.trans htransport)))
  -- Tensor amplification commutes with extraction of each sphere-frame column.
  intro y hy x hx hframe j i
  let z := e.symm (L.chart x, y)
  let coord (u : EuclideanSpace ℂ (Fin (a' * A.rank C.frameIndex))) := u (finProdFinEquiv (i, j))
  have hslice := quantize_liftedProductSymbol_tensorIdentity_column α hα hαK ρ (I w) j
    (f j) (hcolumn j) z i
  exact (congrArg coord (hv z).symm).trans (hslice.trans
    ((congrArg (fun u : V₁ ↦ u i) (hg j z)).trans
      (congrArg (fun u : V₁ ↦ u i) (hH y hy x hx hframe j))))

end AtiyahSinger
