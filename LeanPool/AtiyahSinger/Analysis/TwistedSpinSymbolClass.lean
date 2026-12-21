/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AtlasHomogeneousSymbolKClass
public import LeanPool.AtiyahSinger.Geometry.TwistedSpinDirac
public import LeanPool.AtiyahSinger.Topology.SpinTwistedSymbol

/-!
# The symbol class of the actual twisted chiral Dirac operator

Public module ID: M1040.

S02. The operator is the original contraction of the Levi-Civita-induced
positive half-spin connection tensored with the specified connection on W.
Its selected principal symbol is smooth and elliptic on the same original
tensor fibers. The resulting support class uses the actual cotangent zero
section and its original exterior map, including the factor +i.

Proper pullback along the supplied tangent metric's flat homeomorphism
identifies that class with the original spin Thom action on [W]. The proof
uses the actual sharp-flat inverse and the explicit i-to-one phase homotopy
on the same zero-section exterior. It does not assume equality with a desired
K class, replace the differential operator by a quantization, or replace W
by its rank. W may have different finite ranks on different components.

Source: Lawson--Michelsohn, Spin Geometry II.5 and III.13.10 with its proof,
pp.256--257. The +i factor is due to the project's D_j=-i partial_j convention.
The class comparison needs compactness of the base; construction and the
principal-symbol properties do not. A unitary twisting connection is a
standard special case, and its compatibility is supplied by TwistedSpinDirac.
The proof retains the original spin structure, metric, chirality, coefficient
bundle and actual differential operator throughout the comparison.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle
open scoped Manifold ContDiff TensorProduct

attribute [local instance] spinGroupTopology spinGroup_isTopologicalGroup
  orientedOrthogonalFrameTopology exteriorAlgebraNormedAddCommGroup exteriorAlgebraNormedSpace
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology
  ComplexBundle.tensorTopology ComplexBundle.isFiniteRank_tensor
  t2Space_fiberBundleTotal locallyCompactSpace_fiberBundleTotal
  t2Space_cotangent locallyCompactSpace_cotangent


private theorem atlasSymbol_properties_smul
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {E F : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (A : SmoothComplexBundleAtlas (n := n) E) (B : SmoothComplexBundleAtlas (n := n) F)
    (a : AtlasSymbolFunction (n := n) E F) (z : ℂ) (hz : z ≠ 0)
    (hs : IsSmoothOffZeroAtlasSymbol A B a) (he : IsEllipticAtlasSymbol a) :
    IsSmoothOffZeroAtlasSymbol A B (fun x ξ ↦ z • a x ξ) ∧
      IsEllipticAtlasSymbol (fun x ξ ↦ z • a x ξ) := by
  constructor
  · intro d hd i j
    have hcoord : atlasGlobalSymbolInChart A B (fun x ξ ↦ z • a x ξ) d i j =
        fun x η ↦ z • atlasGlobalSymbolInChart A B a d i j x η := by
      funext x η
      apply ContinuousLinearMap.ext
      intro v
      by_cases h : d.symm x ∈ (A.chart i).baseSet ∧ d.symm x ∈ (B.chart j).baseSet
      · simp [atlasGlobalSymbolInChart, h]
      · simp [atlasGlobalSymbolInChart, h]
    change ContDiffOn ℝ ∞
      (Function.uncurry (atlasGlobalSymbolInChart A B (fun x ξ ↦ z • a x ξ) d i j)) _
    rw [hcoord]
    exact (hs d hd i j).const_smul z
  · intro x ξ hξ
    exact (LinearEquiv.smulOfNeZero ℂ _ z hz).bijective.comp (he x ξ hξ)

private theorem compactSupportTriple_ext_tmul {X : Type*} [TopologicalSpace X]
    {E W F : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit (fun x ↦ E x ⊗[ℂ] W x))]
    [TopologicalSpace (TotalSpace Unit F)]
    (u v : ComplexBundle.CompactSupportTriple (fun x ↦ E x ⊗[ℂ] W x) F)
    (hK : u.control = v.control)
    (hvalue : ∀ (x : X) (hu : x ∉ u.control) (hv : x ∉ v.control) (s : E x) (w : W x),
      u.boundary.linearEquiv ⟨x, hu⟩ (s ⊗ₜ[ℂ] w) =
        v.boundary.linearEquiv ⟨x, hv⟩ (s ⊗ₜ[ℂ] w)) : u = v := by
  rcases u with ⟨K, hKc, β⟩
  rcases v with ⟨L, hLc, γ⟩
  dsimp only at hK hvalue
  subst L
  congr 1
  apply ComplexBundle.Iso.ext
  intro z
  apply LinearEquiv.ext
  intro v
  induction v using TensorProduct.inductionOn with
  | tmul s w => exact hvalue z.val z.property z.property s w
  | add v w hv hw =>
    erw [map_add, map_add]
    exact congrArg₂ HAdd.hAdd hv hw

attribute [local instance] ComplexBundle.isFiniteRank_pullback

private theorem compactSupportClass_pullback_comp_eq_of_boundary
    {Base X Y : Type*} [TopologicalSpace Base] [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [T2Space X] [LocallyCompactSpace Y] [T2Space Y]
    {E W F : Base → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit (fun x ↦ E x ⊗[ℂ] W x))]
    [TopologicalSpace (TotalSpace Unit F)]
    [ComplexBundle.IsFiniteRank (fun x ↦ E x ⊗[ℂ] W x)] [ComplexBundle.IsFiniteRank F]
    (p : C(Y, Base)) (f : C(X, Y)) (hf : IsProperMap f)
    (a : ComplexBundle.CompactSupportTriple (p *ᵖ fun x ↦ E x ⊗[ℂ] W x) (p *ᵖ F))
    (c : ComplexBundle.CompactSupportTriple ((p.comp f) *ᵖ fun x ↦ E x ⊗[ℂ] W x)
      ((p.comp f) *ᵖ F))
    (hcontrol : f ⁻¹' a.control = c.control)
    (hvalue : ∀ (x : X) (ha : f x ∉ a.control) (hc : x ∉ c.control)
      (u : E (p (f x))) (v : W (p (f x))),
      a.boundary.linearEquiv ⟨f x, ha⟩ (u ⊗ₜ[ℂ] v) =
        c.boundary.linearEquiv ⟨x, hc⟩ (u ⊗ₜ[ℂ] v)) :
    compactSupportKZeroPullback f hf a.compactSupportClass = c.compactSupportClass := by
  let e₀ := ComplexBundle.pullbackCompIso (E := fun x ↦ E x ⊗[ℂ] W x) p f
  let e₁ := ComplexBundle.pullbackCompIso (E := F) p f
  let b := (a.pullback f hf).congr e₀ e₁
  let : TopologicalSpace (TotalSpace Unit (fun x ↦ E (p (f x)) ⊗[ℂ] W (p (f x)))) :=
    inferInstanceAs (TopologicalSpace (TotalSpace Unit ((p.comp f) *ᵖ fun x ↦ E x ⊗[ℂ] W x)))
  let : TopologicalSpace (TotalSpace Unit (fun x ↦ F (p (f x)))) :=
    inferInstanceAs (TopologicalSpace (TotalSpace Unit ((p.comp f) *ᵖ F)))
  let targetGroup : ∀ x : X, AddCommGroup (F (p (f x))) :=
    fun x ↦ (inferInstance : ∀ z : Base, AddCommGroup (F z)) (p (f x))
  let targetModule : ∀ x : X, Module ℂ (F (p (f x))) :=
    fun x ↦ (inferInstance : ∀ z : Base, Module ℂ (F z)) (p (f x))
  have hb : b = c := @compactSupportTriple_ext_tmul X _ (fun x ↦ E (p (f x)))
    (fun x ↦ W (p (f x))) (fun x ↦ F (p (f x))) _ _ _ _ targetGroup targetModule _ _
    b c hcontrol (by
    intro x hb hc u v
    have he₀ := ComplexBundle.pullbackCompIso_symm_apply (E := fun x ↦ E x ⊗[ℂ] W x)
      p f x (u ⊗ₜ[ℂ] v)
    have he₁ (w : F (p (f x))) : e₁.linearEquiv x w = w :=
      ComplexBundle.pullbackCompIso_apply (E := F) p f x w
    change (e₀.linearEquiv x).symm (u ⊗ₜ[ℂ] v) = u ⊗ₜ[ℂ] v at he₀
    have ha : f x ∉ a.control := hb
    let y : (f ⁻¹' a.controlᶜ : Set X) := ⟨x, ha⟩
    change e₁.linearEquiv x ((a.boundary.pullback f).linearEquiv y
      ((e₀.linearEquiv x).symm (u ⊗ₜ[ℂ] v))) = _
    have hpb := ComplexBundle.RelativeTriple.pullback_apply a.boundary f y (u ⊗ₜ[ℂ] v)
    exact (congrArg (fun w ↦ e₁.linearEquiv x ((a.boundary.pullback f).linearEquiv y w))
      he₀).trans ((congrArg (e₁.linearEquiv x) hpb).trans
      ((he₁ _).trans (hvalue x ha hc u v))))
  rw [← a.compactSupportClass_pullback f hf]
  exact ((a.pullback f hf).compactSupportClass_congr e₀ e₁).symm.trans
    (congrArg ComplexBundle.CompactSupportTriple.compactSupportClass hb)

private theorem compactSupportClass_pullback_comp_eq_of_i_boundary
    {Base X Y : Type*} [TopologicalSpace Base] [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [T2Space X] [LocallyCompactSpace Y] [T2Space Y]
    {E W F : Base → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit (fun x ↦ E x ⊗[ℂ] W x))]
    [TopologicalSpace (TotalSpace Unit F)]
    [ComplexBundle.IsFiniteRank (fun x ↦ E x ⊗[ℂ] W x)] [ComplexBundle.IsFiniteRank F]
    (p : C(Y, Base)) (f : C(X, Y)) (hf : IsProperMap f)
    (a : ComplexBundle.CompactSupportTriple (p *ᵖ fun x ↦ E x ⊗[ℂ] W x) (p *ᵖ F))
    (c : ComplexBundle.CompactSupportTriple ((p.comp f) *ᵖ fun x ↦ E x ⊗[ℂ] W x)
      ((p.comp f) *ᵖ F))
    (hcontrol : f ⁻¹' a.control = c.control)
    (hvalue : ∀ (x : X) (ha : f x ∉ a.control) (hc : x ∉ c.control)
      (u : E (p (f x))) (v : W (p (f x))),
      a.boundary.linearEquiv ⟨f x, ha⟩ (u ⊗ₜ[ℂ] v) =
        Complex.I • c.boundary.linearEquiv ⟨x, hc⟩ (u ⊗ₜ[ℂ] v)) :
    compactSupportKZeroPullback f hf a.compactSupportClass = c.compactSupportClass := by
  have h := compactSupportClass_pullback_comp_eq_of_boundary p f hf a
    (c.smul Complex.I Complex.I_ne_zero) hcontrol (by
      intro x ha hc u v
      exact hvalue x ha hc u v)
  exact h.trans c.compactSupportClass_smul_I

private theorem flat_preimage_cotangentZeroSet {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (g : SmoothTangentMetric (n := n) (M := M)) :
    g.flatHomeomorph ⁻¹' cotangentZeroSet =
      Set.range (zeroSection (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _)) := by
  ext z
  change g.inner z.proj z.snd = 0 ↔ z ∈ _
  constructor
  · intro hz
    have hv := congrArg (g.sharp z.proj) hz
    rw [(g.sharp_flat_inverse z.proj z.snd 0).1, map_zero] at hv
    refine ⟨z.proj, ?_⟩
    cases z
    simpa only [zeroSection, TotalSpace.mk.injEq, heq_eq_eq, true_and] using hv.symm
  · rintro ⟨x, rfl⟩
    exact map_zero (g.inner x)

variable {m : ℕ} {M P : Type*} [TopologicalSpace M] [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * m))) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m))) ∞ M]
  [T2Space M] [SecondCountableTopology M]
  [MulAction (spinGroup (realSpinorQuadraticForm m))ᵐᵒᵖ P]
  [ContinuousSMul (spinGroup (realSpinorQuadraticForm m))ᵐᵒᵖ P]
  {projection : P → M}
  {hP : IsPrincipalBundle (spinGroup (realSpinorQuadraticForm m)) projection}
  {hm : 0 < m}
  {o : ∀ x : M,
    Orientation ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m))) x) (Fin (2 * m))}
  (g : SmoothTangentMetric (n := 2 * m) (M := M))
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  [TopologicalSpace (TotalSpace Unit W)]
  (B : SmoothComplexBundleAtlas (n := 2 * m) W) (covW : AtlasComplexConnection B)

local notation "I" => 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m)))
local notation "TM" => (TangentSpace I : M → Type _)
local notation "TModel" => EuclideanSpace ℝ (Fin (2 * m))

namespace TopologicalSpinStructure

-- Normalize the exact symbol of the original contracted twisted Dirac operator.
-- Human-verified.
-- - The positive i convention and ellipticity of the original principal symbol. The review covers
--   the theorem statement and its documented mathematical correspondence.
/-- The selected symbol of the original twisted Dirac operator is smooth and elliptic. -/
theorem twistedDiracPlus_symbol_properties :
    letI : RiemannianBundle TM := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle TModel TM :=
      ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    letI : IsContMDiffRiemannianBundle I ∞ TModel TM :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ S : TopologicalSpinStructure m TM o hm hP,
      let H := halfSpinorBundleSmoothAtlas m hP (S.smoothPrincipalAtlas I)
      let D := S.twistedDiracPlus g B covW
      IsSmoothOffZeroAtlasSymbol (tensorSmoothAtlas (H 0) B) (tensorSmoothAtlas (H 1) B)
          D.principalSymbol ∧ IsEllipticAtlasSymbol D.principalSymbol := by
  /- Stage 1: retain the exact symbol selected from the actual contracted
  differential operator. twistedDiracPlus_principalSymbol identifies it
  pointwise with +i times tensorAtlasSymbol of the original cotangent
  Clifford map. The latter is smooth in the same half-spin and W tensor
  charts by cotangentCliffordPlus_properties and the smooth-base tensor theorem.
  Multiplication by the fixed complex scalar i preserves these smooth
  coordinate expressions, including the original base and fiber maps.
  Stage 2: a nonzero cotangent vector has nonzero sharp image for the
  same positive metric. The original parity Clifford map is invertible
  there. Tensor its actual inverse with identity on W and multiply by
  i inverse. This gives a two-sided inverse of that selected principal
  symbol, also when W has zero rank. No constant-rank or unitary-connection
  premise is needed for these symbol properties. -/
  classical
  let : RiemannianBundle TM := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle TModel TM :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : IsContMDiffRiemannianBundle I ∞ TModel TM :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  intro S H D
  let A := tensorSmoothAtlas (H 0) B
  let C := tensorSmoothAtlas (H 1) B
  let c := tensorAtlasSymbol (W := W) (S.cotangentCliffordPlus g)
  have hc := tensorAtlasSymbol_properties_of_isManifold (H 0) (H 1) B
    (S.cotangentCliffordPlus g) (S.isLinearMap_cotangentCliffordPlus g)
    (S.cotangentCliffordPlus_properties g).1
  have hi : IsEllipticAtlasSymbol c := hc.2.2 (S.cotangentCliffordPlus_properties g).2.2.1
  have hsymbol : (S.twistedDiracPlus g B covW).principalSymbol =
      fun x ξ ↦ Complex.I • c x ξ := by
    funext x ξ
    exact S.twistedDiracPlus_principalSymbol g B covW x ξ
  have hscaled := atlasSymbol_properties_smul A C c Complex.I Complex.I_ne_zero hc.2.1 hi
  exact (congrArg (fun a ↦ IsSmoothOffZeroAtlasSymbol A C a ∧ IsEllipticAtlasSymbol a)
    hsymbol).mpr hscaled

private theorem twistedDiracPlus_symbol_flat_tmul :
    letI : RiemannianBundle TM := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle TModel TM :=
      ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    letI : IsContMDiffRiemannianBundle I ∞ TModel TM :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (S : TopologicalSpinStructure m TM o hm hP) (x : M) (v : TM x)
      (s : HalfSpinorBundle m hP (0 : ZMod 2) x) (w : W x),
      (S.twistedDiracPlus g B covW).principalSymbol x (g.inner x v) (s ⊗ₜ[ℂ] w) =
        Complex.I • (S.cliffordParity x v 0 s ⊗ₜ[ℂ] w) := by
  let : RiemannianBundle TM := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle TModel TM :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : IsContMDiffRiemannianBundle I ∞ TModel TM :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  intro S x v s w
  have hsymbol := congrArg (fun L ↦ L (s ⊗ₜ[ℂ] w))
    (S.twistedDiracPlus_principalSymbol g B covW x (g.inner x v))
  refine hsymbol.trans ?_
  change Complex.I •
    (TensorProduct.map (S.cliffordParity x (g.sharp x (g.inner x v)) 0)
      (LinearMap.id : W x →ₗ[ℂ] W x) (s ⊗ₜ[ℂ] w)) = _
  exact congrArg (fun v' : TM x ↦ Complex.I • (S.cliffordParity x v' 0 s ⊗ₜ[ℂ] w))
    (g.sharp_flat_inverse x v 0).1

variable [CompactSpace M]

/-- The specified tangent pullback of the actual twisted Dirac symbol class. -/
def HasTwistedDiracPlusSymbolClass : Prop :=
    letI : RiemannianBundle TM := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle TModel TM :=
      ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    letI : IsContMDiffRiemannianBundle I ∞ TModel TM :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    letI := B.isFiniteRank
    ∀ S : TopologicalSpinStructure m TM o hm hP,
      let H := halfSpinorBundleSmoothAtlas m hP (S.smoothPrincipalAtlas I)
      let D := S.twistedDiracPlus g B covW
      let flat : C(TangentBundle I M, CotangentTotalSpace (n := 2 * m) (M := M)) :=
        ⟨g.flatHomeomorph, g.flatHomeomorph.continuous⟩
      compactSupportKZeroPullback flat g.flatHomeomorph.isProperMap
          (atlasSymbolKClass (tensorSmoothAtlas (H 0) B) (tensorSmoothAtlas (H 1) B)
            D.principalSymbol (S.twistedDiracPlus_symbol_properties g B covW).1
            (S.twistedDiracPlus_symbol_properties g B covW).2) =
        S.spinThomHom (ComplexBundle.kZeroClass W)

-- Normalize the original twisted Dirac symbol class and the same spin Thom coefficient.
-- Human-verified.
-- - The actual Dirac symbol and the twisted Spin Thom class. The review covers the theorem
--   statement and its documented mathematical correspondence.
/-- The actual twisted Dirac symbol class is the original spin Thom class times the original W. -/
theorem twistedDiracPlus_symbolClass :
    HasTwistedDiracPlusSymbolClass (hP := hP) (hm := hm) (o := o) g B covW := by
  delta HasTwistedDiracPlusSymbolClass
  /- Stage 1: start from the raw atlasEllipticSymbolTriple of this actual
  D.principalSymbol. Its original source and target are the cotangent
  pullbacks of S+ tensor W and S- tensor W, with the same tensor atlases
  and topologies. Its control is the original cotangent zero section.
  Pull back along precisely g.flatHomeomorph, which is proper as a
  homeomorphism. Its inverse image of that control is the original tangent
  zero section. The original pullback-composition isomorphisms preserve
  each tensor vector and identify the bundles with those of the actual
  S.twistedSpinorSymbolTriple W; no topology equality is silently assumed.
  Stage 2: on that same exterior, twistedDiracPlus_principalSymbol and
  g.sharp_flat_inverse identify the boundary with exactly
  i times (S.cliffordParity(x,v,0) tensor id_W). This is the i-scaled
  boundary of the original twisted spin triple, by its pure-tensor
  specification and linearity. Both comparisons use the same principal
  spin lift, chirality labels, supplied tangent metric and coefficient W.
  Stage 3: SupportTriplePhase supplies the explicit nonvanishing phase
  exp(((1-t)pi/2)i) from i to one on this very exterior. Its single control
  is the original zero section. Therefore compactSupportClass_smul_I
  removes i without exchanging source and target or asserting equality
  of their raw boundary maps. Proper-pullback and bundle-isomorphism
  invariance identify the starting class with this phase-related class.
  Stage 4: twistedSpinorSymbolTriple_class identifies the remaining
  c tensor identity class with exactly S.spinThomHom(kZeroClass W).
  That theorem uses the original proper-graph action, so the original
  tangent projection need not be proper. No assumed target equality,
  substitute operator, global rank or replacement spinor model enters. -/
  classical
  let : RiemannianBundle TM := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle TModel TM :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : IsContMDiffRiemannianBundle I ∞ TModel TM :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  let := B.isFiniteRank
  intro S H D flat
  let E₀ := fun x ↦ HalfSpinorBundle m hP (0 : ZMod 2) x ⊗[ℂ] W x
  let E₁ := fun x ↦ HalfSpinorBundle m hP (1 : ZMod 2) x ⊗[ℂ] W x
  let := (tensorSmoothAtlas (H 0) B).isFiniteRank
  let := (tensorSmoothAtlas (H 1) B).isFiniteRank
  let p := cotangentProjection (n := 2 * m) (M := M)
  let q : C(TangentBundle I M, M) :=
    ⟨π TModel TM, FiberBundle.continuous_proj TModel TM⟩
  let : ComplexBundle.IsFiniteRank ((π TModel TM) *ᵖ E₀) := ComplexBundle.isFiniteRank_pullback q
  let : ComplexBundle.IsFiniteRank ((π TModel TM) *ᵖ E₁) := ComplexBundle.isFiniteRank_pullback q
  let a := atlasEllipticSymbolTriple (tensorSmoothAtlas (H 0) B)
    (tensorSmoothAtlas (H 1) B) D.principalSymbol
    (S.twistedDiracPlus_symbol_properties g B covW).1
    (S.twistedDiracPlus_symbol_properties g B covW).2
  let c := S.twistedSpinorSymbolTriple W
  have hcontrol : flat ⁻¹' a.control = c.control := flat_preimage_cotangentZeroSet g
  -- Compare the original boundary formulas before the generic pullback reassociation.
  have hb (z : TangentBundle I M) (hz : flat z ∉ a.control)
      (s : HalfSpinorBundle m hP (0 : ZMod 2) z.proj) (w : W z.proj) :
      a.boundary.linearEquiv ⟨flat z, hz⟩ (s ⊗ₜ[ℂ] w) =
        Complex.I • (S.cliffordParity z.proj z.snd 0 s ⊗ₜ[ℂ] w) := by
    exact S.twistedDiracPlus_symbol_flat_tmul g B covW z.proj z.snd s w
  -- Equal controls and equal exterior maps on pure tensors identify the two support triples.
  have hclass := compactSupportClass_pullback_comp_eq_of_i_boundary
    (E := HalfSpinorBundle m hP (0 : ZMod 2)) (W := W) (F := E₁)
    p flat g.flatHomeomorph.isProperMap a c hcontrol
    (fun x hx hy s w ↦ (hb x hx s w).trans
      (congrArg (fun v ↦ Complex.I • v) ((S.twistedSpinorSymbolTriple_properties W).2
        ⟨x, hy⟩ s w)).symm)
  exact hclass.trans (S.twistedSpinorSymbolTriple_class W)

end TopologicalSpinStructure

end AtiyahSinger
