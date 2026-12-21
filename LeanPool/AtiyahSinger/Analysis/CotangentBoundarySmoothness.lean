/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.CosphereRegularity
public import LeanPool.AtiyahSinger.Analysis.GlobalEllipticSymbol
public import LeanPool.AtiyahSinger.Analysis.OpenOperatorCoordinates
public import LeanPool.AtiyahSinger.Geometry.CotangentEuclideanModel
public import LeanPool.AtiyahSinger.Geometry.CotangentMetricCoordinates

/-!
# Smooth symbols from maps over the punctured cotangent bundle

Two original pullbacks and their coordinate frames preserve each fiber vector.
Thus a smooth map on the punctured bundle gives a smooth symbol away from zero.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle IsManifold TopologicalSpace
open scoped Manifold ContDiff Topology

variable {n r q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {E F : M → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin q)) F]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F]

/-- The same smooth punctured-bundle map gives a smooth symbol in the original frames. -/
theorem isSmoothOffZeroGlobalSymbol_of_boundary_values (b₀ : GlobalSymbolFunction (n := n) E F) :
    let CT := CotangentTotalSpace (n := n) (M := M)
    letI := cotangentEuclideanChartedSpace (n := n) (M := M)
    let p : C(CT, M) := cotangentProjection (n := n) (M := M)
    let W : Opens CT := ⟨cotangentZeroSetᶜ, isClosed_cotangentZeroSet.isOpen_compl⟩
    let incl : C(W, CT) := ⟨Subtype.val, continuous_subtype_val⟩
    ∀ β : ∀ z : W, E z.val.proj →ₗ[ℂ] F z.val.proj,
      IsSmoothBundleMap (n := n + n) (r := r) (q := q) (M := W)
        (E := incl *ᵖ (p *ᵖ E)) (F := incl *ᵖ (p *ᵖ F)) β →
      (∀ (x : M) (ξ : CotangentFiber (n := n) x) (hξ : ξ ≠ 0) (v : E x),
        b₀ x ξ v = β ⟨⟨x, ξ⟩, hξ⟩ v) →
      IsSmoothOffZeroGlobalSymbol (n := n) (r := r) (q := q) E F b₀ := by
  intro CT p W incl β hβsmooth hb₀
  let := cotangentEuclideanChartedSpace (n := n) (M := M)
  let := cotangentEuclidean_isManifold (n := n) (M := M)
  have hforward := (contMDiff_id_cotangentEuclidean (n := n) (M := M)).1
  let E' := (p : CT → M) *ᵖ E
  let F' := (p : CT → M) *ᵖ F
  let (x : M) : FiniteDimensional ℂ (E x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin r)) E x
  let (x : M) : FiniteDimensional ℂ (F x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin q)) F x
  intro c hc e₀ f₀ _ _ z hz
  let X := EuclideanSpace ℝ (Fin n)
  let U : TopologicalSpace.Opens (X × X) :=
    ⟨symbolChartDomain E F c e₀ f₀ ×ˢ {ξ | ξ ≠ 0},
      (isOpen_symbolChartDomain E F c e₀ f₀).prod isClosed_singleton.isOpen_compl⟩
  have hne (y : U) : covectorFromChart c (c.symm y.val.1) y.val.2 ≠ 0 := by
    intro hzero
    have hi := covectorInChart_covectorFromChart c hc (c.symm y.val.1)
      (c.map_target y.property.1.1.1) y.val.2
    rw [hzero] at hi
    have hzcoord : covectorInChart c (c.symm y.val.1) 0 = 0 := by ext j; rfl
    exact y.property.2 (hi.symm.trans hzcoord)
  let j : U → W := fun y ↦
    ⟨⟨c.symm y.val.1, covectorFromChart c (c.symm y.val.1) y.val.2⟩, hne y⟩
  have hj : ContMDiff 𝓘(ℝ, X × X) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n))) ∞ j := by
    intro y
    have hmap := (contMDiffOn_covectorFromChart_total c hc).contMDiffAt
      ((c.open_target.prod isOpen_univ).mem_nhds ⟨y.property.1.1.1, Set.mem_univ _⟩)
    apply (ContMDiffAt.subtypeVal_comp_iff W j y).mp
    exact hforward.contMDiffAt.comp y (contMDiffAt_subtype_iff.mpr hmap)
  let e' := (e₀.pullback p).pullback incl
  let f' := (f₀.pullback p).pullback incl
  let : MemTrivializationAtlas (e₀.pullback p) := ⟨⟨e₀, inferInstance, rfl⟩⟩
  let : MemTrivializationAtlas (f₀.pullback p) := ⟨⟨f₀, inferInstance, rfl⟩⟩
  let : MemTrivializationAtlas e' := ⟨⟨e₀.pullback p, inferInstance, rfl⟩⟩
  let : MemTrivializationAtlas f' := ⟨⟨f₀.pullback p, inferInstance, rfl⟩⟩
  have hmatrix := IsSmoothBundleMap.contMDiffOn_matrix (M := W)
    (n := n + n) (r := r) (q := q) (E := (incl : W → CT) *ᵖ E')
    (F := (incl : W → CT) *ᵖ F')
    β hβsmooth e' f'
  have hcoords := hmatrix.comp hj.contMDiffOn (fun y (_ : y ∈ Set.univ) ↦
    (show j y ∈ e'.baseSet ∩ f'.baseSet from ⟨y.property.1.1.2, y.property.1.2⟩))
  have hfull := contMDiffOn_univ.mp hcoords
  have hraw : ContMDiff 𝓘(ℝ, X × X)
      𝓘(ℝ, EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin q)) ∞
      (fun y : U ↦ globalSymbolInChart E F b₀ c e₀ f₀ y.val.1 y.val.2) := by
    apply hfull.congr
    intro y
    apply ContinuousLinearMap.ext
    intro v
    simp only [globalSymbolInChart, Function.comp_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    have he : (e'.symmL ℂ (j y)) v = e₀.symmL ℂ (c.symm y.val.1) v := by
      rw [e'.symmL_apply y.property.1.1.2,
        e₀.symmL_apply y.property.1.1.2]
      change ((e₀.pullback p).pullback incl).symm (j y) v =
        e₀.symm (c.symm y.val.1) v
      rw [((e₀.pullback p).pullback incl).symm_apply y.property.1.1.2]
      change (e₀.pullback p).symm (incl (j y)) v = e₀.symm (c.symm y.val.1) v
      rw [(e₀.pullback p).symm_apply y.property.1.1.2]
      rfl
    change (f₀.continuousLinearMapAt ℂ (c.symm y.val.1))
      (b₀ (c.symm y.val.1) (covectorFromChart c (c.symm y.val.1) y.val.2)
        (e₀.symmL ℂ (c.symm y.val.1) v)) =
      f'.linearMapAt ℂ (j y) (β (j y) (e'.symmL ℂ (j y) v))
    rw [he, hb₀ _ _ (hne y)]
    rw [f'.coe_linearMapAt_of_mem y.property.1.2]
    exact f₀.continuousLinearMapAt_apply_of_mem ℂ y.property.1.2 _
  have hrawAt : ContMDiffAt 𝓘(ℝ, X × X)
      𝓘(ℝ, EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin q)) ∞
      (Function.uncurry (globalSymbolInChart E F b₀ c e₀ f₀)) z :=
    (contMDiffAt_subtype_iff (U := U)
      (f := Function.uncurry (globalSymbolInChart E F b₀ c e₀ f₀))
      (x := (⟨z, hz⟩ : U))).mp (by
        simpa only [Function.uncurry] using (hraw.contMDiffAt (x := (⟨z, hz⟩ : U))))
  exact hrawAt.contDiffAt.contDiffWithinAt

omit [T2Space M] in
/-- The order-zero extension of a restricted symbol evaluates it at the normalized covector. -/
theorem cosphereExtension_zero_order_restriction
    (h : SmoothCotangentMetric (n := n) (M := M)) (b : GlobalSymbolFunction (n := n) E F)
    (x : M) (ξ : CotangentFiber (n := n) x) (hξ : ξ ≠ 0) :
    cosphereExtension h 0 (cosphereRestriction h b) x ξ = b x (h.normalize x ξ) := by
  rw [cosphereExtension_of_ne_zero h 0 _ x ξ hξ]
  simp only [Real.rpow_zero, Complex.ofReal_one, cosphereRestriction,
    SmoothCotangentMetric.radial]
  exact one_smul ℂ (b x (h.normalize x ξ))

/-- An invertible smooth boundary gives an elliptic order-zero symbol by radial extension. -/
theorem exists_elliptic_homogeneousSymbol_of_boundary
    (h : SmoothCotangentMetric (n := n) (M := M)) :
    let CT := CotangentTotalSpace (n := n) (M := M)
    letI := cotangentEuclideanChartedSpace (n := n) (M := M)
    let p : C(CT, M) := cotangentProjection (n := n) (M := M)
    let W : Opens CT := ⟨cotangentZeroSetᶜ, isClosed_cotangentZeroSet.isOpen_compl⟩
    let incl : C(W, CT) := ⟨Subtype.val, continuous_subtype_val⟩
    ∀ β : ∀ z : W, E z.val.proj ≃ₗ[ℂ] F z.val.proj,
      IsSmoothBundleMap (n := n + n) (r := r) (q := q) (M := W)
        (E := incl *ᵖ (p *ᵖ E)) (F := incl *ᵖ (p *ᵖ F)) (fun z ↦ (β z).toLinearMap) →
      ∃ s : homogeneousGlobalSymbolSpace (n := n) (r := r) (q := q) E F 0,
        IsEllipticGlobalSymbol E F s.val ∧
          ∀ (x : M) (ξ : CotangentFiber (n := n) x) (hξ : ξ ≠ 0) (v : E x),
            s.val x ξ v = β ⟨⟨x, h.normalize x ξ⟩, h.normalize_ne_zero x ξ hξ⟩ v := by
  classical
  intro CT p W incl β hβsmooth
  let (x : M) : FiniteDimensional ℂ (E x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin r)) E x
  let b : GlobalSymbolFunction (n := n) E F := fun x ξ ↦
    if hξ : ξ ≠ 0 then (β ⟨⟨x, ξ⟩, hξ⟩).toLinearMap.toContinuousLinearMap else 0
  have hb (x : M) (ξ : CotangentFiber (n := n) x) (hξ : ξ ≠ 0) (v : E x) :
      b x ξ v = β ⟨⟨x, ξ⟩, hξ⟩ v := by
    simp only [b, dite_eq_left hξ]
    rfl
  have hSmooth := isSmoothOffZeroGlobalSymbol_of_boundary_values (r := r) (q := q)
    b (fun z ↦ (β z).toLinearMap) hβsmooth hb
  let cs : smoothCosphereSymbolSpace (r := r) (q := q) (E := E) (F := F) h :=
    ⟨cosphereRestriction h b, isSmoothCosphereSymbol_restriction h b hSmooth⟩
  let s := smoothCosphereExtension h 0 cs
  have hs (x : M) (ξ : CotangentFiber (n := n) x) (hξ : ξ ≠ 0) (v : E x) :
      s.val x ξ v = β ⟨⟨x, h.normalize x ξ⟩, h.normalize_ne_zero x ξ hξ⟩ v :=
    (DFunLike.congr_fun (cosphereExtension_zero_order_restriction h b x ξ hξ) v).trans
      (hb x (h.normalize x ξ) (h.normalize_ne_zero x ξ hξ) v)
  refine ⟨s, ?_, hs⟩
  intro x ξ hξ
  have hf : (s.val x ξ : E x → F x) =
      fun v ↦ β ⟨⟨x, h.normalize x ξ⟩, h.normalize_ne_zero x ξ hξ⟩ v := funext (hs x ξ hξ)
  exact hf.symm ▸ (β _).bijective

omit [T2Space M] in
/-- A homogeneous symbol may be assigned any fiberwise value on the zero section. -/
def homogeneousGlobalSymbolSpace.withZeroValue {order : ℝ}
    (s : homogeneousGlobalSymbolSpace (n := n) (r := r) (q := q) E F order)
    (c : ∀ x, E x →L[ℂ] F x) :
    homogeneousGlobalSymbolSpace (n := n) (r := r) (q := q) E F order := by
  classical
  let a : GlobalSymbolFunction (n := n) E F := fun x ξ ↦ if ξ = 0 then c x else s.val x ξ
  have has : IsSmoothOffZeroGlobalSymbol (n := n) (r := r) (q := q) E F a := by
    intro d hd e₀ f₀ _ _
    apply (s.property.1 d hd e₀ f₀).congr
    intro z hz
    have hne : covectorFromChart d (d.symm z.1) z.2 ≠ 0 := by
      intro hzero
      have hi := covectorInChart_covectorFromChart d hd (d.symm z.1)
        (d.map_target hz.1.1.1) z.2
      rw [hzero] at hi
      have hzcoord : covectorInChart d (d.symm z.1) 0 = 0 := by ext j; rfl
      exact hz.2 (hi.symm.trans hzcoord)
    simp only [Function.uncurry, globalSymbolInChart, a, ite_eq_right hne]
  have hah : IsHomogeneousGlobalSymbol E F order a := by
    intro x ξ hξ t ht
    simp only [a, ite_eq_right hξ, ite_eq_right (smul_ne_zero ht.ne' hξ)]
    exact s.property.2 x ξ hξ t ht
  exact ⟨a, has, hah⟩

omit [T2Space M] in
/-- The assigned value on the zero section. -/
theorem homogeneousGlobalSymbolSpace.withZeroValue_zero {order : ℝ}
    (s : homogeneousGlobalSymbolSpace (n := n) (r := r) (q := q) E F order)
    (c : ∀ x, E x →L[ℂ] F x) (x : M) :
    (homogeneousGlobalSymbolSpace.withZeroValue s c).val x 0 = c x := by
  classical
  exact ite_eq_left rfl

omit [T2Space M] in
/-- The assigned zero-section value leaves every nonzero fiber value unchanged. -/
theorem homogeneousGlobalSymbolSpace.withZeroValue_of_ne_zero {order : ℝ}
    (s : homogeneousGlobalSymbolSpace (n := n) (r := r) (q := q) E F order)
    (c : ∀ x, E x →L[ℂ] F x) (x : M) (ξ : CotangentFiber (n := n) x) (hξ : ξ ≠ 0) :
    (homogeneousGlobalSymbolSpace.withZeroValue s c).val x ξ = s.val x ξ := by
  classical
  exact ite_eq_right hξ

/-- Radial normalization reparametrizes an original isomorphism over the cotangent cylinder. -/
def radialCotangentCylinderIso
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    [IsFiniteRank E] [IsFiniteRank F]
    (h : SmoothCotangentMetric (n := n) (M := M)) :
    let CT := CotangentTotalSpace (n := n) (M := M)
    let p : C(CT, M) := cotangentProjection (n := n) (M := M)
    let W : Opens CT := ⟨cotangentZeroSetᶜ, isClosed_cotangentZeroSet.isOpen_compl⟩
    let incl : C(W, CT) := ⟨Subtype.val, continuous_subtype_val⟩
    let πW : C(unitInterval × W, W) := ContinuousMap.snd
    let CE := πW *ᵖ (incl *ᵖ (p *ᵖ E))
    let CF := πW *ᵖ (incl *ᵖ (p *ᵖ F))
    Iso CE CF → Iso CE CF := by
  intro CT p W incl πW CE CF I
  let E' := (p : CT → M) *ᵖ E
  let F' := (p : CT → M) *ᵖ F
  let RE := (incl : W → CT) *ᵖ E'
  let RF := (incl : W → CT) *ᵖ F'
  let j : W → W := fun z ↦ h.cosphereInclusion (h.radial z)
  have hj : Continuous j := h.continuous_cosphereInclusion.comp h.continuous_radial
  let Jbase : unitInterval × W → unitInterval × W := fun z ↦ (z.1, j z.2)
  have hJbase : Continuous Jbase := continuous_fst.prodMk (hj.comp continuous_snd)
  have hp : Continuous (π Unit CE) := Pullback.continuous_proj Unit RE πW
  have hinput : Continuous (fun w : TotalSpace Unit CE ↦
      (⟨Jbase w.proj, w.snd⟩ : TotalSpace Unit CE)) := by
    have he := (Pullback.continuous_lift Unit E p).comp
      ((Pullback.continuous_lift Unit E' incl).comp (Pullback.continuous_lift Unit RE πW))
    rw [(inducing_pullbackTotalSpaceEmbedding Unit RE πW).continuous_iff]
    refine (hJbase.comp hp).prodMk ?_
    rw [(inducing_pullbackTotalSpaceEmbedding Unit E' incl).continuous_iff]
    refine ((hj.comp continuous_snd).comp hp).prodMk ?_
    rw [(inducing_pullbackTotalSpaceEmbedding Unit E p).continuous_iff]
    exact ((continuous_subtype_val.comp hj).comp (continuous_snd.comp hp)).prodMk he
  have hout := I.continuous_total.comp hinput
  have hf := (Pullback.continuous_lift Unit F p).comp
    ((Pullback.continuous_lift Unit F' incl).comp
      ((Pullback.continuous_lift Unit RF πW).comp hout))
  let f : Hom CE CF :=
    { linearMap z := (I.linearEquiv (Jbase z)).toLinearMap
      continuous_total := by
        rw [(inducing_pullbackTotalSpaceEmbedding Unit RF πW).continuous_iff]
        refine hp.prodMk ?_
        rw [(inducing_pullbackTotalSpaceEmbedding Unit F' incl).continuous_iff]
        refine (continuous_snd.comp hp).prodMk ?_
        rw [(inducing_pullbackTotalSpaceEmbedding Unit F p).continuous_iff]
        exact ((continuous_subtype_val.comp continuous_snd).comp hp).prodMk hf }
  let : IsFiniteRank E' := isFiniteRank_pullback p
  let : IsFiniteRank F' := isFiniteRank_pullback p
  let : IsFiniteRank RE := isFiniteRank_pullback incl
  let : IsFiniteRank RF := isFiniteRank_pullback incl
  let : IsFiniteRank CE := isFiniteRank_pullback πW
  let : IsFiniteRank CF := isFiniteRank_pullback πW
  exact f.toIso (fun z ↦ (I.linearEquiv (Jbase z)).bijective)

end AtiyahSinger.ComplexBundle
