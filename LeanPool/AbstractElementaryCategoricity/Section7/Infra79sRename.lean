/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:579-580
- step: Transport gives the required object over X.
- note: general-scheme version of the renaming `infra_78_iso_rename_asTuple` (single-model):
  all-domination over `A' + b'` (Definition 7.4, aec.tex 2886: "for every bounded tuple c from Y,
  the type tp(b, c/X) is isolated relative to b") is carried to the base `X` along a structural
  isomorphism `X ≅ A'`.
- excerpt: The retained anchors and bounded diagram homogeneity identify its marginal with the
  original p by an isomorphism A' ≃ X. Transport gives the required object over X.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The vertexwise inverse of a vertexwise bijective system arrow, as a `τ`-isomorphism at a
vertex. -/
noncomputable def infra79sVertexEquiv {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y : SystemObject K S} (φ : SystemArrow K S X Y)
    (hb : ∀ v, Function.Bijective (φ.onVertex v)) (v : S.Vertex) :
    (X.obj v).carrier ≃[K.τ] (Y.obj v).carrier :=
  ⟨Equiv.ofBijective (φ.onVertex v) (hb v), (φ.onVertex v).map_fun', (φ.onVertex v).map_rel'⟩


/-- The inverse system arrow of a vertexwise bijective system arrow. Strongness of the inverse is
coherence (`φ ∘ φ⁻¹ = id`). -/
noncomputable def infra79sInvArrow {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y : SystemObject K S} (φ : SystemArrow K S X Y)
    (hb : ∀ v, Function.Bijective (φ.onVertex v)) : SystemArrow K S Y X where
  onVertex v := (infra79sVertexEquiv φ hb v).symm.toEmbedding
  onVertex_strong v := by
    refine K.coherence _ (Language.Embedding.refl K.τ (Y.obj v).carrier) (φ.onVertex v)
      (K.strong_refl _ (Y.inK v)) (φ.onVertex_strong v) ?_
    ext y
    change infra79sVertexEquiv φ hb v ((infra79sVertexEquiv φ hb v).symm y) = y
    exact (infra79sVertexEquiv φ hb v).apply_symm_apply y
  comm := by
    intro i j h
    ext y
    apply (hb j).injective
    change infra79sVertexEquiv φ hb j ((infra79sVertexEquiv φ hb j).symm (Y.edge h y)) =
      φ.onVertex j (X.edge h ((infra79sVertexEquiv φ hb i).symm y))
    rw [(infra79sVertexEquiv φ hb j).apply_symm_apply]
    have hc := DFunLike.congr_fun (φ.comm h) ((infra79sVertexEquiv φ hb i).symm y)
    simp only [Language.Embedding.comp_apply] at hc
    rw [hc]
    congr 1
    exact ((infra79sVertexEquiv φ hb i).apply_symm_apply y).symm

theorem infra_79s_invArrow_right {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y : SystemObject K S} (φ : SystemArrow K S X Y)
    (hb : ∀ v, Function.Bijective (φ.onVertex v)) (v : S.Vertex) (y : (Y.obj v).carrier) :
    φ.onVertex v ((infra79sInvArrow φ hb).onVertex v y) = y :=
  (infra79sVertexEquiv φ hb v).apply_symm_apply y

theorem infra_79s_invArrow_left {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y : SystemObject K S} (φ : SystemArrow K S X Y)
    (hb : ∀ v, Function.Bijective (φ.onVertex v)) (v : S.Vertex) (x : (X.obj v).carrier) :
    (infra79sInvArrow φ hb).onVertex v (φ.onVertex v x) = x :=
  (infra79sVertexEquiv φ hb v).symm_apply_apply x

/-- Moving the base of the first tuple: `tp(t₁ ↾ φ / X) = tp(t₂/X)` gives
`tp(t₁/A) = tp(t₂ ↾ ψ / A)` when `φ ∘ ψ` is the identity of `A`. -/
theorem infra_79s_sameGalois_unrestrict {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X A : W.Object μ hμ}
    (φ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
    (hφ : W.permitted (X := X) (Y := A) φ)
    (ψ : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ X))
    (hψ : W.permitted (X := A) (Y := X) ψ)
    (hφψ : ∀ v y, φ.onVertex v (ψ.onVertex v y) = y) {idx : Type u}
    {t1 : TupleOver K S W hμ A} {t2 : TupleOver K S W hμ X}
    {e1 : t1.idx ≃ idx} {e2 : t2.idx ≃ idx}
    (h : SameGaloisType (t1.restrict φ hφ) t2 e1 e2) :
    SameGaloisType t1 (t2.restrict ψ hψ) e1 e2 := by
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := h
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, fun v => ?_, hval⟩
  ext y
  have := DFunLike.congr_fun (hcomm v) (ψ.onVertex v y)
  change f1.onVertex v (t1.incl.onVertex v y) =
    f2.onVertex v (t2.incl.onVertex v (ψ.onVertex v y))
  change f1.onVertex v (t1.incl.onVertex v (φ.onVertex v (ψ.onVertex v y))) =
    f2.onVertex v (t2.incl.onVertex v (ψ.onVertex v y)) at this
  rw [hφψ] at this
  exact this

/-- The converse move: `tp(t₁/A) = tp(t₂ ↾ ψ / A)` gives `tp(t₁ ↾ φ / X) = tp(t₂/X)` when
`ψ ∘ φ` is the identity of `X`. -/
theorem infra_79s_sameGalois_restrict_cancel {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X A : W.Object μ hμ}
    (φ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
    (hφ : W.permitted (X := X) (Y := A) φ)
    (ψ : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ X))
    (hψ : W.permitted (X := A) (Y := X) ψ)
    (hψφ : ∀ v x, ψ.onVertex v (φ.onVertex v x) = x) {idx : Type u}
    {t1 : TupleOver K S W hμ A} {t2 : TupleOver K S W hμ X}
    {e1 : t1.idx ≃ idx} {e2 : t2.idx ≃ idx}
    (h : SameGaloisType t1 (t2.restrict ψ hψ) e1 e2) :
    SameGaloisType (t1.restrict φ hφ) t2 e1 e2 := by
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := h
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, fun v => ?_, hval⟩
  ext x
  have := DFunLike.congr_fun (hcomm v) (φ.onVertex v x)
  change f1.onVertex v (t1.incl.onVertex v (φ.onVertex v x)) =
    f2.onVertex v (t2.incl.onVertex v x)
  change f1.onVertex v (t1.incl.onVertex v (φ.onVertex v x)) =
    f2.onVertex v (t2.incl.onVertex v (ψ.onVertex v (φ.onVertex v x))) at this
  rw [hψφ] at this
  exact this

/-- **Theorem 7.9, transport (arbitrary scheme).** All-domination over `A' + b` is preserved
when the base `A'` is renamed along a structural isomorphism `φ : X ≅ A'`. -/
theorem infra_79s_rename {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X A U : W.Object μ hμ}
    (φ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
    (hφ : W.IsStructIso (X := X) (Y := A) φ)
    (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ U))
    (hincl : W.permitted (X := A) (Y := U) incl)
    {bIdx : Type u} (b : bIdx → Occurrence K S (W.asSystem hμ U))
    (h : AllDominated incl hincl bIdx b) :
    AllDominated (SystemArrow.comp φ incl)
      (W.comp φ incl (W.structural_iso X A φ hφ) hincl) bIdx b := by
  classical
  have hb := W.isStructIso_bijective X A φ hφ
  have hφp : W.permitted (X := X) (Y := A) φ := W.structural_iso X A φ hφ
  let ψ := infra79sInvArrow φ hb
  have hψ : W.permitted (X := A) (Y := X) ψ := by
    refine W.coherent ψ (SystemArrow.refl _) φ
      (W.structural_iso A A _ (W.isStructIso_refl A)) hφp (fun v => ?_)
    ext y
    exact infra_79s_invArrow_right φ hb v y
  intro cIdx c hc
  obtain ⟨ι, Z, hι, hZ⟩ := h cIdx c hc
  let baseA := asTuple incl hincl (seqJoint b c)
  let Z' : ι → Occurrence K S (W.asSystem hμ X) := fun j => ψ.mapOcc (Z j)
  refine ⟨ι, Z', hι, ?_⟩
  intro q' e' hq'ν hmarg hdiag
  -- Read the competitor over `A` along `ψ`.
  have hmarg' := infra_79s_sameGalois_unrestrict φ hφp ψ hψ (infra_79s_invArrow_right φ hb)
    (t1 := baseA.marginal (Equiv.refl _)) (t2 := q'.marginal e') hmarg
  have hdiag' : W.DiagramEq (X := baseA.host) (Y := (q'.restrict ψ hψ).host)
      (alignJoint (Equiv.refl _) (typeJoint (p := baseA) Z))
      (alignJoint e' (typeJoint (p := q'.restrict ψ hψ) Z)) := by
    have hz : typeJoint (p := baseA.restrict φ hφp) Z' = typeJoint (p := baseA) Z := by
      funext j
      rcases j with k | j
      · rfl
      · change (⟨(Z j).1, incl.onVertex (Z j).1 (φ.onVertex (Z j).1
          (ψ.onVertex (Z j).1 (Z j).2))⟩ : Occurrence K S (W.asSystem hμ U)) = _
        rw [infra_79s_invArrow_right φ hb]
        rfl
    have hz' : typeJoint (p := q'.restrict ψ hψ) Z = typeJoint (p := q') Z' := by
      funext j
      rcases j with k | j <;> rfl
    rw [hz', ← hz]
    exact hdiag
  have hA := hZ (q'.restrict ψ hψ) e' hq'ν hmarg' hdiag'
  exact infra_79s_sameGalois_restrict_cancel φ hφp ψ hψ (infra_79s_invArrow_left φ hb) hA
end
end AEC
