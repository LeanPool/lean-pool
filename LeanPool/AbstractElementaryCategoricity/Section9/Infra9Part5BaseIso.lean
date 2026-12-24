/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MarkTypeIsoGeneral
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedCongr

/-!
- result: Lemma 9.5 (Joint diagrams on the boundary), successor step
- source: source/openai-tex/build/sections/09-marked-boundaries.tex:504-512
- step: Base homogeneity replaces the base arrow `e` by an isomorphism agreeing with it on a
  bounded list; relative isolation then carries the type claim along the isomorphism.
- excerpt: "To pass from this type equality to the full pair diagrams, retain an arbitrary bounded
  tuple a from the lower face X⁻. The marginal of b⁺ over X⁺ is the prescribed free lift from
  e(X⁻). Relative isolation of the source type of (b⁻, v) … Base homogeneity gives an
  isomorphism X⁻ ≃ X⁺ matching a and these lists with their images under e, since e preserves
  their joint bounded diagram. The transport assertion … says that this isomorphism carries the
  whole source type to the type of (b⁺, h(v))."
- proof: the isolating fragment `Z` of `tp(b⁻, v / X⁻)` (Definition 7.4, all-domination of the
  pair) is the bounded list the paper's approximation lists compute the type from. Base
  homogeneity (`diagram_preserved`, `diagram_iso`) gives an isomorphism `e'` agreeing with `e` on
  `a` and `Z`. Along `e'` the mark marginal is the prescribed one (`P.CommutesWithIso`, positional
  matching; `infra_82_mark_type_iso_general`), and the diagram over `Z` is that of the type claim
  along `e` (`infra_79s_diagramEq_of_sameGalois`). Relative isolation then gives the type along
  `e'`. This uses the paper's ingredients (relative isolation of the source type, base
  homogeneity, the prescribed mark marginal) and stays over `X⁻` instead of computing the free
  lift over `X⁺` by Theorem 6.10; the conclusion is the same.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Base homogeneity at one level: a permitted arrow between two objects at the same level
agrees on any bounded list with a structural isomorphism. -/
theorem infra_9_5_iso_extending {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν} (hlev : μ = ν)
    (e : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
    (he : W.permitted (X := A) (Y := B) e)
    {α : Type u} (xs : α → Occurrence K S (W.asSystem hμ A)) (hα : #α < μ) :
    ∃ (e' : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
      (_he' : W.permitted (X := A) (Y := B) e'),
      (∀ v, Function.Bijective (e'.onVertex v)) ∧ ∀ i, e'.mapOcc (xs i) = e.mapOcc (xs i) := by
  subst hlev
  have hd := W.diagram_preserved A B e he xs hα hα
  obtain ⟨f, hf, hfx⟩ := (W.diagram_iso A B xs _ hα).1 hd
  exact ⟨f, W.structural_iso A B f hf, W.isStructIso_bijective A B f hf, fun i => (hfx i).symm⟩

/-- **Lemma 9.5, successor step: replacing the base arrow by an isomorphism.** Over a working
package with a prescription commuting with isomorphisms, at sufficiently closed levels: if the
type of `(v, b⁻)` over `X⁻` equals the restriction along `e : X⁻ → X⁺` of the type of
`(v', b⁺)` (marks matched by position), then for every bounded tuple `a` of `X⁻` some
isomorphism `e' : X⁻ ≃ X⁺` agreeing with `e` on `a` carries the same type equality. -/
theorem infra_9_5_base_iso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) (hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, EligibleSubclass R T ∧
      ∀ (M N : MarkedPair K S W P), M.μ ∈ T → M.μ = N.μ →
        ∀ (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X))
          (he : W.permitted (X := M.X) (Y := N.X) e)
          {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y))
          (t' : ι → Occurrence K S (W.asSystem N.hμ N.Y)), #ι < M.μ →
          SameGaloisType (asTuple M.incl M.incl_arrow (Sum.elim t M.b))
            (markedJointOver M N e he (M.realEq.trans (((P.arity M.hμ M.X).trans
              (P.arity N.hμ N.X).symm).trans N.realEq.symm)) t')
            (Equiv.refl _) (Equiv.refl _) →
          ∀ {β : Type u} (a : β → Occurrence K S (W.asSystem M.hμ M.X)), #β < M.μ →
          ∃ (e' : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X))
            (he' : W.permitted (X := M.X) (Y := N.X) e'),
            (∀ v, Function.Bijective (e'.onVertex v)) ∧
            (∀ j, e'.mapOcc (a j) = e.mapOcc (a j)) ∧
            SameGaloisType (asTuple M.incl M.incl_arrow (Sum.elim t M.b))
              (markedJointOver M N e' he' (M.realEq.trans (((P.arity M.hμ M.X).trans
                (P.arity N.hμ N.X).symm).trans N.realEq.symm)) t')
              (Equiv.refl _) (Equiv.refl _) := by
  obtain ⟨T, hT, hamalg⟩ := infra_79s_amalgam_subclass W hpack R hR
  refine ⟨T, hT, ?_⟩
  intro M N hMT hlev e he ι t t' hι hTC β a hβ
  let σ : M.bIdx ≃ N.bIdx := M.realEq.trans
    (((P.arity M.hμ M.X).trans (P.arity N.hμ N.X).symm).trans N.realEq.symm)
  have hinf : ℵ₀ ≤ M.μ := W.eligible_infinite M.μ M.hμ
  have hb : #M.bIdx < M.μ := by
    have : Finite M.bIdx := Finite.of_equiv _ (M.realEq.trans (P.arity M.hμ M.X)).symm
    exact (Cardinal.lt_aleph0_of_finite _).trans_le hinf
  -- relative isolation of `tp(b⁻, v / X⁻)` (Definition 7.4)
  obtain ⟨γ, Z, hγ, H⟩ := M.dominated ι t hι
  -- base homogeneity: an isomorphism agreeing with `e` on `a` and on the fragment
  have hβγ : #(β ⊕ γ) < M.μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinf hβ hγ
  obtain ⟨e', he', hbij, hagree⟩ := infra_9_5_iso_extending hlev e he (Sum.elim a Z) hβγ
  refine ⟨e', he', hbij, fun j => hagree (Sum.inl j), ?_⟩
  -- the competitor `(b⁺, v')`, read over `X⁻` along `e'`
  let q' : TupleOver K S W M.hμ M.X :=
    ⟨N.μ, N.hμ, N.Y, SystemArrow.comp e' N.incl, W.comp e' N.incl he' N.incl_arrow,
      M.bIdx ⊕ ι, seqJoint (fun j => N.b (σ j)) t'⟩
  -- the mark marginal along `e'` is the prescribed one
  have hmark : SameGaloisType (asTuple M.incl M.incl_arrow M.b)
      (infra82MarkOverIso M N e' he' σ) (Equiv.refl _) (Equiv.refl _) := by
    obtain ⟨ρ, hρ, Zt, f, g, hf, hg, sq, vals⟩ :=
      infra_82_mark_type_iso_general hpack P hiso M N hlev (hamalg M.μ hMT M.hμ) e' he' hbij
    refine ⟨ρ, hρ, Zt, f, g, hf, hg, sq, fun i => ?_⟩
    have hv := vals (σ i)
    change f.mapOcc (M.b (σ.symm (σ i))) = g.mapOcc (N.b (σ i)) at hv
    rw [show σ.symm (σ i) = i from σ.symm_apply_apply i] at hv
    exact hv
  have hmarg : SameGaloisType
      ((asTuple M.incl M.incl_arrow (seqJoint M.b t)).marginal (Equiv.refl _))
      (q'.marginal (Equiv.refl _)) (Equiv.refl M.bIdx) (Equiv.refl M.bIdx) := by
    obtain ⟨ρ, hρ, Zt, f, g, hf, hg, sq, vals⟩ := hmark
    exact ⟨ρ, hρ, Zt, f, g, hf, hg, sq, vals⟩
  -- the diagram over the fragment, from the type claim along `e`
  have hjoint : #((ι ⊕ M.bIdx) ⊕ γ) < M.μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_sum, Cardinal.lift_id,
      Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinf (Cardinal.add_lt_of_lt hinf hι hb) hγ
  have hD := infra_79s_diagramEq_of_sameGalois hTC Z hjoint
    (by change _ < N.μ; rw [← hlev]; exact hjoint)
  let π : (M.bIdx ⊕ ι) ⊕ γ ≃ (ι ⊕ M.bIdx) ⊕ γ :=
    Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)
  have hdiag : W.DiagramEq (X := M.Y) (Y := q'.host)
      (alignJoint (Equiv.refl _)
        (typeJoint (p := asTuple M.incl M.incl_arrow (seqJoint M.b t)) Z))
      (alignJoint (Equiv.refl _) (typeJoint (p := q') Z)) := by
    refine infra_79s_dEq_transport hD π (fun x => ?_) (fun x => ?_)
    · rcases x with (j | i) | k <;> rfl
    · rcases x with (j | i) | k
      · rfl
      · rfl
      · change (⟨(Z k).1, N.incl.onVertex (Z k).1 (e'.onVertex (Z k).1 (Z k).2)⟩ :
            Occurrence K S (W.asSystem N.hμ N.Y)) =
          ⟨(Z k).1, N.incl.onVertex (Z k).1 (e.onVertex (Z k).1 (Z k).2)⟩
        have hk := hagree (Sum.inr k)
        change (⟨(Z k).1, e'.onVertex (Z k).1 (Z k).2⟩ :
            Occurrence K S (W.asSystem N.hμ N.X)) = ⟨(Z k).1, e.onVertex (Z k).1 (Z k).2⟩ at hk
        rw [eq_of_heq (Sigma.mk.inj hk).2]
  -- relative isolation identifies the two types
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩ :=
    H q' (Equiv.refl _) hlev.symm hmarg hdiag
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun i => ?_⟩
  rcases i with i | j
  · exact hv (Sum.inr i)
  · exact hv (Sum.inl j)

end
end AEC
