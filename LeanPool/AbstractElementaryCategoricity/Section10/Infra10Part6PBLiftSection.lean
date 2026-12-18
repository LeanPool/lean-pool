/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part6PBTesting
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part6PBRestrict

/-!
- result: Proposition 10.6 (Pointed working levels)
- source: source/openai-tex/build/sections/10-geometry.tex:266-276
- step: The restriction of p^{B'} along a pointed arrow B → B' (computed in a section at B's level,
  aec.tex 2802) is p^B.
- note: lifting clause of Proposition 10.6 (aec.tex 4070 'Uniqueness and transitivity of free
  extension prove the assertion for pointed arrows'): the restriction of the nonalgebraic extension
  over B' to B is a nonalgebraic extension of p₀ over B, so it is p^B by uniqueness
  (infra_10_6_pB_testing)
- excerpt: For a pointed model B at such a level, $ p_{0} $ has a unique nonalgebraic extension $
  p^{B} $ over B; it is its free lift. This family lifts freely along pointed arrows, including the
  permitted mixed arrows.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Proposition 10.6, lifting clause: restriction** (aec.tex 4070 "Uniqueness and transitivity of
free extension prove the assertion for pointed arrows"). A nonalgebraic extension `q'` of `p₀` over
`B'` restricts along a pointed arrow `f : B → B'`, in a section at the level of `B` (aec.tex 2802 "A
type over an object at a smaller eligible level is computed in a section of that level"), to a
nonalgebraic extension of `p₀` over `B`; by uniqueness it has the Galois type of `q`. -/
theorem infra_10_6_pB_lift_section (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed)
    (W : WorkingScheme K oneVertexShape.{u}) (hW : IsWorkingPackage W)
    (hlev : ∀ μ ∈ W.eligible, D.lam0 < μ)
    (hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (C : PointedCopies D W) (hPS : C.IsPointedScheme) :
    ∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
      (B : W.Object μ hμ) (B' : W.Object ν hν)
      (f : SystemArrow K oneVertexShape (W.asSystem hμ B) (W.asSystem hν B'))
      (_hf : W.permitted (X := B) (Y := B') f)
      (q : TupleOver K oneVertexShape.{u} W hμ B) (q' : TupleOver K oneVertexShape.{u} W hν B')
      (e : q.idx ≃ q'.idx),
      Nonempty (q.idx ≃ PUnit.{u + 1}) → q.ν = μ → q'.ν = ν → q.NonAlg → q'.NonAlg →
      q.ExtendsP0 D C → q'.ExtendsP0 D C →
      ∃ (r : TupleOver K oneVertexShape.{u} W hμ B) (er : r.idx ≃ q'.idx),
        TupleOver.SectionRestrictOf f q' r er ∧
          SameGaloisType q r (e.trans er.symm) (Equiv.refl r.idx) := by
  classical
  intro μ ν hμ hν B B' f hf q q' e hsing hqν hq'ν hq hq' hqx hq'x
  have hBD := hPS.realizesDiagram B
  obtain ⟨hcl, hperm, honto, hdg⟩ := hPS
  have hμc : LamClosedLevel K μ := hcl μ hμ
  have hinf : ℵ₀ ≤ μ := hμc.1.le
  have hls : ls K ≤ μ := hμc.closedLevel.ls_lt.le
  set H2 := (W.asSystem q'.hν q'.host).obj PUnit.unit with hH2def
  have hH2 : K.Mem H2 := (W.asSystem q'.hν q'.host).inK PUnit.unit
  have hBm : K.Mem ((W.asSystem hμ B).obj PUnit.unit) := (W.asSystem hμ B).inK PUnit.unit
  let fv := f.onVertex PUnit.unit
  let ι2 := q'.incl.onVertex PUnit.unit
  have hfv : K.Strong fv := f.onVertex_strong _
  have hι2 : K.Strong ι2 := q'.incl.onVertex_strong _
  have hBc : Model.card ((W.asSystem hμ B).obj PUnit.unit) = μ := W.vertex_card hμ B PUnit.unit
  have hμH : μ ≤ Model.card H2 := by
    rw [← hBc]; exact Cardinal.mk_le_of_injective (ι2.comp fv).injective
  -- the singleton coordinates
  have hs' : Nonempty (q'.idx ≃ PUnit.{u + 1}) := ⟨e.symm.trans (Classical.choice hsing)⟩
  have hidx : #q'.idx ≤ μ := by
    obtain ⟨ε⟩ := hs'
    rw [Cardinal.mk_congr ε, Cardinal.mk_punit]; exact Cardinal.one_le_aleph0.trans hinf
  -- a section of the host of `q'` at the level of `B`, through `f[B]` and the point
  obtain ⟨Sm, sm, hSm, hsm, hSmc, hcov⟩ := exists_strong_hull_exact_card K μ hls hinf H2 hH2 hμH
    (Set.range (ι2.comp fv) ∪ Set.range (fun j => (q'.val j).2))
    (by
      refine (Cardinal.mk_union_le _ _).trans ?_
      refine (add_le_add (Cardinal.mk_range_le.trans hBc.le)
        (Cardinal.mk_range_le.trans hidx)).trans ?_
      rw [Cardinal.add_eq_self hinf])
  have hcB : ∀ x, ∃ y, sm y = (ι2.comp fv) x := fun x => hcov _ (Or.inl ⟨x, rfl⟩)
  let jB := factorEmbedding (ι2.comp fv) sm hcB
  have hιf : K.Strong (ι2.comp fv) := K.strong_trans _ _ hfv hι2
  have hjB : K.Strong jB := strongFactorEmbedding (ι2.comp fv) sm hιf hsm hcB
  have hjBc : ∀ x, sm (jB x) = ι2 (fv x) := fun x =>
    congrArg (fun g => g x) (factorEmbedding_comp (ι2.comp fv) sm hcB)
  have hpt : ∀ j, ∃ y, sm y = (q'.val j).2 := fun j => hcov _ (Or.inr ⟨j, rfl⟩)
  let bj : q'.idx → Sm.carrier := fun j => Classical.choose (hpt j)
  have hbj : ∀ j, sm (bj j) = (q'.val j).2 := fun j => Classical.choose_spec (hpt j)
  -- the section with the carried copy is a pointed model of size µ, hence an object
  let P : PointedModel K D :=
    { M := Sm
      copy := jB.comp (C.copy B)
      copy_strong := K.strong_trans _ _ (C.strong B) hjB
      hasDiagram := D.Delta_strong _ Sm (C.copy B) jB hBm hSm hjB (C.delta B) }
  obtain ⟨X, ee, hee⟩ := (honto _ hμ P hSm hSmc).mp (hBD.map jB hjB (fun _ => rfl))
  have hee_s : K.Strong ee.toEmbedding := strong_of_equiv K ee hSm
  have hXm : K.Mem ((W.asSystem hμ X).obj PUnit.unit) := (W.asSystem hμ X).inK PUnit.unit
  have hees : K.Strong ee.symm.toEmbedding := strong_of_equiv K ee.symm hXm
  let g : SystemArrow K oneVertexShape (W.asSystem hμ B) (W.asSystem hμ X) :=
    ⟨fun _ => ee.toEmbedding.comp jB, fun _ => K.strong_trans _ _ hjB hee_s, fun hs => hs.elim⟩
  have hg : W.permitted (X := B) (Y := X) g := (hperm _ _ hμ hμ B X g).mpr fun a => hee a
  let r : TupleOver K oneVertexShape.{u} W hμ B :=
    ⟨μ, hμ, X, g, hg, q'.idx, fun j => ⟨PUnit.unit, ee (bj j)⟩⟩
  -- the arrow of the section into the host of `q'` (a mixed pointed arrow)
  let s : SystemArrow K oneVertexShape (W.asSystem hμ X) (W.asSystem q'.hν q'.host) :=
    ⟨fun _ => sm.comp ee.symm.toEmbedding, fun _ => K.strong_trans _ _ hees hsm, fun hs => hs.elim⟩
  have hcopyB' : ∀ a, fv (C.copy B a) = C.copy B' a := C.arrow B B' f hf
  have hcopyH : ∀ a, ι2 (C.copy B' a) = C.copy q'.host a := C.arrow B' q'.host q'.incl q'.incl_arrow
  have hs : W.permitted (X := X) (Y := q'.host) s := by
    refine (hperm _ _ hμ q'.hν X q'.host s).mpr fun a => ?_
    change sm (ee.symm (C.copy X a)) = C.copy q'.host a
    rw [← hee a]
    change sm (ee.symm (ee (jB (C.copy B a)))) = C.copy q'.host a
    rw [FirstOrder.Language.Equiv.symm_apply_apply, hjBc, hcopyB', hcopyH]
  have hrν : r.ν = μ := rfl
  -- `r` is a nonalgebraic extension of `p₀` over `B`
  have hr : r.NonAlg := by
    intro j x hx
    have hx' : ee (jB x) = ee (bj j) := hx
    have := congrArg sm (ee.injective hx')
    rw [hjBc, hbj] at this
    exact hq' j (fv x) this
  have hrx : r.ExtendsP0 D C := by
    intro j
    have h1 := hq'x j
    have hc : (q'.incl.onVertex PUnit.unit).comp (C.copy B') = sm.comp (jB.comp (C.copy B)) := by
      ext a; change ι2 (C.copy B' a) = sm (jB (C.copy B a)); rw [hjBc, hcopyB']
    have h1' : D.realizes H2 (sm.comp (jB.comp (C.copy B))) (sm (bj j)) := by
      rw [← hc, hbj]; exact h1
    have h2 := (D.realizes_strong hD (jB.comp (C.copy B)) sm hSm hH2
      (K.strong_trans _ _ (C.strong B) hjB) hsm (bj j)).mp h1'
    exact (D.realizes_strong hD (jB.comp (C.copy B)) ee.toEmbedding hSm hXm
      (K.strong_trans _ _ (C.strong B) hjB) hee_s (bj j)).mpr h2
  refine ⟨r, Equiv.refl _, ⟨hrν, s, hs, ?_, ?_⟩, ?_⟩
  · intro v
    ext x
    change sm (ee.symm (ee (jB x))) = ι2 (fv x)
    rw [FirstOrder.Language.Equiv.symm_apply_apply]
    exact hjBc x
  · intro j
    change (⟨PUnit.unit, sm (ee.symm (ee (bj j)))⟩ : Occurrence K oneVertexShape _) = q'.val j
    rw [FirstOrder.Language.Equiv.symm_apply_apply, hbj]
    rfl
  · -- uniqueness of `p^B` at B's level (aec.tex 4070)
    have hsz : (singleModelDataOfCategorical K).g aleph0 + ls K < D.lam0 :=
      Cardinal.add_lt_of_lt (hD0.1.le) (hD0.closedLevel.g_lt le_rfl hD0.1) hD0.closedLevel.ls_lt
    have hPS' : C.IsPointedScheme := ⟨hcl, hperm, honto, hdg⟩
    exact infra_10_6_pB_testing K D hD hD0 W hW hlev hne C hPS' μ hμ B q r (e.trans (Equiv.refl
      _).symm)
      hsing hqν hrν hq hr hqx hrx
      (fun β hβ Z i => infra_10_6_pB_restrict K D hD hD0 hD0.closedLevel.ls_lt.le W hlev C μ hμ B
        q r
        (e.trans (Equiv.refl _).symm) hq hr hqx hrx β (hβ.trans_lt hsz) Z i)

end
end AEC
