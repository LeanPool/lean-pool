/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.FreeLimitCompletions.BasicGenerates
public import LeanPool.FreeLimitCompletions.Bicolimits
public import LeanPool.FreeLimitCompletions.Saturation

/-!
# The algebraic categories are the categories with a small presentation

Let `D` be a class of limits and colimits, small or not. A category is algebraic relative to `D`,
that is, obtained from a small set by a small transfinite sequence of steps, if and only if it is
the universal model of a small sketch with cones and cocones with types in `D`. If `D` is small, the
algebraic categories with small sets of arrows are the essentially small categories with the limits
and colimits of `D`.

## Main results

* `isDAlgebraic_iff_hasSmallPresentation`: the first theorem;
* `isDAlgebraic_iff_essentiallySmall`: the second one.

## References

* A. Grothendieck, lectures on topos theory, Buffalo (1973), unpublished: the notion of basic family
  and the question whether every generating family is basic
* G. M. Kelly, *Basic concepts of enriched category theory*, Reprints in Theory and Applications of
  Categories 10 (2005), Chapter 6
* J. Adámek, J. Rosický, *Locally presentable and accessible categories*, London Math. Soc. Lecture
  Note Series 189, Cambridge University Press (1994), Section 2.F, for the sketches
-/

@[expose] public section

universe w u v u₀ v₀ ℓ

open CategoryTheory Limits Functor

namespace LeanPool.FreeLimitCompletions

noncomputable section

section Good

variable {D : ShapeClass.{w, w + 1}} {R R' : Type (w + 1)} [Category.{w} R] [Category.{w} R']

theorem HasSmallPresentation.of_equivalence (h : HasSmallPresentation D R) (e : R ≌ R') :
    HasSmallPresentation D R' := by
  obtain ⟨A, _, S, j, hL, hM, hj⟩ := h
  exact ⟨A, _, S, j ⋙ e.functor, hL, hM, hj.hasDLimits.of_equivalence e,
    hj.isModel.comp (isDFunctor_equivalence _),
    fun X _ _ => ((hj.isUniversalFor X).comp_equivalence e).exists_lift,
    fun X _ _ => ((hj.isUniversalFor X).comp_equivalence e).bijective⟩

/-- The same cones and cocones, indexed by small types. -/
def ConeFamily.shrink {A : Type u₀} [Category.{v₀} A] (S : ConeFamily.{w, w + 1, v₀, u₀, ℓ} D A)
    [Small.{w} S.L] [Small.{w} S.M] : ConeFamily.{w, w + 1, v₀, u₀, w} D A where
  L := Shrink.{w} S.L
  shapeL l := S.shapeL ((equivShrink _).symm l)
  diagL l := S.diagL ((equivShrink _).symm l)
  cone l := S.cone ((equivShrink _).symm l)
  M := Shrink.{w} S.M
  shapeM m := S.shapeM ((equivShrink _).symm m)
  diagM m := S.diagM ((equivShrink _).symm m)
  cocone m := S.cocone ((equivShrink _).symm m)

theorem ConeFamily.isModel_shrink_iff {A : Type u₀} [Category.{v₀} A]
    (S : ConeFamily.{w, w + 1, v₀, u₀, ℓ} D A) [Small.{w} S.L] [Small.{w} S.M] {C : Type u}
    [Category.{v} C] (G : A ⥤ C) : S.shrink.IsModel G ↔ S.IsModel G :=
  ⟨fun h => ⟨(equivShrink S.L).symm.surjective.forall.2 h.1,
    (equivShrink S.M).symm.surjective.forall.2 h.2⟩, fun h => ⟨fun _ => h.1 _, fun _ => h.2 _⟩⟩

/-- A category with a small presentation is algebraic. -/
theorem HasSmallPresentation.isDAlgebraic (h : HasSmallPresentation D R) : IsDAlgebraic D R := by
  obtain ⟨a, b, P, hP, -⟩ := h.exists_isCore (κ := PEmpty) PEmpty.elim
  have := hP.essentiallySmall
  have := hP.hasDLimits
  let e := equivSmallModel.{w} P.FullSubcategory
  let S := coreCones (D := D) a b e.functor
  have : Small.{w} S.L := small_coreCones_L hP.small _
  have : Small.{w} S.M := small_coreCones_M hP.small _
  have hS {X : Type (w + 1)} [Category.{w} X] (G : SmallModel.{w} P.FullSubcategory ⥤ X) :
      S.shrink.IsModel G ↔ IsDFunctor (D.subset a b) (e.functor ⋙ G) :=
    (S.isModel_shrink_iff G).trans
      (isModel_coreCones_iff (a := a) (b := b) (H := e.functor) G)
  have hj : IsPresentedBy S.shrink (e.inverse ⋙ P.ι) := by
    obtain ⟨_, _, _, _, _, _, h⟩ := h
    refine ⟨h.hasDLimits, (hS _).2 (hP.isDFunctor_ι.of_iso _
      (isoWhiskerRight e.unitIso P.ι)), fun X _ _ G hG => ?_, fun X _ _ r r' hr hr' => ?_⟩
    · obtain ⟨r, hr, ⟨c⟩⟩ := hP.exists_lift X _ ((hS G).1 hG)
      exact ⟨r, hr, ⟨isoWhiskerLeft e.inverse c ≪≫ isoWhiskerRight e.counitIso G⟩⟩
    · let W := (whiskeringLeft (SmallModel.{w} P.FullSubcategory) _ X).obj e.inverse
      exact Function.Bijective.comp (g := fun τ : P.ι ⋙ r ⟶ P.ι ⋙ r' => whiskerLeft e.inverse τ)
        ⟨W.map_injective, W.map_surjective⟩ (hP.bijective X r r' hr hr')
  exact ⟨_, _, hj.isDBasic _ (hasRules_hasSmallPresentation D)⟩

/-- A step from a category with a small presentation gives a category with a small presentation. -/
theorem IsStep.hasSmallPresentation (hR : HasSmallPresentation D R) {F : R ⥤ R'}
    (h : IsStep D F) : HasSmallPresentation D R' := by
  obtain ⟨κ, s, h⟩ | ⟨κ, a, b, f, g, h⟩ | ⟨κ, a, b, γ, h⟩ := h
  · obtain ⟨X, _, F', hX, h'⟩ := hR.exists_isDLocalisation s
    obtain ⟨e⟩ := h'.nonempty_equiv h
    exact hX.of_equivalence e
  · obtain ⟨X, _, F', hX, h'⟩ := hR.exists_isDEqualisation f g
    obtain ⟨e⟩ := h'.nonempty_equiv h
    exact hX.of_equivalence e
  · obtain ⟨X, _, F', γ', hX, h'⟩ := hR.exists_isArrowAdjunction a b
    obtain ⟨e⟩ := h'.nonempty_equiv h
    exact hX.of_equivalence e

namespace BasicSequence

attribute [local instance] linearOrder orderBot orderTop succOrder wellFoundedLT

variable {I : Type w} {i : I → R} (s : BasicSequence D i)

/-- Every stage of a basic sequence has a small presentation. -/
theorem hasSmallPresentation_stage (j : s.J) : HasSmallPresentation D (s.Φ.obj j) := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    obtain rfl := hj.eq_bot
    obtain ⟨X, _, b, hX, hb⟩ := exists_isFreeCompletion_hasSmallPresentation D I
    obtain ⟨e⟩ := hb.nonempty_equiv s.isFreeCompletion
    exact hX.of_equivalence e
  | succ j hj ih => exact (s.isStep j hj).hasSmallPresentation ih
  | isSuccLimit j hj ih =>
    obtain ⟨X, _, G, hG, hX⟩ := exists_isBicolimitD_hasSmallPresentation (D := D)
      ((Set.principalSegIio j).monotone.functor ⋙ s.Φ) (fun k => ih k.val k.property)
      fun f => s.isDFunctor _
    obtain ⟨e⟩ := hG.nonempty_equiv (s.isBicolimit j hj)
    exact hX.of_equivalence e

end BasicSequence

/-- **For every class `D`, a category is
algebraic if and only if it has a small presentation**: it is the universal model, in `Cat_D`, of a
small family of conditions on a small category. -/
theorem isDAlgebraic_iff_hasSmallPresentation :
    IsDAlgebraic D R ↔ HasSmallPresentation D R := by
  refine ⟨fun ⟨I, i, ⟨s⟩⟩ => ?_, fun h => h.isDAlgebraic⟩
  let _ := s.orderTop
  exact (s.hasSmallPresentation_stage ⊤).of_equivalence s.equiv

end Good

/-- **If `D` is small, a category with the limits and colimits of `D` and with small sets of arrows
is algebraic if and only if it is essentially small.** -/
theorem isDAlgebraic_iff_essentiallySmall {D : ShapeClass.{w, w + 1}} (hD : D.IsSmall)
    (R : Type (w + 1)) [Category.{w} R] [HasDLimits D R] :
    IsDAlgebraic D R ↔ EssentiallySmall.{w} R := by
  constructor
  · rintro ⟨I, i, hi⟩
    exact (hi.dGenerates D).essentiallySmall hD
  · intro _
    let e := equivSmallModel.{w} R
    have : HasDLimits D (SmallModel.{w} R) := HasDLimits.of_equivalence inferInstance e
    exact ⟨_, _, isDBasic_of_small hD (hasRules_hasSmallPresentation D) e.symm⟩

end

end LeanPool.FreeLimitCompletions
