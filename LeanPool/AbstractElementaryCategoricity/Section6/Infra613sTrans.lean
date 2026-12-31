/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sTaMove
public import LeanPool.AbstractElementaryCategoricity.Section7.TiedLocalCharacter

/-!
- result: Proposition 6.13 (local character and continuity), arbitrary working scheme
- step: transitivity of tied freeness along `X → A → B` at one level
- excerpt: aec.tex 2938 "At a limit, local character for the finite tuple gives freeness from some
  earlier stage, and transitivity gives freeness from X_0. This is a direct application of
  Proposition 6.13"; aec.tex 2746 "If, in addition, every restriction tp(v/A_i) is free from a
  fixed base X ≤ A_0, then p is free from X."
- note: any-scheme port of `infra_78_tiedFree_trans` (single model,
  `AEC/Section7/TiedLocalCharacter.lean`); the move of a bounded query is `infra_610s_ta_move`
  (saturation, `infra_610s_move_mixed`) at `ν = μ`. Piece of `infra_713s_cont_finite`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Diagram equality transported along pointwise equal lists (any scheme). -/
theorem infra_613s_diagramEq_of_eq {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν} {α : Type u}
    {xs xs' : α → Occurrence K S (W.asSystem hμ X)}
    {ys ys' : α → Occurrence K S (W.asSystem hν Y)}
    (h : W.DiagramEq (X := X) (Y := Y) xs ys)
    (hx : ∀ t, xs t = xs' t) (hy : ∀ t, ys t = ys' t) :
    W.DiagramEq (X := X) (Y := Y) xs' ys' := by
  have h1 : xs = xs' := funext hx
  have h2 : ys = ys' := funext hy
  subst h1 h2
  exact h

/-- **Transitivity of tied freeness (any scheme).** If `q ↾ A` is tied free from `X` along
`g : X → A` and `q` is tied free from `A` along `f : A → B`, then `q` is tied free from `X`
along `g ≫ f`. -/
theorem infra_613s_trans {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X A B : W.Object μ hμ}
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
    (hg : W.permitted (X := X) (Y := A) g)
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (q : TupleOver K S W hμ B)
    (hXA : General.IsTiedFree g ((q.restrict f hf).restrict g hg) (q.restrict f hf)
      (Equiv.refl _))
    (hAB : General.IsTiedFree f (q.restrict f hf) q (Equiv.refl _)) :
    General.IsTiedFree (SystemArrow.comp g f)
      (q.restrict (SystemArrow.comp g f) (W.comp g f hg hf)) q (Equiv.refl _) := by
  classical
  intro seq ι Z Z0 hκ hι hιμ hmove
  let b : ApproximationSequence (q.restrict f hf) :=
    { τ := #ι
      κIndex := seq.κIndex
      family := fun j k => g.mapOcc (seq.family j k)
      concat_bounded := seq.concat_bounded
      few_exceptions := fun {β} Y hY => by
        have hYτ : #β ≤ seq.τ := hY.trans hι
        obtain ⟨Y0, hY0⟩ := infra_610s_ta_move hW g hg le_rfl seq Y (hY.trans_lt hιμ)
        have ht := hXA seq Y Y0 hκ hYτ (hY.trans_lt hιμ) hY0
        refine le_trans ?_ (seq.few_exceptions Y0 hYτ)
        refine Cardinal.mk_le_of_injective (f := fun j => ⟨j.val, fun hgood => j.property ?_⟩)
          (by
            intro j₁ j₂ hj
            apply Subtype.ext
            have := congrArg Subtype.val hj
            exact this)
        have e1 := W.diagram_symm _ _ _ _ ht
        have e2 := W.diagram_trans _ _ _ _ _ _ e1 hgood
        have e3 := W.diagram_trans _ _ _ _ _ _ e2 (hY0 j.val)
        exact infra_613s_diagramEq_of_eq e3 (fun t => by cases t <;> rfl) (fun t => rfl) }
  have hκb : b.τ + ℵ₀ < #b.κIndex := (add_le_add hι le_rfl).trans_lt hκ
  have hιb : #ι ≤ b.τ := le_rfl
  obtain ⟨Z1, hZ1⟩ := infra_610s_ta_move hW f hf le_rfl b Z hιμ
  have hq := hAB b Z Z1 hκb hιb hιμ hZ1
  have hcι : ℵ₀ ≤ #ι + ℵ₀ := le_add_self
  obtain ⟨k, hk1, hk2⟩ := infra_78_exists_outside_two
    {k | ¬ W.DiagramEq (X := q.host) (Y := X)
      (typeJoint (p := q.restrict (SystemArrow.comp g f) (W.comp g f hg hf)) Z0)
      (seqJoint (seq.family k) Z0)}
    {k | ¬ W.DiagramEq (X := q.host) (Y := A)
      (typeJoint (p := q.restrict f hf) Z1) (seqJoint (b.family k) Z1)}
    hcι (seq.few_exceptions Z0 hι) (b.few_exceptions Z1 hιb) hκb
  simp only [Set.mem_ofPred_eq, not_not] at hk1 hk2
  have a1 := W.diagram_trans _ _ _ _ _ _ hk1 (hmove k)
  have a2 := W.diagram_trans _ _ _ _ _ _ a1 (W.diagram_symm _ _ _ _ (hZ1 k))
  have a3 := W.diagram_trans _ _ _ _ _ _ a2 (W.diagram_symm _ _ _ _ hk2)
  exact W.diagram_trans _ _ _ _ _ _ a3 hq

end
end AEC
