/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sEbMatrix
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra613sBounded
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedCongr

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the free-extension transfer: copies computing a list's type over a base A (tests below λ,
  exception estimate) still compute it over a larger base B, with the same estimate, when its type
  over B is free from A
- excerpt: aec.tex 2969 "Approximations placed in a later intervening successor base still compute
  it over X_i by the free-extension theorem. Their copies lie in R_i."
- note: piece of `infra_78s_eb_req2`. Planned proof: if `|κI| ≤ |Z| + ℵ₀` the bound is trivial;
  otherwise the copies form an approximation sequence over A at test size `|Z|` (the exception
  estimate, `|κI × J| < κ`), a query `Z` from B has a sequence-move `Z₀` in A
  (`infra_613s_common_move`), tied freeness answers `Z` as the type answers `Z₀`, and every copy
  good at `Z₀` is good at `Z` (the move, read in `Y_B` along `g`, `W.diagram_preserved`). Proved
  (Dec 8) along this plan. Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Free-extension transfer of copies.** -/
theorem infra_78s_er_transfer {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ κ : Cardinal.{u}}
    {hκ : κ ∈ W.eligible} (hμκ : μ ≤ κ) {A B YA YB : W.Object κ hκ}
    (f : SystemArrow K S (W.asSystem hκ A) (W.asSystem hκ B)) (hf : W.permitted (X := A) (Y := B) f)
    (jA : SystemArrow K S (W.asSystem hκ A) (W.asSystem hκ YA))
    (hjA : W.permitted (X := A) (Y := YA) jA)
    (jB : SystemArrow K S (W.asSystem hκ B) (W.asSystem hκ YB))
    (hjB : W.permitted (X := B) (Y := YB) jB)
    (g : SystemArrow K S (W.asSystem hκ YA) (W.asSystem hκ YB))
    (hg : W.permitted (X := YA) (Y := YB) g)
    (hsq : SystemArrow.comp f jB = SystemArrow.comp jA g)
    {J : Type u} (v : J → Occurrence K S (W.asSystem hκ YA))
    (hfree : General.IsTiedFree f ((asTuple jB hjB (g.mapOcc ∘ v)).restrict f hf)
      (asTuple jB hjB (g.mapOcc ∘ v)) (Equiv.refl _))
    {κI : Type u} (fam : κI → J → Occurrence K S (W.asSystem hκ A)) (hcb : #(κI × J) < κ)
    (hexc : ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ A)), #ι < μ →
      #{l : κI // ¬ W.DiagramEq (X := YA) (Y := A)
        (typeJoint (p := asTuple jA hjA v) Z) (seqJoint (fam l) Z)} ≤ #ι + ℵ₀)
    {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ B)) (hι : #ι < μ) :
    #{l : κI // ¬ W.DiagramEq (X := YB) (Y := B)
      (typeJoint (p := asTuple jB hjB (g.mapOcc ∘ v)) Z) (seqJoint (f.mapOcc ∘ fam l) Z)} ≤
      #ι + ℵ₀ := by
  classical
  by_cases htriv : #κI ≤ #ι + ℵ₀
  · exact (Cardinal.mk_subtype_le _).trans htriv
  push Not at htriv
  have hinf : ℵ₀ ≤ κ := W.eligible_infinite κ hκ
  obtain ⟨l0⟩ := Cardinal.mk_ne_zero_iff.1 (pos_of_gt htriv).ne'
  have hJ : #J < κ :=
    (Cardinal.mk_le_of_injective (f := fun a : J => (l0, a)) (fun a b h =>
      (Prod.mk.inj h).2)).trans_lt hcb
  -- the copies' answers, read in `Y_B` along `g`
  have hpush : ∀ {β : Type u} (Z0 : β → Occurrence K S (W.asSystem hκ A)), #β < μ → ∀ l,
      W.DiagramEq (X := YA) (Y := A) (typeJoint (p := asTuple jA hjA v) Z0) (seqJoint (fam l) Z0) →
      W.DiagramEq (X := YB) (Y := A)
        (typeJoint (p := (asTuple jB hjB (g.mapOcc ∘ v)).restrict f hf) Z0)
          (seqJoint (fam l) Z0) := by
    intro β Z0 hβ l h
    have hc : #(J ⊕ β) < κ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt hinf hJ (hβ.trans_le hμκ)
    have hp := W.diagram_preserved YA YB g hg (typeJoint (p := asTuple jA hjA v) Z0) hc hc
    have heq : (fun i => (⟨(typeJoint (p := asTuple jA hjA v) Z0 i).1,
          g.onVertex _ (typeJoint (p := asTuple jA hjA v) Z0 i).2⟩ :
          Occurrence K S (W.asSystem hκ YB))) =
        typeJoint (p := (asTuple jB hjB (g.mapOcc ∘ v)).restrict f hf) Z0 := by
      funext x
      cases x with
      | inl a => rfl
      | inr b =>
        change _ = (⟨(Z0 b).1, (SystemArrow.comp f jB).onVertex (Z0 b).1 (Z0 b).2⟩ :
          Occurrence K S (W.asSystem hκ YB))
        rw [hsq]; rfl
    rw [heq] at hp
    exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hp) h
  let seq0 : ApproximationSequence ((asTuple jB hjB (g.mapOcc ∘ v)).restrict f hf) :=
    { τ := #ι
      κIndex := κI
      family := fam
      concat_bounded := hcb
      few_exceptions := fun Z' hZ' =>
        (Cardinal.mk_subtype_mono (fun l hb hgd => hb (hpush Z' (hZ'.trans_lt hι) l hgd))).trans
          (hexc Z' (hZ'.trans_lt hι)) }
  obtain ⟨Z1, hm1, -⟩ := infra_613s_common_move hW f hf seq0 seq0 Z (hι.trans_le hμκ)
  have hT := hfree seq0 Z Z1 htriv le_rfl (hι.trans_le hμκ) hm1
  have hT' : W.DiagramEq (X := YB) (Y := YB)
      (typeJoint (p := (asTuple jB hjB (g.mapOcc ∘ v)).restrict f hf) Z1)
      (typeJoint (p := asTuple jB hjB (g.mapOcc ∘ v)) Z) := by
    exact infra_79s_dEq_transport hT (Equiv.refl _) (fun b => rfl) (fun b => by cases b <;> rfl)
  refine (Cardinal.mk_subtype_mono (fun l hbad hgd =>
    hbad ?_)).trans (seq0.few_exceptions Z1 le_rfl)
  exact W.diagram_trans _ _ _ _ _ _
    (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hT') hgd) (hm1 l)

end
end AEC
