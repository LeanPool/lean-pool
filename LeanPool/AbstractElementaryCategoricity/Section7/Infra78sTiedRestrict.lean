/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: restriction of tied freeness along X → A → B ("Its restrictions at every later successor
  are then free from their preceding base")
- excerpt: aec.tex 2983 "Local character makes its type free from some X_j. Its restrictions at
  every later successor are then free from their preceding base"
- note: piece of `infra_78s_st_free`; general-scheme port of `infra_78_tiedFree_restrict`
  (TiedLocalCharacter.lean). Proved (Dec 8): a move along `g` pushes along the permitted `f` to a
  move along `g ≫ f` (`diagram_preserved`), and the anchored joint of `q ↾ A` on `Z` is that of `q`
  on `f(Z)`. Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The tuple coordinates of a long approximation sequence are below the level (any scheme). -/
theorem infra_78s_idx_lt_of_seq {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} {q : TupleOver K S W hμ A}
    (seq : ApproximationSequence q) (hκ : seq.τ + ℵ₀ < #seq.κIndex) :
    #q.idx < μ := by
  have hne : Nonempty seq.κIndex := by
    rw [← Cardinal.mk_ne_zero_iff]
    exact (bot_le.trans_lt hκ).ne'
  obtain ⟨k⟩ := hne
  have hle : #q.idx ≤ #(seq.κIndex × q.idx) := by
    rw [← Cardinal.lift_id #q.idx, ← Cardinal.lift_id #(seq.κIndex × q.idx)]
    exact Cardinal.lift_mk_le'.2 ⟨⟨fun j => (k, j), fun a b h => (Prod.mk.inj h).2⟩⟩
  exact hle.trans_lt seq.concat_bounded

/-- **Restriction of tied freeness (any scheme).** If `q` over `B` is tied free along `X → A → B`
from its restriction to `X`, then `q ↾ A` is tied free along `X → A` from the same restriction. -/
theorem infra_78s_tied_restrict {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X A B : W.Object μ hμ}
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
    (hg : W.permitted (X := X) (Y := A) g)
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (q : TupleOver K S W hμ B)
    (h : General.IsTiedFree (SystemArrow.comp g f)
      (q.restrict (SystemArrow.comp g f) (W.comp g f hg hf)) q (Equiv.refl _)) :
    General.IsTiedFree g ((q.restrict f hf).restrict g hg) (q.restrict f hf) (Equiv.refl _) := by
  intro seq ι Z Z0 hκ hι hιμ hmove
  have hidx : #q.idx < μ :=
    infra_78s_idx_lt_of_seq (q := (q.restrict f hf).restrict g hg) seq hκ
  have hsum : #(q.idx ⊕ ι) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) hidx hιμ
  let fZ : ι → Occurrence K S (W.asSystem hμ B) := fun b => f.mapOcc (Z b)
  have hmove' : General.infra73IsMove (SystemArrow.comp g f) seq fZ Z0 := by
    intro i
    have h1 := hmove i
    let ys := seqJoint
      (fun j => (⟨(seq.family i j).1, g.onVertex (seq.family i j).1 (seq.family i j).2⟩ :
        Occurrence K S (W.asSystem hμ A))) Z
    have h2 := W.diagram_preserved A B f hf ys hsum hsum
    have hpush : (fun t => (⟨(ys t).1, f.onVertex (ys t).1 (ys t).2⟩ :
        Occurrence K S (W.asSystem hμ B))) =
        seqJoint (fun j => (⟨(seq.family i j).1,
          (SystemArrow.comp g f).onVertex (seq.family i j).1 (seq.family i j).2⟩ :
            Occurrence K S (W.asSystem hμ B))) fZ := by
      funext t
      cases t <;> rfl
    rw [hpush] at h2
    exact W.diagram_trans _ _ _ _ _ _ h1 h2
  exact h seq fZ Z0 hκ hι hιμ hmove'

end
end AEC
