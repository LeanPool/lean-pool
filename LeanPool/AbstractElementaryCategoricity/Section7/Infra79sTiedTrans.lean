/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sTaMove
public import LeanPool.AbstractElementaryCategoricity.Section7.TiedDescent

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: transitivity of mixed tied freeness along `X → A → B` at levels `ν ≤ l ≤ μ`
- excerpt: aec.tex 2938 "At a limit, local character for the finite tuple gives freeness from some
  earlier stage, and transitivity gives freeness from X_0. This is a direct application of
  Proposition 6.13"
- note: piece of `infra_79s_lift_continuity`; scheme form of the single-model
  `infra_78_tiedFreeMixed_trans_gen2` (the pushed approximation sequence of `p` is one for `m`; one
  index outside two exception sets). Interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Mixed transitivity of tied freeness (any scheme).** If `m` is the mixed tied free lift of
`p` along `g` and `r` that of `m` along `f`, then `r` is the mixed tied free lift of `p` along
`g ≫ f`. -/
theorem infra_79s_tied_trans {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W)
    {ν l μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hl : l ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {X : W.Object ν hν} {A : W.Object l hl} {B : W.Object μ hμ}
    (g : SystemArrow K S (W.asSystem hν X) (W.asSystem hl A))
    (hg : W.permitted (X := X) (Y := A) g)
    (f : SystemArrow K S (W.asSystem hl A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (p : TupleOver K S W hν X) (m : TupleOver K S W hl A) (r : TupleOver K S W hμ B)
    (e1 : p.idx ≃ m.idx) (e2 : m.idx ≃ r.idx) (hνl : ν ≤ l) (hlμ : l ≤ μ)
    (hXA : General.IsTiedFreeMixed g p m e1) (hAB : General.IsTiedFreeMixed f m r e2) :
    General.IsTiedFreeMixed (SystemArrow.comp g f) p r (e1.trans e2) := by
  classical
  intro seq ι Z Z0 hκ hι hιν hmove
  let b : ApproximationSequence m :=
    { τ := #ι
      κIndex := seq.κIndex
      family := fun j k => g.mapOcc (seq.family j (e1.symm k))
      concat_bounded := by
        have h1 : #(seq.κIndex × m.idx) = #(seq.κIndex × p.idx) :=
          Cardinal.mk_congr (Equiv.prodCongr (Equiv.refl _) e1.symm)
        rw [h1]
        exact seq.concat_bounded.trans_le hνl
      few_exceptions := fun {β} Wq hWq => by
        have hWτ : #β ≤ seq.τ := hWq.trans hι
        obtain ⟨W0, hW0⟩ := infra_610s_ta_move hW g hg hνl seq Wq (hWq.trans_lt hιν)
        have ht := hXA seq Wq W0 hκ hWτ (hWq.trans_lt hιν) hW0
        refine le_trans ?_ (seq.few_exceptions W0 hWτ)
        refine Cardinal.mk_le_of_injective (f := fun j => ⟨j.val, fun hgood => j.property ?_⟩)
          (fun j₁ j₂ hj => Subtype.ext (by simpa using congrArg Subtype.val hj))
        have c3 := W.diagram_trans _ _ _ _ _ _
          (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ ht) hgood) (hW0 j.val)
        have c4 := WorkingScheme.diagramEq_precomp (W := W) _ _ _ _ (Sum.map e1.symm id)
          (Sum.map_injective.mpr ⟨e1.symm.injective, Function.injective_id⟩) c3
        have hx : (fun t => General.infra612Anchored e1 m.incl m.val Wq
            (Sum.map e1.symm id t)) = typeJoint (p := m) Wq := by
          funext t
          rcases t with k | x
          · change m.val (e1 (e1.symm k)) = m.val k
            rw [Equiv.apply_symm_apply]
          · rfl
        have hy : (fun t => seqJoint (fun k => (⟨(seq.family j.val k).1,
            g.onVertex (seq.family j.val k).1 (seq.family j.val k).2⟩ :
              Occurrence K S (W.asSystem hl A))) Wq (Sum.map e1.symm id t)) =
            seqJoint (fun k => g.mapOcc (seq.family j.val (e1.symm k))) Wq := by
          funext t
          rcases t with k | x <;> rfl
        rw [hx, hy] at c4
        exact c4 }
  have hκb : b.τ + ℵ₀ < #b.κIndex := (add_le_add hι le_rfl).trans_lt hκ
  have hιl : #ι < l := hιν.trans_le hνl
  obtain ⟨Z1, hZ1⟩ := infra_610s_ta_move hW f hf hlμ b Z hιl
  have hq := hAB b Z Z1 hκb le_rfl hιl hZ1
  obtain ⟨k, hk1, hk2⟩ := infra_76_two_good
    {k | ¬ W.DiagramEq (X := p.host) (Y := X)
      (typeJoint (p := p) Z0) (seqJoint (seq.family k) Z0)}
    {k | ¬ W.DiagramEq (X := m.host) (Y := A)
      (typeJoint (p := m) Z1) (seqJoint (b.family k) Z1)}
    (c := #ι + ℵ₀) le_add_self (seq.few_exceptions Z0 hι) (b.few_exceptions Z1 le_rfl) hκb
  simp only [Set.mem_ofPred_eq, not_not] at hk1 hk2
  have a1 := W.diagram_trans _ _ _ _ _ _ hk1 (hmove k)
  have c1 := W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ (hZ1 k))
    (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hk2) hq)
  have c2 := WorkingScheme.diagramEq_precomp (W := W) _ _ _ _ (Sum.map e1 id)
    (Sum.map_injective.mpr ⟨e1.injective, Function.injective_id⟩) c1
  have hx : (fun t => seqJoint (fun k' => (⟨(b.family k k').1,
      f.onVertex (b.family k k').1 (b.family k k').2⟩ : Occurrence K S (W.asSystem hμ B))) Z
      (Sum.map e1 id t)) =
      seqJoint (fun k' => (⟨(seq.family k k').1, (SystemArrow.comp g f).onVertex
        (seq.family k k').1 (seq.family k k').2⟩ : Occurrence K S (W.asSystem hμ B))) Z := by
    funext t
    rcases t with k' | x
    · change f.mapOcc (g.mapOcc (seq.family k (e1.symm (e1 k')))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · rfl
  have hy : (fun t => General.infra612Anchored e2 r.incl r.val Z (Sum.map e1 id t)) =
      General.infra612Anchored (e1.trans e2) r.incl r.val Z := by
    funext t
    rcases t with k' | x <;> rfl
  rw [hx, hy] at c2
  exact W.diagram_trans _ _ _ _ _ _ a1 c2

end
end AEC
