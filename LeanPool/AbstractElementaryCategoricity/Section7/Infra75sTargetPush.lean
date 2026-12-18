/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TiedOfIsolatedScheme

/-!
- result: Proposition 7.5 (3), arbitrary working scheme
- step: tied freeness survives pushing the free lift's host forward
- excerpt: aec.tex 2904 "Type-identifying amalgamation brings W and the actual coupling into a
  common extension, identifying x and b over X."
- note: piece of `infra_75s_pf_product`; scheme form of `infra_75_tiedFree_target_push`. Not a
  repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Tied freeness pushed along the host (any scheme).** -/
theorem infra_75s_target_push {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (p : TupleOver K S W hμ A) (hpμ : #p.idx < μ)
    (qB : TupleOver K S W hμ B) (eB : p.idx ≃ qB.idx) (hqBν : qB.ν = μ)
    {T : W.Object μ hμ}
    (g : SystemArrow K S (W.asSystem qB.hν qB.host) (W.asSystem hμ T))
    (hg : W.permitted (X := qB.host) (Y := T) g)
    (hT : General.IsTiedFreeMixed f p qB eB) :
    General.IsTiedFreeMixed f p (⟨μ, hμ, T, SystemArrow.comp qB.incl g,
        W.comp qB.incl g qB.incl_arrow hg, p.idx,
        fun k => g.mapOcc (qB.val (eB k))⟩ : TupleOver K S W hμ B) (Equiv.refl _) := by
  intro seq ι Z Z0 hlong hι hιμ hmv
  have T0 := hT seq Z Z0 hlong hι hιμ hmv
  have hα : #(p.idx ⊕ ι) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) hpμ hιμ
  have hp := W.diagram_preserved qB.host T g hg
    (General.infra612Anchored eB qB.incl qB.val Z) (by rw [hqBν]; exact hα) hα
  have hpush : (fun t => (⟨(General.infra612Anchored eB qB.incl qB.val Z t).1,
      g.onVertex _ (General.infra612Anchored eB qB.incl qB.val Z t).2⟩ :
        Occurrence K S (W.asSystem hμ T))) =
      General.infra612Anchored (Equiv.refl _) (SystemArrow.comp qB.incl g)
        (fun k => g.mapOcc (qB.val (eB k))) Z := by
    funext t
    cases t <;> rfl
  rw [hpush] at hp
  exact W.diagram_trans _ _ _ _ _ _ T0 hp

end
end AEC
