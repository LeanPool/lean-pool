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
- step: restricting two tuples of the same type over B along X → B gives tuples of the same type
  over X
- excerpt: aec.tex 3010 "Apply Proposition 7.8 at level λ with θ = ν. We obtain a pair A ≤ U of
  level λ such that every tuple of length at most ν in U, jointly with b, has isolation relative to
  b over A." (Proposition 7.8 realizes the lifted type itself.)
- note: piece of `infra_79s_transport`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Two tuples with the same type over `B` restrict to tuples with the same type over `X`. -/
theorem infra_79s_restrict_type {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν l : Cardinal.{u}} {hν : ν ∈ W.eligible} {hl : l ∈ W.eligible}
    {X : W.Object ν hν} {B : W.Object l hl}
    (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
    (hι : W.permitted (X := X) (Y := B) ι)
    {t1 t2 : TupleOver K S W hl B} {I : Type u} {e1 : t1.idx ≃ I} {e2 : t2.idx ≃ I}
    (h : SameGaloisType t1 t2 e1 e2) :
    SameGaloisType (t1.restrict ι hι) (t2.restrict ι hι) e1 e2 := by
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := h
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, fun v => ?_, hval⟩
  ext x
  simp only [TupleOver.restrict, SystemArrow.comp]
  exact DFunLike.congr_fun (hcomm v) (ι.onVertex v x)

end
end AEC
