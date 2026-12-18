/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.FreeExtension

/-!
- result: Galois types along a permitted arrow
- source: source/openai-tex/build/sections/08-marked-increments.tex:270-271
- step: a permitted arrow of the host preserves the Galois type over the base.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A permitted arrow `f` of the host, over the same base, does not change the Galois type.
The common extension is the target of `f`, with `f` itself and the identity.
interpretation (aec.tex 3379 "The host-order embedding identifies u with u_*"): read along
`Y_H → L_H → L` and back along `Y → L`. Not a repair of the English proof. -/
theorem infra_galois_transport_permitted {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν ρ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible} {hρ : ρ ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν} {Z : W.Object ρ hρ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (f : SystemArrow K S (W.asSystem hν Y) (W.asSystem hρ Z))
    (hf : W.permitted (X := Y) (Y := Z) f)
    {idx : Type u} (b : idx → Occurrence K S (W.asSystem hν Y)) :
    SameGaloisType
      (⟨ν, hν, Y, incl, hincl, idx, b⟩ : TupleOver K S W hμ X)
      (⟨ρ, hρ, Z, SystemArrow.comp incl f, W.comp incl f hincl hf, idx,
          fun i => ⟨(b i).1, f.onVertex (b i).1 (b i).2⟩⟩ : TupleOver K S W hμ X)
      (Equiv.refl _) (Equiv.refl _) := by
  refine ⟨ρ, hρ, Z, f, SystemArrow.refl _, hf,
      W.structural_iso _ _ _ (W.isStructIso_refl _), fun v => ?_, fun i => ?_⟩
  · change (f.onVertex v).comp (incl.onVertex v) =
      (Language.Embedding.refl K.τ _).comp ((SystemArrow.comp incl f).onVertex v)
    rw [Language.Embedding.refl_comp]
    rfl
  · simp only [Equiv.refl_symm, SystemArrow.refl]
    exact Sigma.ext rfl (heq_of_eq (Language.Embedding.refl_apply _).symm)

end
end AEC
