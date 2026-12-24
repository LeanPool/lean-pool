/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage

/-!
- result: Proposition 7.5 (1), arbitrary working scheme
- step: the type of b' over X is computed in the section
- excerpt: aec.tex 2900 "If an extension N of X contains a tuple b' of the same type over X" (the
  section N0 is an extension of X containing the preimage of b').
- note: piece of `general_proposition_7_5_scheme_embed`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The type over `X` of a tuple of `N` is the type of its preimage in a section `N0 → N` through
which the base arrow factors. -/
theorem infra_75s_embed_down {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X N0 : W.Object μ hμ} {N : W.Object ν hν} (p : TupleOver K S W hμ X)
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν N))
    (hg : W.permitted (X := X) (Y := N) g)
    (k : SystemArrow K S (W.asSystem hμ N0) (W.asSystem hν N))
    (g0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N0))
    (hk : W.permitted (X := N0) (Y := N) k) (hg0 : W.permitted (X := X) (Y := N0) g0)
    (hgk : SystemArrow.comp g0 k = g)
    (b' : p.idx → Occurrence K S (W.asSystem hν N))
    (b0 : p.idx → Occurrence K S (W.asSystem hμ N0))
    (hb : ∀ i, k.mapOcc (b0 i) = b' i)
    (h : SameGaloisType p (⟨ν, hν, N, g, hg, p.idx, b'⟩ : TupleOver K S W hμ X)
      (Equiv.refl p.idx) (Equiv.refl p.idx)) :
    SameGaloisType p (⟨μ, hμ, N0, g0, hg0, p.idx, b0⟩ : TupleOver K S W hμ X)
      (Equiv.refl p.idx) (Equiv.refl p.idx) := by
  have hb' : b' = fun i => k.mapOcc (b0 i) := funext fun i => (hb i).symm
  subst hb' hgk
  rcases h with ⟨ρ, hρ, top, f1, f2, h1, h2, hc, hv⟩
  refine ⟨ρ, hρ, top, f1, SystemArrow.comp k f2, h1, W.comp k f2 hk h2, fun v => ?_, fun i => ?_⟩
  · rw [hc v]
    rfl
  · exact hv i

end
end AEC
