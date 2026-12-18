/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport

/-!
# Hole tip `infra_10_2_delta`

The legacy strong-copy invariant used by `MinimalData`. The full stabilized diagram is
chosen separately in the named construction of `infra_10_6_scheme`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Supply copy invariance, not the full enumeration diagram selected in Proposition 10.6. -/
theorem infra_10_2_delta (K : AbstractElementaryClass.{u}) (M0 : Model K.τ) (_hM : K.Mem M0) :
    ∃ Delta : (M : Model K.τ) → Language.Embedding K.τ M0.carrier M.carrier → Prop,
      Delta M0 (Language.Embedding.refl K.τ M0.carrier) ∧
      (∀ (M N : Model K.τ) (c : Language.Embedding K.τ M0.carrier M.carrier)
        (g : Language.Embedding K.τ M.carrier N.carrier), K.Mem M → K.Mem N → K.Strong g →
        Delta M c → Delta N (g.comp c)) ∧
      (∀ (N M : Model K.τ) (c : Language.Embedding K.τ M0.carrier N.carrier)
        (i : Language.Embedding K.τ N.carrier M.carrier), K.Strong i →
        Delta M (i.comp c) → Delta N c) :=
  ⟨fun _ _ => True, trivial, fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩

end
end AEC
