/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.LSExpansion83

/-!
# Lemma 8.3: LS witness expansions respecting a strong chain `X ≤ Y ≤ L`

The sample pairs of Lemma 8.3 consist of `L ∈ K` with strong submodels `X ⊆ Y`.  We choose the
LS hulls so that the hull of a finite subset of `X` (resp. `Y`) is computed inside `X` (resp.
`Y`).  Then, in the witness expansion of `L`, the universes of `X` and `Y` are closed under all
functions of the expanded language, while every nonempty closed subset of `L` is still strong.
-/

@[expose] public section

namespace AEC
namespace LS83

universe u

open FirstOrder FirstOrder.Language Cardinal

variable {K : AbstractElementaryClass.{u}} {M : Model K.τ}


section Chain

variable (hM : K.Mem M) {X Y : Model K.τ} (hX : K.Mem X) (hY : K.Mem Y)
  (jX : X.carrier ↪[K.τ] M.carrier) (jY : Y.carrier ↪[K.τ] M.carrier)
  (sX : K.Strong jX) (sY : K.Strong jY)


end Chain


/-- The witness expansion for an arbitrary hull chooser. -/
@[instance_reducible]
noncomputable def lsStrCh [DecidableEq M.carrier] (ch : ∀ A : Set M.carrier, ChosenHull K M A) :
    (lsLang K).Structure M.carrier :=
  @Language.sumStructure _ _ _ M.str (witStr ch)

/-- Every nonempty closed subset is strong, for any chooser. -/
theorem lsClosed_lsStrCh [DecidableEq M.carrier] (ch : ∀ A : Set M.carrier, ChosenHull K M A) :
    @LSClosed K M.carrier (lsStrCh ch) := by
  refine ⟨mem_of_ch ch, fun A hA => ?_⟩
  let _ := lsStrCh ch
  have : Nonempty (Hull83.red (lsInl K) A).carrier := hA.to_subtype
  refine strong_of_witness_closed ch (A := Hull83.red (lsInl K) A)
    (Hull83.redEmb (lsInl K) A.subtype) fun n η x => ?_
  exact ⟨⟨_, A.fun_mem (Sum.inr η : (lsLang K).Functions (n + 1)) (fun i => (x i).val)
    (fun i => (x i).property)⟩, rfl⟩


end LS83
end AEC
