/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.GLComplementaryRank
public import LeanPool.AbstractElementaryCategoricity.Section11.AdmissibleFamily

/-!
# Steps of shape Q in G_L

- result: Lemma 12.3 (Joint boundary comparisons), steps of shape Q
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:79-83
- step: definition: an arrow of geometric systems on the axis set a is a step of shape Q (Q ⊆ L
  upward closed) when it adds rank µ at the labels in Q and no rank at the other labels.
- excerpt: aec.tex 4684 "Splitting off k writes the two systems as X⁻ → Y⁻, X⁺ → Y⁺ in the scheme
  G_L on a. ... The arrows add rank µ at the labels in a fixed upward closed Q ⊆ L and add no rank
  at the other labels. Call such a step a step of shape Q."; 4266 "Here upward closed means that s
  ∈ Q, s ⊆ t, and t ∈ L imply t ∈ Q."; 4362 "Hence the complementary rank at t is µ."
- note: INTERPRETATION (Dec 15): "adds rank µ at s" is read as complementary rank µ at s
  (`GeometricArrow.complementaryRank`, the size of the complementary piece of Proposition 11.6(4),
  as at aec.tex 4362), and "adds no rank" as complementary rank 0 (no new piece points at s). Used
  by the active-top cases of Theorem 12.2 and Lemma 12.3 (aec.tex 4682–4788), together with the
  branch worlds and reference chain still to be defined.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}

/-- A **step of shape `Q`** (aec.tex 4684): `Q ⊆ L` is upward closed, and the arrow adds rank `µ`
at every label of `Q` and no rank at the other labels of `L`. -/
def GeometricArrow.IsStepOfShape {X Y : GeometricSystem K n L} (f : GeometricArrow K X Y)
    (Q : Set (Finset (Fin n))) (μ : Cardinal.{u}) : Prop :=
  Q ⊆ L ∧ UpwardClosed L Q ∧
    (∀ s (hs : s ∈ L), s ∈ Q → f.complementaryRank s hs = μ) ∧
    ∀ s (hs : s ∈ L), s ∉ Q → f.complementaryRank s hs = 0

end
end AEC
