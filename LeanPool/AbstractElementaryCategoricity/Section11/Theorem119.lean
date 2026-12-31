/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport

/-!
# Theorem 11.9: the two assertions at one level

`ClassifyExtend D n L μ` is the first assertion of Theorem 11.9 at the level `μ`, and
`ClassifyAmalgam D n L μ` the second (aec.tex 4466–4472).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- First assertion of Theorem 11.9 at `μ` (aec.tex 4470 "If X, Y ∈ G_L, an isomorphism
e_∅ : X_∅ ≃ Y_∅ and arbitrary bijections between the chosen nonroot pieces of X and Y extend to a
system isomorphism X ≃ Y").

**Interpretation, not a repair (Dec 8).** The system isomorphism is an isomorphism of `G_L`
(`PointedSystemMap`, Definition 11.1 arrows, aec.tex 4338; "The basis partition witnesses the
definition; it is not named in the system structure", 4332). It need not carry the chosen root
piece of `X` into that of `Y`: the prescribed root isomorphism `e_∅` is arbitrary, and the proof
says "If an auxiliary root basis has been chosen, replace the target root basis by its image under
the prescribed root isomorphism; Lemma 11.4 permits that replacement without changing any
prescribed nonroot piece" (4551). The former output, a piece-preserving `GeometricArrow` with root
map `e_∅`, required `e_∅` to carry the chosen root basis into the chosen root basis. -/
abbrev ClassifyExtend {K : AbstractElementaryClass.{u}} (D : MinimalData K) (n : ℕ)
    (L : Set (Finset (Fin n))) (μ : Cardinal.{u}) : Prop :=
  ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
    X.UniformAt μ → Y.UniformAt μ →
    ∀ (e0 : (X.vertex ∅).carrier ≃[K.τ] (Y.vertex ∅).carrier),
      (∀ a, e0 (PX.copy ∅ a) = PY.copy ∅ a) →
      ∀ (e : ∀ s (hs : s ∈ L), s ≠ ∅ → X.piece s hs ≃ Y.piece s hs),
        ∃ f : PointedSystemMap PX PY,
          (∀ t, Function.Bijective (f.onVertex t)) ∧
          (∀ x, f.onVertex ∅ x = e0 x) ∧
          ∀ s (hs : s ∈ L) (hs0 : s ≠ ∅) (x : X.piece s hs),
            f.onVertex s x.val = (e s hs hs0 x).val

/-- Second assertion of Theorem 11.9 at `μ` (aec.tex 4472 "Suppose X → Y and X → Z are arrows in
G_L. Choose pieces of X, extend them to pieces of Y and Z, and prescribe a bijection C_s^Y ≃ C_s^Z
for every active label s. Then there is a system isomorphism Y ≃_X Z realizing every prescribed
bijection"). -/
abbrev ClassifyAmalgam {K : AbstractElementaryClass.{u}} (D : MinimalData K) (n : ℕ)
    (L : Set (Finset (Fin n))) (μ : Cardinal.{u}) : Prop :=
  ∀ (X Y Z : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
      (PZ : Z.IsPointed D), X.UniformAt μ → Y.UniformAt μ → Z.UniformAt μ →
    ∀ (fY : GeometricArrow K X Y) (fZ : GeometricArrow K X Z),
      fY.IsPointed PX PY → fZ.IsPointed PX PZ →
      ∀ (CY : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
        (CZ : ∀ s, s ∈ L → Set (Z.vertex s).carrier),
        IsPieceExtension fY CY → IsPieceExtension fZ CZ →
        ∀ (e : ∀ s (hs : s ∈ L), CY s hs ≃ CZ s hs),
          ∃ g : GeometricArrow K Y Z, g.IsPointed PY PZ ∧
            (∀ t, Function.Bijective (g.onVertex t)) ∧
            (∀ t x, g.onVertex t (fY.onVertex t x) = fZ.onVertex t x) ∧
            ∀ s (hs : s ∈ L) (y : CY s hs), g.onVertex s y.val = (e s hs y).val

end
end AEC
