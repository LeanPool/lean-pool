/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.PointedSystem

/-!
# Definition 11.8, as stated: freshness for *some* extension of the pieces

aec.tex 4608: "A list of coordinates in an extension Y of X, with individual active labels, is
jointly fresh over X if it is a sublist of the complementary pieces for some such extension of the
pieces of X. At a single label s, the corresponding condition is independence over
cl(P(X_s) ∪ D_s(Y))."; aec.tex 4332: "The basis partition witnesses the definition; it is not named
in the system structure."

`JointlyFreshIndexed` reads the complementary pieces against the *named* pieces of `Y`, one
particular
extension. `JointlyFreshSome` is the paper's wording: some witnessing partition `Q` of `Y` extends
the
image of the pieces of `X`, and the list is a sublist of its complementary pieces.

**INTERPRETATION (Dec 15).** Used for the conclusion of Claim 11.11's first clause
(`FreeLiftFresh`): freshness over `V` of a free lift is a property of the coordinate, not of a
chosen
basis of its host, so the conclusion cannot ask for the named pieces of an arbitrary host.
-/

@[expose] public section

namespace AEC
section

universe u v

open FirstOrder Cardinal

/-- **Definition 11.8** (aec.tex 4608): the coordinates lie in the complementary pieces of *some*
witnessing partition of `Y` extending the image of the pieces of `X`, each listed once. -/
def JointlyFreshSome {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    (f : GeometricArrow K X Y) {ι : Type v} (label : ι → Finset (Fin n))
    (active : ∀ i, label i ∈ L) (val : ∀ i, (Y.vertex (label i)).carrier) : Prop :=
  (∃ Q : ∀ s, s ∈ L → Set (Y.vertex s).carrier, Y.IsWitnessingPartition Q ∧
    ∃ extra : ∀ s (_hs : s ∈ L), Set (Y.vertex s).carrier,
      (∀ s hs, Disjoint (f.onVertex s '' X.piece s hs) (extra s hs)) ∧
      (∀ s hs, f.onVertex s '' X.piece s hs ∪ extra s hs = Q s hs) ∧
      ∀ i, val i ∈ extra (label i) (active i)) ∧
  Function.Injective (fun i => (⟨label i, val i⟩ : Σ t : Finset (Fin n), (Y.vertex t).carrier))

/-- Freshness against the named pieces of a pointed system is freshness for some extension. -/
theorem JointlyFreshIndexed.some {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (PY : Y.IsPointed D)
    {f : GeometricArrow K X Y} {ι : Type v} {label : ι → Finset (Fin n)}
    {active : ∀ i, label i ∈ L} {val : ∀ i, (Y.vertex (label i)).carrier}
    (h : JointlyFreshIndexed f label active val) : JointlyFreshSome f label active val :=
  ⟨⟨Y.piece, PY.piece_witnessing, h.1⟩, h.2⟩

end
end AEC
