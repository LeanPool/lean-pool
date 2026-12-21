/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112Bounded

/-!
# Claim 11.12, final assertion: the specified pieces

aec.tex 4538–4542: "For the final assertion fix the target partition H_{s^X} ⊔ C_{s^Y}. Starting
with a bounded-rank subextension containing d, repeat the following construction countably many
times. Choose relative bases for the current subextension over X. Each gained basis element in
vertex t has a finite support in the fixed target basis, consisting of old coordinates and
coordinates of C_{s^Y} with s ⊆ t. Request all the latter supporting coordinates in their own
vertices, and include them in the next subextension using the bounded construction just proved. At
every step at most κ coordinates are requested and the total new rank remains at most κ. In the
union let C_s consist of the requested coordinates of label s. ..."

The target partition is a witnessing partition `Q` of `Y` extending the image of the pieces of `X`;
`C_{s^Y}` is `targetComplement` (`Q_s` minus the old coordinates). The complementary pieces of a
stage are the "relative bases for the current subextension over X"; `GLSubext.SupportedBy a R`
says each of them lies, in `Y`, in the closure of the old coordinates and the requested
coordinates `R` below its label. Interpretation, not a repair of the English proof.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S : SystemShape.{u}}
  {W : WorkingScheme K S} {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}

/-- The specified complementary pieces `C_{s^Y} = Q_s \ f(H_{s^X})` (aec.tex 4538). -/
def targetComplement (Gd : GLSchemeData W D n L) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y : W.Object μ hμ} (f : PointedSystemMap (Gd.P X) (Gd.P Y))
    (Q : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier) (s : Finset (Fin n)) (hs : s ∈ L) :
    Set ((Gd.G Y).vertex s).carrier :=
  Q s hs \ f.onVertex s '' (Gd.G X).piece s hs

/-- The old coordinates and the coordinates `R` of labels below `t`, inside `Y_t`. -/
def targetLower (Gd : GLSchemeData W D n L) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y : W.Object μ hμ} (f : PointedSystemMap (Gd.P X) (Gd.P Y))
    (R : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier) (t : Finset (Fin n)) :
    Set ((Gd.G Y).vertex t).carrier :=
  {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ w,
    (w ∈ f.onVertex s '' (Gd.G X).piece s hs ∨ w ∈ R s hs) ∧ (Gd.G Y).le hst w = y}

/-- Every gained basis element of the stage `a` (an element of its complementary piece at `t`) is,
in `Y_t`, in the closure of the old coordinates and the requested coordinates `R` below `t`
(aec.tex 4540 "Each gained basis element in vertex t has a finite support in the fixed target
basis, consisting of old coordinates and coordinates of C_{s^Y} with s ⊆ t"). -/
def GLSubext.SupportedBy (Gd : GLSchemeData W D n L) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y : W.Object μ hμ} {sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {f : PointedSystemMap (Gd.P X) (Gd.P Y)} (a : GLSubext Gd sf f)
    (R : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier) : Prop :=
  ∀ t (ht : t ∈ L) z, z ∈ a.extra t ht →
    a.h.onVertex t z ∈ PointClosureOf ((Gd.G Y).indep t) (targetLower Gd f R t)

end
end AEC
