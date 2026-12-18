/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.JointFreshness
public import LeanPool.AbstractElementaryCategoricity.Section11.AdmissibleFamily

/-!
Complementary pieces and complementary rank of an arrow of geometric systems.

- excerpt: aec.tex 4400 Proposition 11.6(4) "Fix pieces (H_s^X : s ∈ L) in a system X. For an arrow
  X → Y, extend them to pieces H_s^Y = H_s^X ⊔ C_s^Y. The sets C_s^Y are its complementary pieces.
  Their sizes may be any cardinals at most µ, including zero, even though all the total pieces have
  size µ."; 4496 "so that the root has complementary rank µ over the original X_∅"; 4498 "Both full
  root complements have size µ".
- note: a `GeometricArrow` carries chosen pieces into chosen pieces (`extends_piece`), so the
  complementary piece at `s` is `H_s^Y ∖ f(H_s^X)`; pieces are independent
  (`IsPointed.piece_indep`), so its size is the rank gained at `s`. The root label `∅` is active
  (Lemma 11.2, aec.tex 4342 "An admissible family contains ∅").
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}

/-- The complementary piece `C_s^Y` of `f : X → Y` at an active label `s` (Proposition 11.6(4)). -/
def GeometricArrow.complementaryPiece {X Y : GeometricSystem K n L} (f : GeometricArrow K X Y)
    (s : Finset (Fin n)) (hs : s ∈ L) : Set (Y.vertex s).carrier :=
  Y.piece s hs \ f.onVertex s '' X.piece s hs

/-- The complementary rank of `f` at `s`: the size of its complementary piece. -/
def GeometricArrow.complementaryRank {X Y : GeometricSystem K n L} (f : GeometricArrow K X Y)
    (s : Finset (Fin n)) (hs : s ∈ L) : Cardinal.{u} :=
  #(f.complementaryPiece s hs)

/-- The root of `Y` has complementary rank `μ` over `X_∅` (aec.tex 4496). -/
def GeometricArrow.RootRich {X Y : GeometricSystem K n L} (f : GeometricArrow K X Y)
    (μ : Cardinal.{u}) : Prop :=
  f.complementaryRank ∅ X.admissible.empty_mem = μ

end
end AEC
