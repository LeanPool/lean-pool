/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PolyaEnumerationTheorem.Basic
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_polya_theorem.{u, v, w} :
    ∀ (X : Type u) (Y : Type v) (G : Type w) [Group G] [MulAction G X]
      [Fintype Y] [Fintype G]
      [Fintype (Quotient (α := X → Y) (MulAction.orbitRel G (X → Y)))]
      [Finite (X → Y)]
      [
        (g : G) →
          Fintype
            (LeanPool.PolyaEnumerationTheorem.CyclesOfGroupElements.CyclesOfGroup X g)],
      LeanPool.PolyaEnumerationTheorem.DistinctColorings.numDistinctColorings X Y G =
        (∑ g : G,
            Fintype.card Y ^
              LeanPool.PolyaEnumerationTheorem.CyclesOfGroupElements.numCyclesOfGroup X g) /
          Fintype.card G :=
  _root_.LeanPool.PolyaEnumerationTheorem.polya_theorem
