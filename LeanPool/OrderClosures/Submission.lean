/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.OrderClosures.WeaklyFatou.FinalSpace
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_weaklyFatou_not_equivalent_fatou :
    ∃ (X : Type) (_x : AddCommGroup X) (_x_1 : Lattice X) (_x_2 : IsOrderedAddMonoid X) (_x_3 :
      VectorLattice X) (p : OrderClosures.PaperLatticeNorm X),
      OrderClosures.IsCompleteFor p.toFun ∧
        OrderClosures.HasWeakFatouProperty p.toFun 2 ∧
          ∀ (q : OrderClosures.PaperLatticeNorm X),
            OrderClosures.HasFatouProperty q.toFun →
              ¬OrderClosures.EquivalentNorms p.toFun q.toFun :=
  _root_.OrderClosures.exists_weaklyFatou_not_equivalent_fatou
