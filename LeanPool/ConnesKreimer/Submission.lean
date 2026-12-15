/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ConnesKreimer.Core
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_eulerian1_idem_ab.{u_1} :
    ∀ (k : Type u_1) [CommRing k] [Algebra ℚ k] (x : CK.H k),
      Eq (α := CK.Hab k)
        ((CK.π k : CK.H k → CK.Hab k)
            ((CK.eulerian1 k : CK.H k → CK.H k) ((CK.eulerian1 k : CK.H k → CK.H k) x)) :
          CK.Hab k)
        ((CK.π k : CK.H k → CK.Hab k) ((CK.eulerian1 k : CK.H k → CK.H k) x) : CK.Hab k) :=
  _root_.CK.eulerian1_idem_ab
