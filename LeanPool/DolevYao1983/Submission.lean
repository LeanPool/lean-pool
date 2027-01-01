/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DolevYao1983
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_theorem1 :
    ∀ {U : Type*} (T : DolevYao1983.Protocol) (x y z : U),
      x ≠ y → z ≠ x → z ≠ y →
        (T.Secure x y z ↔ T.InitialCondition x y ∧ T.Balanced x y) :=
  DolevYao1983.theorem1

public theorem problem_theorem2 :
    ∀ {U : Type*} [DecidableEq U] (T : DolevYao1983.Protocol) (x y z : U),
      x ≠ y → z ≠ x → z ≠ y → T.DoublyVerified x y → ¬ T.Secure x y z :=
  DolevYao1983.theorem2

public theorem problem_theorem6 :
    ∀ {U : Type*} [DecidableEq U] (T : DolevYao1983.Protocol) (x y z : U),
      x ≠ y → z ≠ x → z ≠ y →
        (T.ImpatientSecure x y z ↔ T.MessagesEncrypted x y ∧ T.RepliesBalanced x y) :=
  DolevYao1983.theorem6
