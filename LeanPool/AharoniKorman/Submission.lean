/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.AharoniKorman.Counterexample
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_aharoni_korman_false :
    Not
      (∀ (α : Type) (_x : PartialOrder α),
        Or (Exists fun (A : Set α) ↦ And (IsAntichain (fun x1 x2 ↦ LE.le x1 x2) A) A.Infinite)
          (Exists fun (C : Set α) ↦
            And (IsChain (fun x1 x2 ↦ LE.le x1 x2) C)
              (Exists fun (S : Set (Set α)) ↦
                And (Setoid.IsPartition S)
                  (∀ (A : Set α),
                    Membership.mem S A →
                      And (IsAntichain (fun x1 x2 ↦ LE.le x1 x2) A) (Min.min A C).Nonempty)))) :=
  _root_.LeanPool.AharoniKorman.aharoni_korman_false
