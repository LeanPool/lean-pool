/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FormalizationOfBoundedArithmetic.V0
public import LeanPool.FormalizationOfBoundedArithmetic.V0StrAddAssoc
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_ind_strengthened_v0 :
    ∀ {num str : Type} [_M : V0Model num str] (P : num → Prop),
      (∀ (y : num), ∃ (Y : str), FirstOrder.Language.HasLen.len Y ≤ y ∧ ∀ z < y, z ∈ Y ↔ P z) →
        P 0 → (∀ (x : num), P x → P (x + 1)) → ∀ (x : num), P x :=
  _root_.V0Model.ind_strengthened_v0

public theorem problem_str_add_assoc_strengthened_v0 :
    ∀ {num str : Type} [_M : V0ExtModel num str] {X Y Z : str}, X + Y + Z = X + (Y + Z) :=
  _root_.str_add_assoc_strengthened_v0
