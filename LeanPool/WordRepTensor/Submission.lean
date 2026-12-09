/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.WordRepTensor.MycielskiProducts
public import LeanPool.WordRepTensor.WheelProducts
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_not_wordRepresentable_mycielskian_tensor_wheel :
    ∀ (n m : ℕ),
      1 ≤ n →
        2 ≤ m →
          ¬WordRepTensor.WordRepresentable (V :=
              (Fin (2 * n + 1) ⊕ Fin (2 * n + 1) ⊕ Unit) × (Fin (2 * m + 1) ⊕ Unit))
              (WordRepTensor.tensorProd (WordRepTensor.mu (2 * n + 1))
                (WordRepTensor.wheel (2 * m + 1))) :=
  _root_.WordRepTensor.not_wordRepresentable_mycielskian_tensor_wheel

public theorem problem_not_wordRepresentable_extended_tensor_wheel :
    ∀ (n m : ℕ),
      1 ≤ n →
        2 ≤ m →
          ¬WordRepTensor.WordRepresentable (V :=
              (Fin (2 * n + 1) ⊕ Fin (2 * n + 1) ⊕ Unit) × (Fin (2 * m + 1) ⊕ Unit))
              (WordRepTensor.tensorProd (WordRepTensor.muExt (2 * n + 1))
                (WordRepTensor.wheel (2 * m + 1))) :=
  _root_.WordRepTensor.not_wordRepresentable_extended_tensor_wheel

public theorem problem_not_wordRepresentable_mycielskian_tensor_extended :
    ∀ (n m : ℕ),
      1 ≤ n →
        n < m →
          ¬WordRepTensor.WordRepresentable (V :=
              (Fin (2 * n + 1) ⊕ Fin (2 * n + 1) ⊕ Unit) ×
                (Fin (2 * m + 1) ⊕ Fin (2 * m + 1) ⊕ Unit))
              (WordRepTensor.tensorProd (WordRepTensor.mu (2 * n + 1))
                (WordRepTensor.muExt (2 * m + 1))) :=
  _root_.WordRepTensor.not_wordRepresentable_mycielskian_tensor_extended

public theorem problem_not_wordRepresentable_extended_tensor_extended :
    ∀ (n m : ℕ),
      1 ≤ n →
        n < m →
          ¬WordRepTensor.WordRepresentable (V :=
              (Fin (2 * n + 1) ⊕ Fin (2 * n + 1) ⊕ Unit) ×
                (Fin (2 * m + 1) ⊕ Fin (2 * m + 1) ⊕ Unit))
              (WordRepTensor.tensorProd (WordRepTensor.muExt (2 * n + 1))
                (WordRepTensor.muExt (2 * m + 1))) :=
  _root_.WordRepTensor.not_wordRepresentable_extended_tensor_extended
