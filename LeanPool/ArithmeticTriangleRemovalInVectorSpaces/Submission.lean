/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ArithmeticTriangleRemovalInVectorSpaces.ZMod
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_subset_card_sdiff_add_le_forall_add_ne_zero :
    ∀ {p n : ℕ} [Fact (Nat.Prime p)] {ε : ℝ},
      0 ≤ ε →
        ∀ {X Y Z : Finset (Fin n → ZMod p)},
          (↑{x ∈ X ×ˢ Y ×ˢ Z |
                      match x with
                      | (x, y, z) => x + y + z = 0}.card :
                ℝ) <
              (ε / 3) ^ ArithmeticTriangleRemovalInVectorSpaces.C p *
                HPow.hPow (α := ℝ) (↑p : ℝ) n ^ 2 →
            ∃ X' ⊆ X,
              ∃ Y' ⊆ Y,
                ∃ Z' ⊆ Z,
                  HAdd.hAdd (α := ℝ) (↑(X \ X').card : ℝ) (↑(Y \ Y').card : ℝ) +
                        (↑(Z \ Z').card : ℝ) ≤
                      ε * HPow.hPow (α := ℝ) (↑p : ℝ) n ∧
                    ∀ x ∈ X', ∀ y ∈ Y', ∀ z ∈ Z', x + y + z ≠ 0 :=
  _root_.ArithmeticTriangleRemovalInVectorSpaces.exists_subset_card_sdiff_add_le_forall_add_ne_zero

public theorem problem_card_le_rpow_one_sub_c_mul.{u_1} :
    ∀ {p n : ℕ} [Fact (Nat.Prime p)] {ι : Type u_1} [Fintype ι]
      {x y z : ι → Fin n → ZMod p},
      (∀ (i j k : ι), x i + y j + z k = 0 ↔ i = j ∧ j = k) →
        (↑(Fintype.card ι) : ℝ) ≤
          HPow.hPow (α := ℝ) (↑p : ℝ)
            ((1 - ArithmeticTriangleRemovalInVectorSpaces.c p) * (↑n : ℝ)) :=
  _root_.ArithmeticTriangleRemovalInVectorSpaces.card_le_rpow_one_sub_c_mul

public theorem problem_div_pow_rpow_C_mul_sq_le_card_triangles.{u_1} :
    ∀ {p n : ℕ} [Fact (Nat.Prime p)] {ι : Type u_1} [Fintype ι]
      {x y z : ι → Fin n → ZMod p} {X Y Z : Finset (Fin n → ZMod p)},
      Function.Injective x →
        Function.Injective y →
          Function.Injective z →
            (∀ (i : ι), x i ∈ X) →
              (∀ (i : ι), y i ∈ Y) →
                (∀ (i : ι), z i ∈ Z) →
                  (∀ (i : ι), x i + y i + z i = 0) →
                    ((↑(Fintype.card ι) : ℝ) / HPow.hPow (α := ℝ) (↑p : ℝ) n) ^
                          ArithmeticTriangleRemovalInVectorSpaces.C p *
                        HPow.hPow (α := ℝ) (↑p : ℝ) n ^ 2 ≤
                      (↑{x ∈ X ×ˢ Y ×ˢ Z |
                              match x with
                              | (u, v, w) => u + v + w = 0}.card :
                        ℝ) :=
  _root_.ArithmeticTriangleRemovalInVectorSpaces.div_pow_rpow_C_mul_sq_le_card_triangles

public theorem problem_le_rpow_C_sub_of_forall_exists_subset :
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {η ε δ : ℝ},
      0 < η →
        0 < ε →
          ε < ArithmeticTriangleRemovalInVectorSpaces.ε₀ p η →
            (∀ (n : ℕ) (X Y Z : Finset (Fin n → ZMod p)),
                (↑{x ∈ X ×ˢ Y ×ˢ Z |
                            match x with
                            | (u, v, w) => u + v + w = 0}.card :
                      ℝ) <
                    δ * HPow.hPow (α := ℝ) (↑p : ℝ) n ^ 2 →
                  ∃ X' ⊆ X,
                    ∃ Y' ⊆ Y,
                      ∃ Z' ⊆ Z,
                        HAdd.hAdd (α := ℝ) (↑(X \ X').card : ℝ) (↑(Y \ Y').card : ℝ) +
                              (↑(Z \ Z').card : ℝ) ≤
                            ε * HPow.hPow (α := ℝ) (↑p : ℝ) n ∧
                          ∀ x ∈ X', ∀ y ∈ Y', ∀ z ∈ Z', x + y + z ≠ 0) →
              δ ≤ ε ^ (ArithmeticTriangleRemovalInVectorSpaces.C p - η) :=
  _root_.ArithmeticTriangleRemovalInVectorSpaces.le_rpow_C_sub_of_forall_exists_subset
