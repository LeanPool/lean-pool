/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicShapeRecurrence

/-! # Cubic All Order Anchored -/

@[expose] public section
namespace U1.Chi.Descent
open Finset
noncomputable section

/-- Enlarging a scalar cardinality allowance does not change the class of solutions. -/
theorem orderCover_mono {k n A B : ℕ} (h : orderCover k n A) (ab : A ≤ B) :
    orderCover k n B := by
  intro I _ eq a b c ca hc
  obtain ⟨D, hd, ok⟩ := h I eq a b c ca hc
  exact ⟨D, hd.trans ab, ok⟩

/-- At dyadic depth zero all displacements lie in the literal signed 3×3×3 cube. -/
theorem orderCover_level_zero (k : ℕ) : orderCover k 0 27 := by
  classical
  intro I _ _ a b c _ _
  let l := Finset.Icc (-1 : ℤ) 1
  refine ⟨l ×ˢ l ×ˢ l, by decide, ?_⟩
  intro p hs
  have hb := hs.2.1 b
  simpa [inBox, l] using hb

/-- Algebraic majorization of a mixed-fiber step by a single monomial of n+1;
the coefficient and degree may depend on fixed order, never on a tested shape. -/
theorem mixedCost_majorant (k C d x : ℕ) (hx : 1 ≤ x) :
    8 ^ k * mixedCost k (C * x ^ d) ≤
      (8 ^ k * (k * (2 ^ k * k ^ 2) * C + 1) ^ k) * x ^ (d * k) :=
  by
  let A := k * (2 ^ k * k ^ 2)
  have hx' : 1 ≤ x ^ d := Nat.one_le_pow _ _ hx
  have h : A * (C * x ^ d) + 1 ≤ (A * C + 1) * x ^ d :=
    by
    rw [Nat.add_mul, one_mul, ← mul_assoc A C]
    exact Nat.add_le_add_left hx' _
  calc
    _ ≤ 8 ^ k * ((A * C + 1) * x ^ d) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h k)
    _ = _ := by simp [mul_pow, pow_mul, A, mul_assoc]

/-- Every fixed term-order has only polynomially many anchored displacements in
the *dyadic depth* of the cube, uniformly even in arbitrary nonzero rational
coefficients. This is quantitative and has no external S-unit or shell-count input. -/
theorem native_order_cover_up_to (K : ℕ) :
    ∃ C d : ℕ, ∀ k ≤ K, ∀ n, orderCover k n (C * (n + 1) ^ d) := by
  induction K with
  | zero =>
    refine ⟨1, 0, ?_⟩
    intro k hk n I _ hI a
    have : Nonempty I := ⟨a⟩
    have pos : 0 < Fintype.card I := Fintype.card_pos
    omega
  | succ K ih =>
    obtain ⟨C, d, prev⟩ := ih
    let k := K + 1
    let E := d * k
    let D := 8 ^ k * (k * (2 ^ k * k ^ 2) * C + 1) ^ k
    have newmany (n : ℕ) : orderCover k n (27 + n * (D * (n + 1) ^ E)) := by
      induction n with
      | zero => simpa using orderCover_level_zero k
      | succ n
        ih =>
        have step :=
          orderCover_step k n _ (C * (n + 1 + 1) ^ d) ih
            (fun m hm => prev m (by dsimp [k] at hm; omega) _)
        apply orderCover_mono step
        have m := mixedCost_majorant k C d (n + 1 + 1) (by omega)
        change 8 ^ k * mixedCost k (C * (n + 1 + 1) ^ d) ≤ D * (n + 1 + 1) ^ E at m
        have le : D * (n + 1) ^ E ≤ D * (n + 1 + 1) ^ E :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        calc
          _ ≤ 27 + n * (D * (n + 1 + 1) ^ E) + D * (n + 1 + 1) ^ E :=
            Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left n le) _) m
          _ = _ := by rw [Nat.succ_mul]; omega
    refine ⟨max C (27 + D), max d (E + 1), ?_⟩
    intro j hj n
    have hx : 1 ≤ n + 1 := by omega
    by_cases old : j ≤ K
    · apply orderCover_mono (prev _ old _)
      exact Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right hx (le_max_left _ _))
    · have eq : j = k := by dsimp [k]; omega
      subst j
      apply orderCover_mono (newmany n)
      have hp : 1 ≤ (n + 1) ^ (E + 1) := Nat.one_le_pow _ _ hx
      calc
        _ ≤ 27 * (n + 1) ^ (E + 1) + D * ((n + 1) ^ E * (n + 1)) :=
          by
          apply Nat.add_le_add
          · simpa using Nat.mul_le_mul_left 27 hp
          · calc
              n * (D * (n + 1) ^ E) ≤ (n + 1) * (D * (n + 1) ^ E) :=
                Nat.mul_le_mul_right _ (by omega)
              _ = _ := by ring
        _ = (27 + D) * (n + 1) ^ (E + 1) := by rw [pow_succ]; ring
        _ ≤ _ :=
          Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right hx (le_max_right _ _))

end
end U1.Chi.Descent
