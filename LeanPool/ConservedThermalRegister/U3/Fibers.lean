/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.Address
public import LeanPool.ConservedThermalRegister.U3.Weights

/-! # U3 Fibers -/

@[expose] public section
namespace U3
theorem drop_addr (d : ℕ) (b : Fin (d + 1) → Bool) :
    drop d (addr b) = addr (fun i => b i.succ) := drop_Q ..

theorem same_drop_iff (d : ℕ) (a b : Fin (d + 1) → Bool) :
    drop d (addr a) = drop d (addr b) ↔ ∀ i : Fin d, a i.succ = b i.succ := by
  rw [drop_addr, drop_addr]
  exact ⟨fun h i => congrFun (addr_injective d h) i, fun h => congrArg addr (funext h)⟩

theorem drop_kernel (d : ℕ) (z : G (d + 1)) :
    drop d z = 0 ↔ z = 0 ∨ z = ((2 : ℤ) ^ d : ℤ) := by
  rcases (addr_bijective (d + 1)).surjective z with ⟨a, rfl⟩
  have az (n : ℕ) : @addr n (fun _ => false) = 0 := by simp [addr, Q, raw_weighted, bit]
  have head : @addr (d + 1) (Fin.cons true (fun _ => false)) = ((2 : ℤ) ^ d : ℤ) := by
    simp [addr, Q, raw_weighted, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, bit, W, F]
  rw [← az d, ← drop_addr d (fun _ => false), same_drop_iff, ← az (d + 1), ← head]
  constructor
  · intro h
    cases ha : a 0
    · left; apply congrArg addr; funext i; exact Fin.cases ha h i
    · right; apply congrArg addr; funext i; exact Fin.cases ha h i
  · rintro (h|h) i <;> simpa using congrFun (addr_injective _ h) i.succ

end U3
