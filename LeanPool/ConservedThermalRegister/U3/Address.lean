/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.Arithmetic

/-! # U3 Address -/

@[expose] public section
namespace U3
theorem addr_injective (d : ℕ) : Function.Injective (@addr d) := by
  induction d with
  | zero => intro a b _; exact Subsingleton.elim a b
  | succ d ih =>
    intro a b h
    change ((raw (d + 1) (fun i => bit (a i)) : ℤ) : G (d + 1)) = _ at h
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
    simp only [raw, pow_succ] at hk
    push_cast at hk
    let A := raw d (fun i => bit (a i.castSucc))
    let B := raw d (fun i => bit (b i.castSucc))
    have he : 2 * B + F (d + 1) * bit (b (Fin.last d)) -
        (2 * A + F (d + 1) * bit (a (Fin.last d))) = 2 * ((2 : ℤ) ^ d * k) := by
      dsimp [A, B]; linear_combination hk
    have hl : b (Fin.last d) = a (Fin.last d) := by
      have odd := F_odd d
      cases h₁ : b (Fin.last d) <;> cases h₂ : a (Fin.last d) <;>
        simp_all [bit] <;> omega
    rw [hl] at he
    have hp : (fun i : Fin d => a i.castSucc) = fun i => b i.castSucc := by
      apply ih
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
      use k
      change B - A = _
      push_cast
      linarith
    funext i
    exact Fin.lastCases hl.symm (fun j => congrFun hp j) i

theorem addr_bijective (d : ℕ) : Function.Bijective (@addr d) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨addr_injective d, by simp [G, ZMod.card]⟩

end U3
