/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.Hecke
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.Reps

/-!
# Representatives for the Bruhat–Tits neighbors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto

open Nat (Primes)
open Filter
open scoped Topology

variable (q : Primes)

lemma mem_flag_one (k : Kq q) :
    k ∈ flag q 1 ↔ PadicInt.toZMod k.c = 0 := by
  rw [mem_flag, residue_eq_zero_iff, pow_one, toZMod_eq_zero]

namespace Hecke

private lemma inv_neighbor (i : Fin q.val) :
    (neighbor q (some i))⁻¹ =
      ⟨0,1,-1,i.val,by simp⟩ := by
  symm
  apply eq_inv_of_mul_eq_one_left
  ext <;> simp [neighbor]

lemma inv_neighbor_mem (i : Fin q.val) (k : Kq q) :
    (neighbor q (some i))⁻¹ * k ∈ flag q 1 ↔
      PadicInt.toZMod k.a = i.val * PadicInt.toZMod k.c := by
  rw [mem_flag_one, inv_neighbor]
  simp only [GL2.mul_c, neg_mul, one_mul, map_add, map_neg, map_mul, map_natCast]
  rw [neg_add_eq_zero]

lemma fin_injective : Function.Injective (fun i : Fin q.val => (i.val : ZMod q.val)) := by
  intro i j e
  apply Fin.ext
  simpa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using congrArg ZMod.val e

lemma neighbor_reps :
    Reps (⊤ : Subgroup (Kq q)) (flag q 1) (neighbor q) where
  mem _ := Subgroup.mem_top _
  cover k _ := by
    by_cases h : PadicInt.toZMod k.c = 0
    · exact ⟨none, by simpa [neighbor, mem_flag_one]⟩
    let z := PadicInt.toZMod k.a / PadicInt.toZMod k.c
    refine ⟨some ⟨z.val, z.val_lt⟩, ?_⟩
    rw [inv_neighbor_mem, Fin.val_mk, ZMod.natCast_zmod_val, div_mul_cancel₀ _ h]
  unique i j := by
    cases i with
    | none =>
      cases j
      · simp
      · simp [neighbor, mem_flag_one]
    | some i =>
      rw [inv_neighbor_mem]
      cases j
      · simp [neighbor]
      · simp only [neighbor, GL2.mul_a, GL2.upper_a, GL2.turn_a, mul_zero, GL2.upper_b,
          GL2.turn_c, mul_one, zero_add, map_natCast, GL2.mul_c, GL2.upper_c, GL2.upper_d,
          map_one, Option.some.injEq]
        intro h
        exact fin_injective q h.symm

end Hecke

end OAI.NumberTheory.RankCircuits.XL.Auto
