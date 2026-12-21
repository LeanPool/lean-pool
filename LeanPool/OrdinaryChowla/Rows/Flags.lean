/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Band
public import Mathlib.Data.Nat.GCD.BigOperators

/-! # Finite prime flags for row weights -/

@[expose] public section
open Finset
namespace Chowla.Rows

/-- The value depends only on which members of `S` divide the integer. -/
def Flags (S : Finset ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ x y, (∀ p ∈ S, p ∣ x ↔ p ∣ y) → f x = f y

variable {S : Finset ℕ} {f g : ℕ → ℝ}

theorem Flags.map (hf : Flags S f) (F : ℝ → ℝ) : Flags S (fun n => F (f n)) :=
  fun x y h => congrArg F (hf x y h)

theorem Flags.map₂ (hf : Flags S f) (hg : Flags S g) (F : ℝ → ℝ → ℝ) :
    Flags S (fun n => F (f n) (g n)) :=
  fun x y h => congrArg₂ F (hf x y h) (hg x y h)

theorem Flags.period (hf : Flags S f) {m : ℕ} (hm : ∀ p ∈ S, p ∣ m) :
    Function.Periodic f m :=
  fun _ => hf _ _ fun p hp => Nat.dvd_add_left (hm p hp)

theorem Flags.mul (hf : Flags S f) {a : ℕ} (ha : ∀ p ∈ S, p.Coprime a) (n : ℕ) :
    f (a * n) = f n := by
  refine hf _ _ fun p hp => ⟨fun h => (ha p hp).dvd_of_dvd_mul_left h, ?_⟩
  exact fun h => dvd_mul_of_dvd_right h _

theorem Flags.bdd (hf : Flags S f) (hp : ∀ p ∈ S, p.Prime) :
    Law.Bdd (fun _ n => f n) := by
  have h := hf.period (m := Erase.modulus S) fun _ ht => Erase.dvd_modulus ht
  have hread : Law.Reads ∅ (fun _ n => f n) := by
    simpa only [h.map_mod_nat] using
      (Law.Reads.residue (J := ∅) _ (Erase.modulus_pos hp) f)
  exact hread.bdd

end Chowla.Rows
