/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Mellin.Basic
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Dividing a family of intervals by the common divisor of a residue
and its modulus

Every class, including residue zero, is reduced to a unit class. Scaling
the windows preserves their order connectivity and pairwise disjointness.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.PeriodicTwists
open Mellin

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ}
  {X : ℝ} {g q : ℕ}

/-- Keep just the multiples of g and then divide them by g. -/
def scaled (g : ℕ) (D : Finset ℕ) : Finset ℕ :=
  (D.filter (g ∣ ·)).image (· / g)

theorem mem_scaled (hg : 0 < g) (D : Finset ℕ) (n : ℕ) :
    n ∈ scaled g D ↔ g * n ∈ D := by
  constructor
  · intro h
    obtain ⟨m, hm, rfl⟩ := mem_image.mp h
    obtain ⟨hd, hdv⟩ := mem_filter.mp hm
    rwa [Nat.mul_div_cancel' hdv]
  · intro h
    exact mem_image.mpr ⟨g * n, mem_filter.mpr ⟨h, dvd_mul_right _ _⟩,
      Nat.mul_div_cancel_left _ hg⟩

theorem scaled_windows (hg : 0 < g) (h : Windows A B X) :
    Windows A (fun i => scaled g (B i)) (X / g) where
  disjoint := by
    intro i hi j hj hij
    exact disjoint_left.mpr fun n hn hm => disjoint_left.mp (h.disjoint i hi j hj hij)
      ((mem_scaled hg _ n).mp hn) ((mem_scaled hg _ n).mp hm)
  convex := by
    intro i hi
    constructor
    intro a ha b hb n hn
    apply (mem_scaled hg _ n).mpr
    exact (h.convex i hi).out ((mem_scaled hg _ a).mp ha) ((mem_scaled hg _ b).mp hb)
      ⟨Nat.mul_le_mul_left _ hn.1, Nat.mul_le_mul_left _ hn.2⟩
  bounds := by
    intro i hi n hn
    obtain ⟨hl, hu⟩ := h.bounds i hi (g * n) ((mem_scaled hg _ n).mp hn)
    rw [Nat.cast_mul] at hl hu
    have hp : (0 : ℝ) < g := Nat.cast_pos.mpr hg
    rw [div_le_iff₀' hp, ← mul_div_assoc, le_div_iff₀' hp]
    exact ⟨hl, hu⟩

/-- Sum over those members of `D` in the specified residue class. -/
def residueSum (D : Finset ℕ) (q a : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ n ∈ D, if a ≡ n [MOD q] then f n else 0

theorem residue_scale (D : Finset ℕ) (hg : 0 < g) (m r : ℕ) (f : ℕ → ℂ) :
    residueSum D (g * m) (g * r) f =
      residueSum (scaled g D) m r (fun n => f (g * n)) := by
  rw [residueSum, residueSum, ← sum_filter, ← sum_filter]
  symm
  refine sum_bij (fun n _ => g * n) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    obtain ⟨hd, he⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(mem_scaled hg _ n).mp hd, he.mul_left' _⟩
  · intro n _ k _ h
    exact Nat.eq_of_mul_eq_mul_left hg h
  · intro n hn
    obtain ⟨hd, he⟩ := mem_filter.mp hn
    have hv := (he.dvd_iff (dvd_mul_right g m)).mp (dvd_mul_right g r)
    obtain ⟨k, rfl⟩ := hv
    exact ⟨k, mem_filter.mpr ⟨(mem_scaled hg _ k).mpr hd, he.mul_left_cancel' hg.ne'⟩, rfl⟩

theorem reduced_class (hq : 0 < q) (a : ℕ) :
    ∃ g m r : ℕ, 0 < g ∧ g ≤ q ∧ 0 < m ∧ m ≤ q ∧ Nat.Coprime r m ∧
      q = g * m ∧ a = g * r := by
  let g := a.gcd q
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  have he : g * (q / g) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  refine ⟨g, q / g, a / g, hg, Nat.le_of_dvd hq (Nat.gcd_dvd_right _ _), ?_,
    Nat.div_le_self _ _, Nat.coprime_div_gcd_div_gcd hg, he.symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm⟩
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, mul_zero] at he
  omega

end Chowla.PeriodicTwists
