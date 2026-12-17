/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicDyadicFactor

/-! # Ticket Residue Windows -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section

/-- Points of an integer window in a single Euclidean residue class, after translating
the interval to start at zero. -/
def natResidueFiber (L d a : ℕ) : Finset ℕ :=
  (range L).filter (fun k => k % d = a)

theorem natResidueFiber_div_bounds (L d a : ℕ) (hd : 0 < d) (ha : a < d) :
    L / d ≤ (natResidueFiber L d a).card ∧ (natResidueFiber L d a).card ≤ L / d + 1 := by
  classical
  constructor
  · let f : ℕ → ℕ := fun j => a + d * j
    have hInj : Function.Injective f := by
      intro j k he
      unfold f at he
      have hc : d * j = d * k := Nat.add_left_cancel he
      exact Nat.eq_of_mul_eq_mul_left hd hc
    have hsub : (range (L / d)).image f ⊆ natResidueFiber L d a :=
      by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      have hj' := mem_range.mp hj
      have hh : d * (j + 1) ≤ d * (L / d) := Nat.mul_le_mul_left _ (by omega)
      have hL : d * (L / d) ≤ L := by simpa [mul_comm] using Nat.div_mul_le_self L d
      have hf : f j < L := by
        unfold f
        rw [Nat.mul_succ] at hh
        omega
      have hm : f j % d = a := by
        unfold f
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      exact mem_filter.mpr ⟨mem_range.mpr hf, hm⟩
    simpa [card_image_of_injective _ hInj] using card_le_card hsub
  · let f : ℕ → ℕ := fun k => k / d
    have hinj : Set.InjOn f ↑(natResidueFiber L d a) :=
      by
      intro j hj k hk he
      have hj' : j % d = a := (mem_filter.mp hj).2
      have hk' : k % d = a := (mem_filter.mp hk).2
      change j / d = k / d at he
      calc
        _ = j % d + d * (j / d) := (Nat.mod_add_div _ _).symm
        _ = k % d + d * (k / d) := by rw [hj', hk', he]
        _ = _ := Nat.mod_add_div _ _
    have hsub : (natResidueFiber L d a).image f ⊆ range (L / d + 1) :=
      by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
      have hl := mem_range.mp (mem_filter.mp hk).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hl.le))
    simpa [card_image_of_injOn hinj] using card_le_card hsub

/--
Uniform lifted counts lie between L/(2d) and 2L/d, including a non-multiple interval length.
-/
theorem natResidueFiber_real_bounds (L d a : ℕ) (hd : 0 < d) (hL : d ≤ L) (ha : a < d) :
    (L : ℝ) / (2 * (d : ℝ)) ≤ (natResidueFiber L d a).card ∧
      ((natResidueFiber L d a).card : ℝ) ≤ 2 * (L : ℝ) / (d : ℝ) :=
  by
  obtain ⟨hlo, hhi⟩ := natResidueFiber_div_bounds L d a hd ha
  let q := L / d
  have hq : 1 ≤ q := by
    apply (Nat.le_div_iff_mul_le hd).2
    simpa using hL
  have hQ : d * q ≤ L := by unfold q; simpa [mul_comm] using Nat.div_mul_le_self L d
  have hD : d ≤ d * q := by simpa using Nat.mul_le_mul_left d hq
  have he : L % d + d * q = L := Nat.mod_add_div L d
  have hmod : L % d < d := Nat.mod_lt _ hd
  have hbelow : L ≤ 2 * d * q := by rw [mul_assoc]; omega
  have habove : (q + 1) * d ≤ 2 * L := by rw [add_mul, mul_comm q, one_mul]; omega
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 2 * (d : ℝ))).2
    have h := Nat.mul_le_mul_left (2 * d) hlo
    have he' : L ≤ (natResidueFiber L d a).card * (2 * d) :=
      by
      rw [mul_comm]
      exact hbelow.trans h
    exact_mod_cast he'
  · apply (le_div_iff₀ hd').2
    exact_mod_cast
      (show (natResidueFiber L d a).card * d ≤ 2 * L from
        (Nat.mul_le_mul_right d hhi).trans habove)

/-- Positive ticket choices in one tangential coordinate, with the exact arbitrary
integer origin used by a cube face. -/
def intervalResidueFiber (a : ℤ) (L d : ℕ) (b : ℤ) : Finset ℕ :=
  (range L).filter (fun k => (a + (k : ℤ)) % (d : ℤ) = b)

theorem intervalResidueFiber_eq_natResidueFiber (a b : ℤ) (L d : ℕ) (hd : 0 < d)
    (hb : 0 ≤ b ∧ b < (d : ℤ)) :
    intervalResidueFiber a L d b = natResidueFiber L d (((b - a) % (d : ℤ)).toNat) :=
  by
  ext k
  simp only [intervalResidueFiber, natResidueFiber, mem_filter, mem_range]
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hba : 0 ≤ (b - a) % (d : ℤ) := Int.emod_nonneg _ hd'.ne'
  have hcast : ((((b - a) % (d : ℤ)).toNat : ℕ) : ℤ) = (b - a) % (d : ℤ) :=
    Int.toNat_of_nonneg hba
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h
    have hc : a + (k : ℤ) ≡ b [ZMOD (d : ℤ)] :=
      by
      change (a + (k : ℤ)) % (d : ℤ) = b % (d : ℤ)
      rw [Int.emod_eq_of_lt hb.1 hb.2]
      exact h
    have hcc : (k : ℤ) ≡ b - a [ZMOD (d : ℤ)] := by
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hc.sub_right a
    have eq := hcc.eq
    rw [← hcast] at eq
    exact_mod_cast eq
  · intro h
    have he : (k : ℤ) % (d : ℤ) = (b - a) % (d : ℤ) := by rw [← hcast]; exact_mod_cast h
    have hc : (k : ℤ) ≡ b - a [ZMOD (d : ℤ)] := he
    have hc' : a + (k : ℤ) ≡ b [ZMOD (d : ℤ)] := by
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hc.add_left a
    have e := hc'.eq
    rwa [Int.emod_eq_of_lt hb.1 hb.2] at e

/-- Low and high single-coordinate ticket probabilities follow from these exact
multiplicity bounds, valid at negative face coordinates as well. -/
theorem intervalResidueFiber_bounds (a b : ℤ) (L d : ℕ) (hd : 0 < d) (hL : d ≤ L)
    (hb : 0 ≤ b ∧ b < (d : ℤ)) :
    (L : ℝ) / (2 * (d : ℝ)) ≤ (intervalResidueFiber a L d b).card ∧
      ((intervalResidueFiber a L d b).card : ℝ) ≤ 2 * (L : ℝ) / (d : ℝ) :=
  by
  rw [intervalResidueFiber_eq_natResidueFiber a b L d hd hb]
  apply natResidueFiber_real_bounds _ _ _ hd hL
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have h := Int.emod_lt_of_pos (b - a) hd'
  have he := Int.toNat_of_nonneg (Int.emod_nonneg (b - a) hd'.ne')
  rw [← he] at h
  exact_mod_cast h

end
end U1.Chi
