/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.SpectralBound
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Counting characters whose powers are principal

The character group is abstractly isomorphic to the unit group. Coprime
moduli give independent factors. At odd prime powers the group is cyclic.
At powers of two the element five generates a subgroup of index two.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

/-- Size of the kernel of the power endomorphism. -/
def powerRoots (G : Type*) [CommGroup G] (d : ℕ) : ℕ := Nat.card {g : G // g ^ d = 1}

theorem powerRoots_eq_filter (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (d : ℕ) :
    powerRoots G d = ((univ : Finset G).filter (fun g => g ^ d = 1)).card := by
  rw [powerRoots, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem powerRoots_equiv {G H : Type*} [CommGroup G] [CommGroup H] (e : G ≃* H) (d : ℕ) :
    powerRoots G d = powerRoots H d := by
  refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv ?_)
  intro g
  change g ^ d = 1 ↔ (e g) ^ d = 1
  rw [← map_pow]
  simpa only [map_one] using (e.injective.eq_iff : e (g ^ d) = e 1 ↔ g ^ d = 1).symm

theorem powerRoots_prod (G H : Type*) [CommGroup G] [CommGroup H] (d : ℕ) :
    powerRoots (G × H) d = powerRoots G d * powerRoots H d := by
  unfold powerRoots
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun x => (⟨x.val.1, congrArg Prod.fst x.property⟩, ⟨x.val.2,
        congrArg Prod.snd x.property⟩)
      invFun := fun x => ⟨(x.1.val, x.2.val), Prod.ext x.1.property x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem powerRoots_card_order {G : Type*} [CommGroup G] [Finite G] {d : ℕ} (hd : 0 < d) (g : G) :
    powerRoots G d * orderOf g ≤ Nat.card G * d := by
  let f : G →* G := powMonoidHom d
  let y : f.range := ⟨f g, ⟨g, rfl⟩⟩
  have hy : g ^ (d * orderOf y) = 1 := by
    rw [pow_mul]
    exact congrArg (fun a : f.range => (a : G)) (pow_orderOf_eq_one y)
  have ho : orderOf g ≤ d * Nat.card f.range :=
    (orderOf_le_of_pow_eq_one (mul_pos hd (orderOf_pos y)) hy).trans
      (Nat.mul_le_mul_left d (orderOf_le_card (x := y)))
  calc
    _ ≤ powerRoots G d * (d * Nat.card f.range) := Nat.mul_le_mul_left _ ho
    _ = (Nat.card f.ker * Nat.card f.range) * d := by
      change Nat.card f.ker * _ = _
      ring
    _ = _ := by rw [Subgroup.card_ker_mul_card_range]

theorem rootCount_units (b d : ℕ) [NeZero b] :
    rootCount b d = powerRoots (ZMod b)ˣ d := by
  exact powerRoots_equiv (DirichletCharacter.mulEquiv_units ℂ b).some d

theorem rootCount_mul {m n : ℕ} [NeZero m] [NeZero n] (h : Nat.Coprime m n) (d : ℕ) :
    rootCount (m * n) d = rootCount m d * rootCount n d := by
  let e := (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans .prodUnits
  rw [rootCount_units, rootCount_units, rootCount_units, powerRoots_equiv e, powerRoots_prod]

theorem rootCount_one (d : ℕ) : rootCount 1 d = 1 := by
  have hu : (univ : Finset (DirichletCharacter ℂ 1)).card = 1 := by
    rw [card_univ, ErdosGRH.card_dirichletCharacter, Nat.totient_one]
  obtain ⟨χ, hχ⟩ := card_eq_one.mp hu
  have hχ₁ : (1 : DirichletCharacter ℂ 1) = χ := by
    have hmem := mem_univ (1 : DirichletCharacter ℂ 1)
    rwa [hχ, mem_singleton] at hmem
  rw [rootCount_eq_filter, hχ, ← hχ₁, filter_singleton]
  simp

theorem rootCount_cyclic (b d : ℕ) [NeZero b] [IsCyclic (ZMod b)ˣ] (hd : 0 < d) :
    rootCount b d ≤ d := by
  rw [rootCount_units, powerRoots_eq_filter]
  exact IsCyclic.card_pow_eq_one_le hd

theorem rootCount_two_pow (k d : ℕ) (hd : 0 < d) : rootCount (2 ^ k) d ≤ 2 * d := by
  rcases k with _ | _ | k
  · simp [rootCount_one]; omega
  · have : IsCyclic (ZMod (2 ^ 1))ˣ := (ZMod.isCyclic_units_two_pow_iff 1).mpr (by decide)
    exact (rootCount_cyclic (2 ^ 1) d hd).trans (by omega)
  let g := ZMod.unitOfCoprime 5 (Nat.Coprime.pow_right (k + 2) (by decide : Nat.Coprime 5 2))
  have hg : orderOf g = 2 ^ k := by
    rw [← orderOf_units]
    unfold g
    rw [ZMod.coe_unitOfCoprime]
    norm_num only [Nat.cast_ofNat]
    exact ZMod.orderOf_five k
  have hcard := powerRoots_card_order hd g
  rw [hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ Nat.prime_two (k + 1), pow_succ, show 2 - 1 =
      (1 : ℕ) by rfl, mul_one] at hcard
  rw [rootCount_units]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ k by positivity)
  exact hcard.trans (le_of_eq (by ring))

theorem rootCount_prime_pow {p : ℕ} (hp : p.Prime) (k d : ℕ) (hd : 0 < d) :
    rootCount (p ^ k) d ≤ 2 * d := by
  by_cases h : p = 2
  · subst p
    exact rootCount_two_pow k d hd
  have : NeZero p := ⟨hp.ne_zero⟩
  have : IsCyclic (ZMod (p ^ k))ˣ := ZMod.isCyclic_units_of_prime_pow p hp h k
  exact (rootCount_cyclic _ d hd).trans (by omega)

end Chowla.PrimeTwist.Spectrum
