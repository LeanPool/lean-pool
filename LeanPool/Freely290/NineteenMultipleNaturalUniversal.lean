/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.NineteenMultipleNaturalTailCertificate
public import LeanPool.Freely290.ScaledPeriodicResidueInitialCertificate

/-! Two small residue periods complete a genuine nineteen-multiple tail.

Unit initials enumerate ordinary values modulo 84.  Multiple initials enumerate
quotient values modulo 1596 and check the actual value nineteen times each
index.  Explicit witnesses therefore give universality without critical inputs.
-/

@[expose] public section
namespace Freely290

/-- The nineteen natural unit guard data used in the quadratic-form certificates. -/
def nineteenNaturalUnitGuard (r : Fin 84) : Bool := decide (r.val % 4 ≠ 0)

/-- The nineteen natural multiple guard data used in the quadratic-form certificates. -/
def nineteenNaturalMultipleGuard (r : Fin 1596) : Bool :=
  decide (r.val % 4 ≠ 0 ∧ r.val % 19 ≠ 0)

/-- The unit cost data used in the quadratic-form certificates. -/
def NineteenMultipleNaturalTailCertificate.unitCost
    {A : Matrix (Fin 4) (Fin 4) ℤ} (D : NineteenMultipleNaturalTailCertificate A)
    (r : Fin 84) : ℕ := 19 * D.coefficient * (D.unitRows r) ^ 2

/-- The multiple cost data used in the quadratic-form certificates. -/
def NineteenMultipleNaturalTailCertificate.multipleCost
    {A : Matrix (Fin 4) (Fin 4) ℤ} (D : NineteenMultipleNaturalTailCertificate A)
    (r : Fin 1596) : ℕ := D.coefficient * (D.multipleRows r) ^ 2

theorem NineteenMultipleNaturalTailCertificate.universal_of_initials
    {A : Matrix (Fin 4) (Fin 4) ℤ} (D : NineteenMultipleNaturalTailCertificate A)
    (I : ScaledPeriodicResidueInitialCertificate A 1 84)
    (J : ScaledPeriodicResidueInitialCertificate A 19 1596)
    (chooseI : Fin 84 → Σ g : Fin I.groups, Fin (I.residues g))
    (chooseJ : Fin 1596 → Σ g : Fin J.groups, Fin (J.residues g))
    (hcI : scaledPeriodicResidueInitialCoverCheck I D.unitCost
      nineteenNaturalUnitGuard chooseI = true)
    (hcJ : scaledPeriodicResidueInitialCoverCheck J D.multipleCost
      nineteenNaturalMultipleGuard chooseJ = true) : Universal A.toQuadraticForm' := by
  apply universal_iff_squarefree_representation.mpr
  intro n hn hs
  have hn4dvd : ¬ 4 ∣ n := by
    simpa using (Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two)
  have hn4 : n % 4 ≠ 0 := fun h ↦ hn4dvd (Nat.dvd_of_mod_eq_zero h)
  by_cases h19 : n % 19 = 0
  · let k := n / 19
    have heq : 19 * k = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h19)
    have hkpos : 0 < k := by omega
    have hk4 : k % 4 ≠ 0 := by omega
    have hn361dvd : ¬ 361 ∣ n := by
      simpa using (Nat.squarefree_iff_prime_squarefree.mp hs 19 (by decide))
    have hk19 : k % 19 ≠ 0 := by
      intro hzero
      obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hzero
      apply hn361dvd
      refine ⟨j, ?_⟩
      rw [← heq, hj]
      ring
    let r : Fin 1596 := ⟨k % 1596, Nat.mod_lt _ (by decide)⟩
    by_cases hb : D.multipleCost r ≤ k
    · apply D.represents_of_shift_cost_le hs
      simp only [nineteenNaturalShift, ite_eq_left h19]
      change 19 * D.coefficient * (D.multipleRows r) ^ 2 ≤ n
      have hcost : D.coefficient * (D.multipleRows r) ^ 2 ≤ k := hb
      nlinarith only [heq, hcost]
    · have hguard : nineteenNaturalMultipleGuard r = true := by
        unfold nineteenNaturalMultipleGuard
        apply decide_eq_true
        dsimp [r]
        omega
      have hr := J.represents_of_cover (by decide) D.multipleCost
        nineteenNaturalMultipleGuard chooseJ hcJ hkpos hguard
        (Nat.le_of_lt (Nat.lt_of_not_ge hb))
      simpa only [heq] using hr
  · let r : Fin 84 := ⟨n % 84, Nat.mod_lt _ (by decide)⟩
    by_cases hb : D.unitCost r ≤ n
    · apply D.represents_of_shift_cost_le hs
      simpa only [nineteenNaturalShift, ite_eq_right h19,
        NineteenMultipleNaturalTailCertificate.unitCost, r] using hb
    · have hguard : nineteenNaturalUnitGuard r = true := by
        unfold nineteenNaturalUnitGuard
        apply decide_eq_true
        dsimp [r]
        omega
      have hr := I.represents_of_cover (by decide) D.unitCost
        nineteenNaturalUnitGuard chooseI hcI hn hguard
        (Nat.le_of_lt (Nat.lt_of_not_ge hb))
      simpa only [one_mul] using hr

end Freely290
