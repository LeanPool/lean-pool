/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23CosetLift
public import LeanPool.Freely290.Candidate23BundledGrouped138Genus1
public import LeanPool.Freely290.Candidate23BundledGrouped138Genus2
public import LeanPool.Freely290.RationalPeriodicAdaptiveTail

/-! # Candidate 23 bundled grouped 138 coset tail

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

/-- The orthogonal-tail input or witness data for candidate 23 bundled grouped 138 coset good. -/
def Candidate23BundledGrouped138CosetGood (r t : ℕ) : Prop :=
  ThirtyOnePositiveQuadraticResidue (31 - t % 31) ∧
    PrimeCosetLocalGood
        [0, 5, 11, 14, 15, 17, 20, 21, 23, 30, 33, 38, 42, 44, 45, 51, 53, 56, 57, 60, 63,
          65, 66, 68]
        69 (31 * (31 * (r : ℤ) - (t : ℤ))) =
      true

instance (r t : ℕ) : Decidable (Candidate23BundledGrouped138CosetGood r t) := by
  unfold Candidate23BundledGrouped138CosetGood; infer_instance

private theorem candidate23BundledGrouped138SeedBridge :
    matrixSubformCheck candidate23FullSeedMatrix (detSixtyTwoFamilySources 0)
        ![![1, 0, 1], ![0, -1, 0], ![0, 0, 1]] =
      true :=
  by decide +kernel

private theorem candidate23BundledGrouped138_ternary (n t : ℕ) (ht : t ≤ 31 * n)
    (h : Candidate23BundledGrouped138CosetGood (n % 69) t) :
    Represents candidate23FullSeed (31 * (31 * n - t)) :=
  by
  obtain ⟨hp, hl⟩ := h
  have hk : ThirtyOnePositiveQuadraticResidue (31 * n - t) :=
    by
    have he : (31 * n - t) % 31 = (31 - t % 31) % 31 := by omega
    unfold ThirtyOnePositiveQuadraticResidue at *
    rwa [he]
  have hv :
    (((31 * (31 * n - t) : ℕ) : ℤ) % 69) =
      (31 * (31 * ((n % 69 : ℕ) : ℤ) - (t : ℤ))) % 69 :=
    by
    push_cast [Nat.cast_sub ht]
    omega
  have hg :
    PrimeCosetLocalGood
        [0, 5, 11, 14, 15, 17, 20, 21, 23, 30, 33, 38, 42, 44, 45, 51, 53, 56, 57, 60, 63,
          65, 66, 68]
        69 ((31 * (31 * n - t) : ℕ) : ℤ) =
      true :=
    by simpa only [PrimeCosetLocalGood, Nat.cast_ofNat, hv] using hl
  obtain ⟨i, hi⟩ := detSixtyTwo_represents_in_family_of_thirty_one_mul hk
  apply matrixSubformCheck_represents candidate23BundledGrouped138SeedBridge
  fin_cases i
  · exact hi
  · exact candidate23BundledGrouped138Genus1_represents hg hi
  · exact candidate23BundledGrouped138Genus2_represents hg hi

/-- The orthogonal-tail input or witness data for candidate 23 bundled grouped 138 coset tail. -/
def candidate23BundledGrouped138CosetTail (c : Candidate23FullUpgradeCode) (d : ℕ)
    (hd : candidate23FullUpgradeDelta c = (d : ℤ)) (rows : Fin 69 → ℕ)
    (checked :
      ∀ r : Fin 69, Candidate23BundledGrouped138CosetGood r.val (d * (rows r) ^ 2)) :
    PeriodicShiftTailRepresentation (candidate23FullUpgradeMatrix c)
    where
  period := 69
  period_pos := by decide
  cost r := (d * (rows r) ^ 2 + 30) / 31
  represents n hs
    hbound := by
    let r : Fin 69 := ⟨n % 69, by omega⟩
    let h := rows r
    let t := d * h ^ 2
    change (t + 30) / 31 ≤ n at hbound
    have ht : t ≤ 31 * n := by omega
    obtain ⟨y, hy⟩ := candidate23BundledGrouped138_ternary n t ht (checked r)
    apply candidate23_represents_of_prime_coset c (h : ℤ) y
    rw [hy, hd, Nat.cast_mul, Nat.cast_sub ht]
    dsimp [t]
    ring

end Freely290
