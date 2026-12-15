/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23CosetLift
public import LeanPool.Freely290.Candidate23BundledGrouped110Genus1
public import LeanPool.Freely290.Candidate23BundledGrouped110Genus2
public import LeanPool.Freely290.RationalPeriodicAdaptiveTail

/-! # Candidate 23 bundled grouped 110 coset tail

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

/-- The orthogonal-tail input or witness data for candidate 23 bundled grouped 110 coset good. -/
def Candidate23BundledGrouped110CosetGood (r t : ℕ) : Prop :=
  ThirtyOnePositiveQuadraticResidue (31 - t % 31) ∧
    PrimeCosetLocalGood
        [0, 6, 10, 11, 19, 21, 24, 29, 30, 35, 39, 40, 41, 44, 46, 50, 51, 54] 55
        (31 * (31 * (r : ℤ) - (t : ℤ))) =
      true

instance (r t : ℕ) : Decidable (Candidate23BundledGrouped110CosetGood r t) := by
  unfold Candidate23BundledGrouped110CosetGood; infer_instance

private theorem candidate23BundledGrouped110SeedBridge :
    matrixSubformCheck candidate23FullSeedMatrix (detSixtyTwoFamilySources 0)
        ![![1, 0, 1], ![0, -1, 0], ![0, 0, 1]] =
      true :=
  by decide +kernel

private theorem candidate23BundledGrouped110_ternary (n t : ℕ) (ht : t ≤ 31 * n)
    (h : Candidate23BundledGrouped110CosetGood (n % 55) t) :
    Represents candidate23FullSeed (31 * (31 * n - t)) :=
  by
  obtain ⟨hp, hl⟩ := h
  have hk : ThirtyOnePositiveQuadraticResidue (31 * n - t) :=
    by
    have he : (31 * n - t) % 31 = (31 - t % 31) % 31 := by omega
    unfold ThirtyOnePositiveQuadraticResidue at *
    rwa [he]
  have hv :
    (((31 * (31 * n - t) : ℕ) : ℤ) % 55) =
      (31 * (31 * ((n % 55 : ℕ) : ℤ) - (t : ℤ))) % 55 :=
    by
    push_cast [Nat.cast_sub ht]
    omega
  have hg :
    PrimeCosetLocalGood
        [0, 6, 10, 11, 19, 21, 24, 29, 30, 35, 39, 40, 41, 44, 46, 50, 51, 54] 55
        ((31 * (31 * n - t) : ℕ) : ℤ) =
      true :=
    by simpa only [PrimeCosetLocalGood, Nat.cast_ofNat, hv] using hl
  obtain ⟨i, hi⟩ := detSixtyTwo_represents_in_family_of_thirty_one_mul hk
  apply matrixSubformCheck_represents candidate23BundledGrouped110SeedBridge
  fin_cases i
  · exact hi
  · exact candidate23BundledGrouped110Genus1_represents hg hi
  · exact candidate23BundledGrouped110Genus2_represents hg hi

/-- The orthogonal-tail input or witness data for candidate 23 bundled grouped 110 coset tail. -/
def candidate23BundledGrouped110CosetTail (c : Candidate23FullUpgradeCode) (d : ℕ)
    (hd : candidate23FullUpgradeDelta c = (d : ℤ)) (rows : Fin 55 → ℕ)
    (checked :
      ∀ r : Fin 55, Candidate23BundledGrouped110CosetGood r.val (d * (rows r) ^ 2)) :
    PeriodicShiftTailRepresentation (candidate23FullUpgradeMatrix c)
    where
  period := 55
  period_pos := by decide
  cost r := (d * (rows r) ^ 2 + 30) / 31
  represents n hs
    hbound := by
    let r : Fin 55 := ⟨n % 55, by omega⟩
    let h := rows r
    let t := d * h ^ 2
    change (t + 30) / 31 ≤ n at hbound
    have ht : t ≤ 31 * n := by omega
    obtain ⟨y, hy⟩ := candidate23BundledGrouped110_ternary n t ht (checked r)
    apply candidate23_represents_of_prime_coset c (h : ℤ) y
    rw [hy, hd, Nat.cast_mul, Nat.cast_sub ht]
    dsimp [t]
    ring

end Freely290
