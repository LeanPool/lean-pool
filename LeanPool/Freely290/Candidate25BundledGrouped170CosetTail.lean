/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25CosetLift
public import LeanPool.Freely290.Candidate25BundledGrouped170Genus1
public import LeanPool.Freely290.Candidate25BundledGrouped170Genus2
public import LeanPool.Freely290.RationalPeriodicAdaptiveTail

/-! # Candidate 25 bundled grouped 170 coset tail

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

/-- The orthogonal-tail input or witness data for candidate 25 bundled grouped 170 coset good. -/
def Candidate25BundledGrouped170CosetGood (r t : ℕ) : Prop :=
  TwentyNinePositiveQuadraticNonresidue (29 - t % 29) ∧
    PrimeCosetLocalGood
        [0, 1, 4, 5, 6, 9, 10, 11, 14, 16, 19, 20, 21, 24, 26, 29, 31, 34, 36, 39, 40, 41,
          44, 45, 46, 49, 51, 54, 56, 59, 61, 64, 65, 66, 69, 71, 74, 75, 76, 79, 80, 81,
          84]
        85 (29 * (29 * (r : ℤ) - (t : ℤ))) =
      true

instance (r t : ℕ) : Decidable (Candidate25BundledGrouped170CosetGood r t) := by
  unfold Candidate25BundledGrouped170CosetGood; infer_instance

private theorem candidate25BundledGrouped170SeedBridge :
    matrixSubformCheck candidate25FullSeedMatrix (detFiftyEightFamilySources 0)
        ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] =
      true :=
  by decide +kernel

private theorem candidate25BundledGrouped170_ternary (n t : ℕ) (ht : t ≤ 29 * n)
    (h : Candidate25BundledGrouped170CosetGood (n % 85) t) :
    Represents candidate25FullSeed (29 * (29 * n - t)) :=
  by
  obtain ⟨hp, hl⟩ := h
  have hk : TwentyNinePositiveQuadraticNonresidue (29 * n - t) :=
    by
    have he : (29 * n - t) % 29 = (29 - t % 29) % 29 := by omega
    unfold TwentyNinePositiveQuadraticNonresidue at *
    rwa [he]
  have hv :
    (((29 * (29 * n - t) : ℕ) : ℤ) % 85) =
      (29 * (29 * ((n % 85 : ℕ) : ℤ) - (t : ℤ))) % 85 :=
    by
    push_cast [Nat.cast_sub ht]
    omega
  have hg :
    PrimeCosetLocalGood
        [0, 1, 4, 5, 6, 9, 10, 11, 14, 16, 19, 20, 21, 24, 26, 29, 31, 34, 36, 39, 40, 41,
          44, 45, 46, 49, 51, 54, 56, 59, 61, 64, 65, 66, 69, 71, 74, 75, 76, 79, 80, 81,
          84]
        85 ((29 * (29 * n - t) : ℕ) : ℤ) =
      true :=
    by simpa only [PrimeCosetLocalGood, Nat.cast_ofNat, hv] using hl
  obtain ⟨i, hi⟩ := detFiftyEight_represents_in_family_of_twenty_nine_mul hk
  apply matrixSubformCheck_represents candidate25BundledGrouped170SeedBridge
  fin_cases i
  · exact hi
  · exact candidate25BundledGrouped170Genus1_represents hg hi
  · exact candidate25BundledGrouped170Genus2_represents hg hi

/-- The orthogonal-tail input or witness data for candidate 25 bundled grouped 170 coset tail. -/
def candidate25BundledGrouped170CosetTail (c : Candidate25FullUpgradeCode) (d : ℕ)
    (hd : candidate25FullUpgradeDelta c = (d : ℤ)) (rows : Fin 85 → ℕ)
    (checked :
      ∀ r : Fin 85, Candidate25BundledGrouped170CosetGood r.val (d * (rows r) ^ 2)) :
    PeriodicShiftTailRepresentation (candidate25FullUpgradeMatrix c)
    where
  period := 85
  period_pos := by decide
  cost r := (d * (rows r) ^ 2 + 28) / 29
  represents n hs
    hbound := by
    let r : Fin 85 := ⟨n % 85, by omega⟩
    let h := rows r
    let t := d * h ^ 2
    change (t + 28) / 29 ≤ n at hbound
    have ht : t ≤ 29 * n := by omega
    obtain ⟨y, hy⟩ := candidate25BundledGrouped170_ternary n t ht (checked r)
    apply candidate25_represents_of_prime_coset c (h : ℤ) y
    rw [hy, hd, Nat.cast_mul, Nat.cast_sub ht]
    dsimp [t]
    ring

end Freely290
