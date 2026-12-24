/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Subgroups
public import LeanPool.OrdinaryChowla.LocalLift.Branches

/-! # Gathering all the branches in a single step

The prime exception cost and the list of children are both multiplied
by the number of possible rational subgroups. The quotient contributes
one more child, and does not add any prime exceptions.
-/

@[expose] public section
noncomputable section
open OAI.Erdos3 Real

namespace Chowla.Minimax
open LocalLift Law

universe u
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : Problem.{u}} {P N T c M : ℕ} {gap p : ℝ} {A : Problem.{u} → Prop}

/-- Integer bound on the number of subgroup choices. -/
def subgroupBudget (p : ℝ) : ℕ := ⌊exp ((p + 4) ^ 4)⌋₊

theorem subgroupBudget_le (p : ℝ) : (subgroupBudget p : ℝ) ≤ exp ((p + 4) ^ 4) :=
  Nat.floor_le (exp_pos _).le

theorem subgroup_branches (B : RationalFilteredNilmanifold L s d) (v : L)
    (hp : 2 ≤ p) (hd : (d : ℝ) ≤ p) (R : LieSubalgebra ℚ L → D.Case)
    (h : ∀ K, StepDrop.Small B K p → v ∉ K → D.Branch P N gap T c M A (R K)) :
    D.Branch P N gap T (subgroupBudget p * c) (subgroupBudget p * M) A
      (fun q b F u => ∃ K, StepDrop.Small B K p ∧ v ∉ K ∧ R K q b F u) := by
  obtain ⟨S, hS, hmem⟩ := subgroups B v hp hd
  have hcard : Fintype.card S ≤ subgroupBudget p := by
    rw [Fintype.card_coe]
    exact Nat.le_floor hS
  obtain ⟨E, hE, he, U, hU, hA, ht⟩ :=
    Problem.Branch.collect (fun K : S => R K.val) (fun K => by
      obtain ⟨hs, hv⟩ := (hmem K.val).mp K.property
      exact h K.val hs hv)
  refine ⟨E, hE, he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)),
    U, hU.trans (Nat.mul_le_mul_right _ hcard), hA, ?_⟩
  rintro q hq hqe b F hF u hu ⟨K, hs, hv, hr⟩
  exact ht q hq hqe b F hF u hu ⟨⟨K, (hmem K).mpr ⟨hs, hv⟩⟩, hr⟩

theorem real_step {t : ℝ} {R : D.Case} (h : D.Branch P N gap T c M A R)
    (ht : 0 < t) (hT : 0 < T) (he : 2 * t * c ≤ T)
    (hall : ∀ q ∈ primes P, ∀ (b : Fin q) F, D.allowed F →
      ∀ u ∈ D.localLifts q b, R q b F u) :
    D.Step (primes P) N gap (1 / (2 * t)) M A := by
  obtain ⟨E, _, hn, U, hU, hA, h⟩ := h
  refine ⟨Problem.bad (primes P) E, ?_, U, hU, hA, ?_⟩
  · refine (Problem.fraction_bad ..).trans ?_
    rcases (primes P).card.eq_zero_or_pos with hz|hz
    · simp [hz, ht.le]
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hz) (by positivity), one_mul, mul_comm]
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < T by positivity)
    calc
      _ = 2 * t * (T * E.card) := by ring
      _ ≤ 2 * t * (c * (primes P).card) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
      _ ≤ _ := by rw [← mul_assoc (2 * t)]; exact mul_le_mul_of_nonneg_right he (by positivity)
  · intro q b hb F hF u hu
    have hne : q.val ∉ E := fun hin => hb (by simp [Problem.bad, hin])
    exact h _ q.property hne b F hF u hu (hall _ q.property b F hF u hu)

theorem subgroup_step (B : RationalFilteredNilmanifold L s d) (v : L)
    (hp : 2 ≤ p) (hd : (d : ℝ) ≤ p) {R₀ : D.Case} (R : LieSubalgebra ℚ L → D.Case)
    (hq : D.Branch P N gap T 0 1 A R₀)
    (h : ∀ K, StepDrop.Small B K p → v ∉ K → D.Branch P N gap T c M A (R K))
    {t : ℝ} (ht : 0 < t) (hT : 0 < T) (he : 2 * t * ((subgroupBudget p : ℝ) * c) ≤ T)
    (hall : ∀ q ∈ primes P, ∀ (b : Fin q) F, D.allowed F →
      ∀ u ∈ D.localLifts q b, R₀ q b F u ∨
        ∃ K, StepDrop.Small B K p ∧ v ∉ K ∧ R K q b F u) :
    D.Step (primes P) N gap (1 / (2 * (t : ℝ))) (1 + subgroupBudget p * M) A := by
  have hb := hq.pair (subgroup_branches B v hp hd R h)
  rw [zero_add] at hb
  exact real_step hb ht hT (by simpa only [Nat.cast_mul] using he) hall

end Chowla.Minimax
