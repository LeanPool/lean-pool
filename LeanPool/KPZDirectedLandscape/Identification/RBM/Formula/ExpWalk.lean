/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The exponential walk of NQR and its first-step decomposition

NQR Thm. 2.1 and Prop. 5.7 use a random walk `(B_k)_{k ≥ 0}` with `Exp[1]` steps to the left,
`B_0 = x`, and its hitting time `τ = min{k ≥ 0 : B_k ≥ X₀(k + 1)}` of the epigraph of the
initial data. Only the event `τ < m` and `(τ, B_τ)` on it enter, which depend on the first `m`
steps; we realize the walk on `m` independent `Exp[1]` steps.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace KPZIdentification.RBM.Formula

/-- The law of `m` independent `Exp[1]` steps. -/
noncomputable def rbmExpSteps (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ => expMeasure 1

instance rbmExpSteps_isProbabilityMeasure (m : ℕ) : IsProbabilityMeasure (rbmExpSteps m) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  unfold rbmExpSteps
  infer_instance

/-- The walk `B_j = x − (ω_0 + ⋯ + ω_{j−1})` with leftward steps `ω`. -/
def rbmWalk {m : ℕ} (x : ℝ) (ω : Fin m → ℝ) (j : ℕ) : ℝ :=
  x - ∑ i : Fin m, if (i : ℕ) < j then ω i else 0

/-- The hitting time `τ = min{j ≥ 0 : B_j ≥ X₀(j + 1)}` of NQR, observed before `m`; it is `m`
when the walk does not hit before time `m`. -/
noncomputable def rbmHitTime (X0 : ℕ → ℝ) {m : ℕ} (x : ℝ) (ω : Fin m → ℝ) : ℕ := by
  classical
  exact if h : ∃ j, j < m ∧ X0 (j + 1) ≤ rbmWalk x ω j then Nat.find h else m

/-- The stopped payoff `f(τ, B_τ) 1_{τ < m}`. -/
noncomputable def rbmHitPayoff (X0 : ℕ → ℝ) (f : ℕ → ℝ → ℝ) {m : ℕ} (x : ℝ)
    (ω : Fin m → ℝ) : ℝ :=
  if rbmHitTime X0 x ω < m then f (rbmHitTime X0 x ω) (rbmWalk x ω (rbmHitTime X0 x ω)) else 0

theorem rbmWalk_zero {m : ℕ} (x : ℝ) (ω : Fin m → ℝ) : rbmWalk x ω 0 = x := by
  simp [rbmWalk]

theorem rbmWalk_cons_succ {m : ℕ} (x s : ℝ) (ω : Fin m → ℝ) (j : ℕ) :
    rbmWalk x (Fin.cons s ω : Fin (m + 1) → ℝ) (j + 1) = rbmWalk (x - s) ω j := by
  simp only [rbmWalk, Fin.sum_univ_succ, Fin.val_zero, Nat.zero_lt_succ, ite_true, Fin.cons_zero,
    Fin.val_succ, Nat.add_lt_add_iff_right, Fin.cons_succ]
  ring

theorem rbmHitTime_lt_iff (X0 : ℕ → ℝ) {m : ℕ} (x : ℝ) (ω : Fin m → ℝ) :
    rbmHitTime X0 x ω < m ↔ ∃ j, j < m ∧ X0 (j + 1) ≤ rbmWalk x ω j := by
  classical
  unfold rbmHitTime
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => (Nat.find_spec h).1⟩
  · exact ⟨fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' h⟩

/-- At the hitting time the walk lies in the epigraph of the initial data. -/
theorem rbmHitTime_spec (X0 : ℕ → ℝ) {m : ℕ} (x : ℝ) (ω : Fin m → ℝ)
    (h : rbmHitTime X0 x ω < m) :
    X0 (rbmHitTime X0 x ω + 1) ≤ rbmWalk x ω (rbmHitTime X0 x ω) := by
  classical
  have hex := (rbmHitTime_lt_iff X0 x ω).mp h
  have : rbmHitTime X0 x ω = Nat.find hex := by unfold rbmHitTime; rw [dite_eq_left hex]
  rw [this]
  exact (Nat.find_spec hex).2

/-- Before the hitting time the walk stays below the initial data. -/
theorem rbmHitTime_min (X0 : ℕ → ℝ) {m : ℕ} (x : ℝ) (ω : Fin m → ℝ)
    (h : rbmHitTime X0 x ω < m) :
    ∀ i < rbmHitTime X0 x ω, rbmWalk x ω i < X0 (i + 1) := by
  classical
  have hex := (rbmHitTime_lt_iff X0 x ω).mp h
  have e : rbmHitTime X0 x ω = Nat.find hex := by unfold rbmHitTime; rw [dite_eq_left hex]
  intro i hi
  have hmin := Nat.find_min hex (e ▸ hi)
  exact not_le.mp fun h' => hmin ⟨by omega, h'⟩

theorem rbmHitTime_eq_of {X0 : ℕ → ℝ} {m : ℕ} {x : ℝ} {ω : Fin m → ℝ} {j : ℕ} (hj : j < m)
    (hp : X0 (j + 1) ≤ rbmWalk x ω j) (hmin : ∀ i < j, rbmWalk x ω i < X0 (i + 1)) :
    rbmHitTime X0 x ω = j := by
  classical
  have hex : ∃ j, j < m ∧ X0 (j + 1) ≤ rbmWalk x ω j := ⟨j, hj, hp⟩
  unfold rbmHitTime
  rw [dite_eq_left hex, Nat.find_eq_iff]
  exact ⟨⟨hj, hp⟩, fun i hi h => absurd h.2 (not_le.mpr (hmin i hi))⟩

/-- First-step decomposition of the stopped payoff. -/
theorem rbmHitPayoff_cons (X0 : ℕ → ℝ) (f : ℕ → ℝ → ℝ) {m : ℕ} (x s : ℝ) (ω : Fin m → ℝ) :
    rbmHitPayoff X0 f x (Fin.cons s ω : Fin (m + 1) → ℝ) =
      if X0 1 ≤ x then f 0 x
      else rbmHitPayoff (fun i => X0 (i + 1)) (fun j => f (j + 1)) (x - s) ω := by
  set ω' : Fin (m + 1) → ℝ := Fin.cons s ω
  by_cases h0 : X0 1 ≤ x
  · rw [ite_eq_left h0]
    have hτ : rbmHitTime X0 x ω' = 0 :=
      rbmHitTime_eq_of (Nat.succ_pos _) (by rwa [rbmWalk_zero]) (fun i hi => absurd hi (by omega))
    unfold rbmHitPayoff
    rw [hτ, ite_eq_left (Nat.succ_pos _), rbmWalk_zero]
  · rw [ite_eq_right h0]
    by_cases hex' : ∃ j, j < m ∧ X0 (j + 1 + 1) ≤ rbmWalk (x - s) ω j
    · have hlt' : rbmHitTime (fun i => X0 (i + 1)) (x - s) ω < m :=
        (rbmHitTime_lt_iff _ _ _).mpr hex'
      have hp' := rbmHitTime_spec _ _ _ hlt'
      have hmin' := rbmHitTime_min _ _ _ hlt'
      set τ' := rbmHitTime (fun i => X0 (i + 1)) (x - s) ω
      have hτ : rbmHitTime X0 x ω' = τ' + 1 := by
        refine rbmHitTime_eq_of (by omega) ?_ ?_
        · rw [rbmWalk_cons_succ]; exact hp'
        · intro i hi
          cases i with
          | zero => rw [rbmWalk_zero]; exact not_le.mp h0
          | succ i => rw [rbmWalk_cons_succ]; exact hmin' i (by omega)
      unfold rbmHitPayoff
      rw [hτ, ite_eq_left (by omega : τ' + 1 < m + 1), ite_eq_left hlt', rbmWalk_cons_succ]
    · have hnone : ¬ rbmHitTime X0 x ω' < m + 1 := by
        rw [rbmHitTime_lt_iff]
        rintro ⟨j, hj, hp⟩
        cases j with
        | zero => rw [rbmWalk_zero] at hp; exact h0 hp
        | succ j => rw [rbmWalk_cons_succ] at hp; exact hex' ⟨j, by omega, hp⟩
      have hnone' : ¬ rbmHitTime (fun i => X0 (i + 1)) (x - s) ω < m := by
        rw [rbmHitTime_lt_iff]; exact hex'
      unfold rbmHitPayoff
      rw [ite_eq_right hnone, ite_eq_right hnone']

theorem rbmHitPayoff_zero (X0 : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (x : ℝ) (ω : Fin 0 → ℝ) :
    rbmHitPayoff X0 f x ω = 0 := by
  unfold rbmHitPayoff
  exact ite_eq_right (Nat.not_lt_zero _)

end KPZIdentification.RBM.Formula

end
