/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CurvaturePower.Elastica
public import LeanPool.CurvaturePower.Existence
public import LeanPool.CurvaturePower.Unbounded
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open CurvaturePower

public theorem problem_leastEnergy_le_energy :
    ∀ {a b : ℝ}, a < b → ∀ {m : ℝ}, m < -1 → ∀ γ : Curve a b,
      leastEnergy m (b - a) (γ.p a) (γ.p b) ≤ energy m γ :=
  sorry

public theorem problem_exists_energy_eq_leastEnergy :
    ∀ {a b : ℝ}, a < b → ∀ {m : ℝ}, m < 0 → ∀ y₀ p₀ p₁ : ℝ,
      ∃ γ : Curve a b, γ.y a = y₀ ∧ γ.p a = p₀ ∧ γ.p b = p₁ ∧
        energy m γ = leastEnergy m (b - a) p₀ p₁ :=
  sorry

public theorem problem_minimum :
    ∀ {a b : ℝ}, a < b → ∀ {m A : ℝ}, m < -1 → ∀ {γ γ' : Curve a b}, IsExtremal m A γ →
      SameTangents γ γ' → energy m γ ≤ energy m γ' ∧
        (energy m γ' = energy m γ → ∀ x ∈ Set.Icc a b, γ'.p x = γ.p x) :=
  sorry

public theorem problem_maximum :
    ∀ {a b : ℝ}, a < b → ∀ {m A : ℝ}, -1 < m → m < 0 → ∀ {γ γ' : Curve a b},
      IsExtremal m A γ → SameTangents γ γ' → (∀ x ∈ Set.Icc a b, 0 ≤ A * γ'.q x) →
        energy m γ' ≤ energy m γ ∧
          (energy m γ' = energy m γ → ∀ x ∈ Set.Icc a b, γ'.p x = γ.p x) :=
  sorry

public theorem problem_minimum_of_pos :
    ∀ {a b : ℝ}, a < b → ∀ {m A : ℝ}, 0 < m → ∀ {γ γ' : Curve a b}, IsExtremal m A γ →
      SameTangents γ γ' → (∀ x ∈ Set.Icc a b, 0 < A * γ'.q x) →
        energy m γ ≤ energy m γ' ∧
          (energy m γ' = energy m γ → ∀ x ∈ Set.Icc a b, γ'.p x = γ.p x) :=
  sorry

public theorem problem_exists_near_energy_gt :
    ∀ {a b : ℝ}, a < b → ∀ {m : ℝ}, m < -1 → ∀ (γ : Curve a b) (M : ℝ) {δ : ℝ}, 0 < δ →
      ∃ γ' : Curve a b, SameEnds γ γ' ∧
        (∀ x ∈ Set.Icc a b, |γ'.y x - γ.y x| ≤ δ ∧ |γ'.p x - γ.p x| ≤ δ) ∧ M < energy m γ' :=
  sorry

public theorem problem_exists_near_energy_gt_of_ne_zero :
    ∀ {a b : ℝ}, a < b → ∀ {m : ℝ}, m < -1 → ∀ γ : Curve a b,
      (∀ x ∈ Set.Icc a b, γ.q x ≠ 0) → ∀ {δ : ℝ}, 0 < δ →
        ∃ γ' : Curve a b, SameEnds γ γ' ∧ (∀ x ∈ Set.Icc a b, |γ'.y x - γ.y x| ≤ δ ∧
          |γ'.p x - γ.p x| ≤ δ ∧ |γ'.q x - γ.q x| ≤ δ) ∧ energy m γ < energy m γ' :=
  sorry

public theorem problem_exists_energy_gt_of_neg :
    ∀ {a b : ℝ}, a < b → ∀ {m : ℝ}, -(1 / 2) < m → m < 0 → ∀ (γ : Curve a b) (M : ℝ),
      ∃ γ' : Curve a b, SameEnds γ γ' ∧ M < energy m γ' :=
  sorry

public theorem problem_energy_eq :
    ∀ {a b : ℝ}, a < b → ∀ {c : ℝ} {γ : Curve a b}, IsElastica c γ →
      energy (-2) γ = 4 * (b - a) / c ^ 2 :=
  sorry

public theorem problem_le_energy :
    ∀ {a b : ℝ}, a < b → ∀ {c : ℝ} {γ γ' : Curve a b}, IsElastica c γ → SameTangents γ γ' →
      4 * (b - a) / c ^ 2 ≤ energy (-2) γ' :=
  sorry
