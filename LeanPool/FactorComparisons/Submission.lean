/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.BinarySolution
public import LeanPool.FactorComparisons.FactorOrder
public import LeanPool.FactorComparisons.FactorialSolution
public import LeanPool.FactorComparisons.Solution
meta import LeanPoolLinters.Challenge

/-!
# Six bounds for factor equality

Both positions and the length are read together. The first statement constructs a total
comparator. The five lower bounds allow missing transitions, which reject the input.
-/

challenge_pair

open FactorBound

public theorem problem_factor_upper :
    ∀ {k m : ℕ} (_hk : 2 ≤ k) {A : Type}
    (h : ℕ → A) (q : Fin m) (δ : Fin m → Fin k → Fin m) (τ : Fin m → A)
    (_H : Generates h q δ τ),
    let n := m ^ 4 * (2 * m) ^ (8 * m)
    ∃ (start : Fin n) (step : Fin n → Col k → Fin n) (out : Fin n → Bool),
      ∀ w : List (Col k), out (w.foldl step start) = true ↔ equalAt h (w.foldl extend initial) :=
  FactorBound.factor_upper

public theorem problem_factorial_lower :
    ∀ (t : ℕ) (_ht : 2 ≤ t),
    let b := 1 + t + t * t.factorial
    ∃ (h : ℕ → Bool) (q : Fin (2 * t + 2))
      (δ : Fin (2 * t + 2) → Fin b → Fin (2 * t + 2)) (τ : Fin (2 * t + 2) → Bool),
      Generates h q δ τ ∧
      ∀ (n : ℕ) (s : Fin n) (f : Fin n → Col b → Option (Fin n)) (out : Fin n → Bool),
        (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) → t.factorial ≤ n :=
  FactorBound.factorial_lower

public theorem problem_binary_lower :
    ∀ (t : ℕ)
    (p : Fin t → ℕ) (_hp : ∀ i, 2 ≤ p i)
    (_cop : ∀ i j, i ≠ j → (p i).Coprime (p j)),
    let m := (∑ i, p i) + t + 3
    ∃ (h : ℕ → Bool) (q : Fin m) (δ : Fin m → Fin 2 → Fin m) (τ : Fin m → Bool),
      Generates h q δ τ ∧
      ∀ (n : ℕ) (s : Fin n) (f : Fin n → Col 2 → Option (Fin n)) (out : Fin n → Bool),
        (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) → (∏ i, p i) ≤ n :=
  FactorBound.binary_lower

public theorem problem_lcm_lower :
    ∀ {k t : ℕ} (p : Fin (t + 1) → ℕ) (_hk : 2 ≤ k)
    (_hp : ∀ i, 2 ≤ p i) (_varied : ∃ i j, p i ≠ p j),
    let m := (∑ i, p i) + (t + 1)
    ∃ (h : ℕ → Bool) (q : Fin m) (δ : Fin m → Fin k → Fin m) (τ : Fin m → Bool),
      Generates h q δ τ ∧
      ∀ (n : ℕ) (s : Fin n) (f : Fin n → Col k → Option (Fin n)) (out : Fin n → Bool),
        (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) → Finset.univ.lcm p ≤ n :=
  FactorBound.Unanimity.lcm_lower

public theorem problem_phase_lower :
    ∀ {k t : ℕ} (p : Fin (t + 1) → ℕ) (_hk : 2 ≤ k)
    (_hp : ∀ i, 2 ≤ p i)
    (_cop : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (_varied : ∃ i j, p i ≠ p j),
    let m := (∑ i, p i) + (t + 1)
    ∃ (h : ℕ → Bool) (q : Fin m) (δ : Fin m → Fin k → Fin m) (τ : Fin m → Bool),
      Generates h q δ τ ∧
      ∀ (n : ℕ) (s : Fin n) (f : Fin n → Col k → Option (Fin n)) (out : Fin n → Bool),
        (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) →
          ((∑ i, (p i - 1) / 2) + 1) * (∏ i, p i) ≤ n :=
  FactorBound.Unanimity.phase_lower

public theorem problem_above_landau :
    ∀ (k m : ℕ) (_hk : 2 ≤ k) (_hm : 1 ≤ m),
    ∃ b ≤ m, ∃ (h : ℕ → Bool) (q : Fin b) (δ : Fin b → Fin k → Fin b) (τ : Fin b → Bool),
      Generates h q δ τ ∧
      ∀ (n : ℕ) (s : Fin n) (f : Fin n → Col k → Option (Fin n)) (out : Fin n → Bool),
        (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) →
        m ^ 2 ≤ n ∧
        ∀ (t : ℕ) (a : Fin t → ℕ), (∀ i, 0 < a i) → (∑ i, a i) ≤ m →
          Finset.univ.lcm a + (if 2 ≤ m then 1 else 0) ≤ n :=
  FactorBound.above_landau
