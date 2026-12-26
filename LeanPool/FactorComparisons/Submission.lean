/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.BinarySolution
public import LeanPool.FactorComparisons.FactorOrder
public import LeanPool.FactorComparisons.FactorialSolution
public import LeanPool.FactorComparisons.Palette
public import LeanPool.FactorComparisons.Solution
meta import LeanPoolLinters.Challenge

/-!
# Ten bounds for factor equality

Both positions and the length are read together. The first statement constructs a total
comparator. The nine lower bounds allow missing transitions, which reject the input.
In the last four statements the base depends on the family of partitions.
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

public theorem problem_partitions :
    ∀ {n c : ℕ} {I A : Type} [Fintype I] (_rowEq : DecidableEq I)
    (_hn : 0 < n) (p : I → ℕ)
    (_pos : ∀ i, 0 < p i)
    (_cop : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (row : Fin n → I) (j : Fin n → ℕ) (_room : ∀ x, j x + 1 < p (row x))
    (_inj : ∀ x y, row x = row y → j x = j y → x = y)
    (paint : Fin c → Fin n → A)
    (_distinct : ∀ d x y, row x = row y → paint d x = paint d y → x = y)
    (_apart : ∀ d e, (∀ x y, paint d x = paint d y ↔ paint e x = paint e y) → d = e),
    let b := Many.base n c
    ∃ (h : ℕ → Bool) (q : Fin (Many.states p))
      (δ : Fin (Many.states p) → Fin b → Fin (Many.states p)) (τ : Fin (Many.states p) → Bool),
      Generates h q δ τ ∧
      ∀ (m : ℕ) (s : Fin m) (f : Fin m → Col b → Option (Fin m)) (out : Fin m → Bool),
        (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) → c ≤ m :=
  FactorBound.Many.partitions

public theorem problem_rows :
    ∀ (l t : ℕ) (_ht : 0 < t)
    (p : Option (Fin l) → ℕ) (_room : ∀ i, t < p i)
    (_cop : ∀ i j, i ≠ j → (p i).Coprime (p j)),
    let n := (l + 1) * t
    let b := 1 + n + n * (t.factorial ^ l)
    let m := (∑ i, p i) + 1
    ∃ (h : ℕ → Bool) (q : Fin m) (δ : Fin m → Fin b → Fin m) (τ : Fin m → Bool),
      Generates h q δ τ ∧
      ∀ (v : ℕ) (s : Fin v) (f : Fin v → Col b → Option (Fin v)) (out : Fin v → Bool),
        (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) → t.factorial ^ l ≤ v :=
  FactorBound.Many.rows

public theorem problem_many_factorials :
    ∀ (l a : ℕ) (_ha : 0 < a),
    let t := l.factorial * a
    let n := (l + 1) * t
    let b := 1 + n + n * (t.factorial ^ l)
    let m := 1 + ∑ i : Option (Fin l), (1 + l.factorial * (a + Many.row i))
    ∃ (h : ℕ → Bool) (q : Fin m) (δ : Fin m → Fin b → Fin m) (τ : Fin m → Bool),
      Generates h q δ τ ∧
      ∀ (v : ℕ) (s : Fin v) (f : Fin v → Col b → Option (Fin v)) (out : Fin v → Bool),
        (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) → t.factorial ^ l ≤ v :=
  FactorBound.many_factorials

public theorem problem_palette :
    ∀ {I : Type} [Fintype I] (_rowEq : DecidableEq I)
    (p t : I → ℕ) (b : ℕ)
    (_hn : 0 < ∑ i, t i) (_colors : ∀ i, t i ≤ b)
    (_space : ∀ i, t i < p i)
    (_coprime : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)),
    ∃ c : ℕ, 0 < c ∧ (∏ i, Nat.descFactorial b (t i)) ≤ c * b.factorial ∧
    let k := 1 + (∑ i, t i) + (∑ i, t i) * c
    let m := (∑ i, p i) + 1
    ∃ (h : ℕ → Bool) (start : Fin m) (step : Fin m → Fin k → Fin m) (label : Fin m → Bool),
      Generates h start step label ∧
      ∀ (v : ℕ) (init : Fin v) (read : Fin v → Col k → Option (Fin v)) (acc : Fin v → Bool),
        (∀ w, accepts init read acc w ↔ equalAt h (w.foldl extend initial)) → c ≤ v :=
  FactorBound.Many.palette
