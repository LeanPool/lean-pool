/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.BinarySolution
public import LeanPool.FactorComparisons.Boundaries
public import LeanPool.FactorComparisons.ExactPower
public import LeanPool.FactorComparisons.FactorOrder
public import LeanPool.FactorComparisons.FactorialSolution
public import LeanPool.FactorComparisons.Palette
public import LeanPool.FactorComparisons.Quartic
public import LeanPool.FactorComparisons.Solution
meta import LeanPoolLinters.Challenge

/-!
# Factor equality for automatic sequences and periodic markers

The first ten statements give a general upper bound and lower bounds from explicit generators.
Four use transversal partitions, with binary output and a radix that grows with the family.
The next eleven concern periodic sequences. Completion applies to words periodic from zero.
The exact counts for powers of the radix and the boundary estimates for general periods
concern indicators of multiples. The three input tracks allow leading zeros and empty words.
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

public theorem problem_generator_minimum :
    ∀ {k : ℕ} (_hk : 2 ≤ k) (s : ℕ),
    IsLeast {m : ℕ | ∃ (q : Fin m) (δ : Fin m → Fin k → Fin m) (τ : Fin m → Bool),
      Generates (PowerTests.mark (k ^ s)) q δ τ} (s + 1) :=
  FactorBound.PowerTests.generator_minimum

public theorem problem_marker_quartic :
    ∀ (k s : ℕ) (_hk : 2 ≤ k) (r : ℕ)
    (q : Fin r) (f : Fin r → Col k → Option (Fin r)) (out : Fin r → Bool)
    (_correct : ∀ w, accepts q f out w ↔
      equalAt (PowerTests.mark (k ^ s)) (w.foldl extend initial)),
    s * (s - 1) ^ 2 * (s - 2) ≤ 6 * r :=
  FactorBound.PowerTests.quartic

public theorem problem_marker_upper :
    ∀ (k s : ℕ) (_hk : 2 ≤ k),
    let N := 8192 * (s + 1) ^ 4
    ∃ (start : Fin N) (step : Fin N → Col k → Fin N) (out : Fin N → Bool),
      ∀ w : List (Col k), out (w.foldl step start) = true ↔
        equalAt (PowerTests.mark (k ^ s)) (w.foldl extend initial) :=
  FactorBound.PowerTests.upper

public theorem problem_periodic_totalize :
    ∀ {k n p : ℕ} {A : Type} (_hk : 2 ≤ k)
    (h : ℕ → A) (_hp : 0 < p) (_per : ∀ i, h (i + p) = h i)
    (start : Fin n) (f : Fin n → Col k → Option (Fin n)) (out : Fin n → Bool)
    (_correct : ∀ w, accepts start f out w ↔ equalAt h (w.foldl extend initial)),
    ∃ g : Fin n → Col k → Fin n,
      (∀ u d z, f u d = some z → g u d = z) ∧
      ∀ w : List (Col k), out (w.foldl g start) = true ↔ equalAt h (w.foldl extend initial) :=
  FactorBound.Live.totalize

public theorem problem_marker_exact_lower :
    ∀ (k s : ℕ) (_hk : 2 ≤ k) (r : ℕ)
    (start : Fin r) (f : Fin r → Col k → Option (Fin r)) (out : Fin r → Bool)
    (_correct : ∀ w, accepts start f out w ↔
      equalAt (PowerTests.mark (k ^ s)) (w.foldl extend FactorBound.initial)),
    MarkerExact.sixTimes k s ≤ 6 * (r : ℤ) :=
  MarkerExact.lower

public theorem problem_marker_exact_attain :
    ∀ (k s : ℕ) (_hk : 2 ≤ k),
    ∃ (r : ℕ) (start : Fin r) (step : Fin r → Col k → Fin r) (out : Fin r → Bool),
      6 * (r : ℤ) = MarkerExact.sixTimes k s ∧
      ∀ w : List (Col k), out (w.foldl step start) = true ↔
        equalAt (PowerTests.mark (k ^ s)) (w.foldl extend FactorBound.initial) :=
  MarkerExact.attain

public theorem problem_marker_zero_size :
    ∀ {p k R : ℕ} (_hp : 3 ≤ p) (_hk : 2 ≤ k) (_big : p ≤ k ^ R),
    Nat.card (Set.range (MarkerWindows.atZero p k)) =
      MarkerWindows.total p k (MarkerWindows.vz p) 1 R ^ 2 :=
  MarkerWindows.zero_size

public theorem problem_marker_full_size :
    ∀ {p k R : ℕ} (_hp : 3 ≤ p) (_hk : 2 ≤ k) (_big : p ≤ k ^ R),
    Nat.card (Set.range (MarkerWindows.atFull p k)) =
      MarkerWindows.total p k (MarkerWindows.va p) 1 R :=
  MarkerWindows.full_size

public theorem problem_marker_late_size :
    ∀ {p k R : ℕ} (_hp : 3 ≤ p) (_hk : 2 ≤ k) (_big : p ≤ k ^ R),
    Nat.card (Set.range (MarkerWindows.later p k)) = MarkerWindows.lateNumber p k R :=
  MarkerWindows.late_size

public theorem problem_marker_windows_lower :
    ∀ {p k R L m : ℕ} (_hp : 3 ≤ p) (_hk : 2 ≤ k) (_big : p ≤ k ^ R)
    (_l : k ^ L + 2 ≤ p) (_h : m ∈ MarkerWindows.sizes p k),
    MarkerWindows.baseline p k R + MarkerWindows.credit p k L ≤ m :=
  MarkerWindows.lower

public theorem problem_marker_tight :
    ∀ {p k R : ℕ} (_hp : 3 ≤ p) (_hk : 2 ≤ k) (_big : p ≤ k ^ R),
    IsLeast (MarkerWindows.sizes p k) (MarkerWindows.baseline p k R) ↔ p ≤ k + 1 :=
  MarkerWindows.tight
