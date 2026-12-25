/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.LayerAlgorithm
meta import LeanPoolLinters.Challenge

/-!
# Repetitions and computation of labelled block relations

The first three exercises classify repetitions and realize permutation orders. The remaining
four link literal substitutions to finite tables, solve for the first repetition, bound the
number and size of oracle queries, and characterize minimality by a finite test.
-/

challenge_pair

public theorem problem_classify :
    ∀ {Q B : Type} {k : ℕ} [Fintype Q] (φ : Q → List Q)
      (_u : ∀ x, (φ x).length = k) (h : Q → B),
    ∃ s d : ℕ, s ≤ max 1 (Fintype.card Q - 2) * (Fintype.card Q).choose 2 ∧
      0 < d ∧ NP13.R φ h = s + d ∧
      (∀ m : ℕ, (∀ q : ℕ, 0 < q → q ≤ (Fintype.card Q).choose 2 → q ∣ m) → d ∣ m) ∧
      ∀ (i e : ℕ), 0 < e → (NP13.At φ h i = NP13.At φ h (i + e) ↔ s ≤ i ∧ d ∣ e) :=
  NP13.classify

public theorem problem_exact_permutation :
    ∀ {n k : ℕ} (_hn : 0 < n) (_hk : 2 ≤ k) (σ : Equiv.Perm (Fin n)),
    NP13.Exact (n + 1) k (orderOf σ) :=
  NP13.exact_permutation

public theorem problem_original :
    ∀ (n k : ℕ) (_hn : 2 ≤ n) (_hk : 2 ≤ k),
    ∃ (φ : Fin n → List (Fin n)) (h : Fin n → Bool) (z : Fin n),
      (∀ x, (φ x).length = k) ∧
      (∃ u, φ z = z :: u) ∧
      (∀ x, ∃ r : ℕ, x ∈ (List.flatMap φ)^[r] [z]) ∧
      (h z = false ∧ ∃ x, h x = true) ∧
      0 < (Finset.univ : Finset (Equiv.Perm (Fin (n - 1)))).sup orderOf ∧
      (∀ p : ℕ, (∃ s : ℕ, ∀ r, s ≤ r → ∀ x y,
        NP13.Paper.level φ h r x y ↔ NP13.Paper.level φ h (r + p) x y) ↔
        (Finset.univ : Finset (Equiv.Perm (Fin (n - 1)))).sup orderOf ∣ p) ∧
      (Finset.univ : Finset (Equiv.Perm (Fin (n - 1)))).sup orderOf ≤
        Nat.card (Set.range (NP13.Paper.level φ h)) :=
  NP13.Paper.original

public theorem problem_measure_spec :
    ∀ {Q B : Type} {k : ℕ} (φ : Q → List Q) (u : ∀ x, (φ x).length = k) (h : Q → B)
      [Fintype Q] [DecidableEq Q] [DecidableEq B] (r : ℕ) (z : Q × Q),
    z ∈ NP13.measure φ u h r ↔ NP13.At φ h r z.1 z.2 :=
  NP13.measure_spec

public theorem problem_analyse :
    ∀ {Q B : Type} [Fintype Q] [DecidableEq Q] [DecidableEq B]
      {k : ℕ} (φ : Q → List Q) (u : ∀ x, (φ x).length = k) (h : Q → B),
    let n := Fintype.card Q
    let a := PeriodPeel.solve (n.choose 2) (max 1 (n - 2) * n.choose 2) (NP13.equal φ u h)
    a.1 ≤ max 1 (n - 2) * n.choose 2 ∧ 0 < a.2 ∧
    Nat.card (Set.range (NP13.At φ h)) = a.1 + a.2 ∧
    ∀ i e : ℕ, 0 < e → (NP13.At φ h i = NP13.At φ h (i + e) ↔ a.1 ≤ i ∧ a.2 ∣ e) :=
  NP13.analyse

public theorem problem_query_bound :
    ∀ (M T : ℕ),
    PeriodPeel.Queries T M.factorial (T + M * (M + 1) / 2) (PeriodPeel.solve M T) ∧
    T + M.factorial < 2 ^ (max T (M * M) + 1) :=
  NP13.query_bound

public theorem problem_at_certificate_iff :
    ∀ {Q B : Type} (_finiteQ : Fintype Q) {k : ℕ} (φ : Q → List Q)
      (_u : ∀ x, (φ x).length = k) (h : Q → B) (s P : ℕ),
    (0 < P ∧ NP13.At φ h s = NP13.At φ h (s + P) ∧
      (1 ≤ s → NP13.At φ h (s - 1) ≠ NP13.At φ h (s - 1 + P)) ∧
      ∀ p : ℕ, Nat.Prime p → p ∣ P → NP13.At φ h s ≠ NP13.At φ h (s + P / p)) ↔
    (0 < P ∧ ∀ i e : ℕ, 0 < e → (NP13.At φ h i = NP13.At φ h (i + e) ↔ s ≤ i ∧ P ∣ e)) :=
  NP13.at_certificate_iff
