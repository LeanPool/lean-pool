/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.LayerAlgorithm
public import LeanPool.LayerRelations.WidthTheorems
public import LeanPool.LayerRelations.PermGrowth
meta import LeanPoolLinters.Challenge

/-!
# Labelled block relations and exact-length output agreement

Seven exercises concern uniform substitutions, their repetition parameters and the finite
solver. Five further exercises use a connected family of edges in a state machine to bound the
onset and test periods. The last seven exercises concern the weight of a period,
numerical certificates and substitutions with a permutation column.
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

open LengthRows

public theorem problem_uniform_shift :
    ∀ {Q A E C : Type} {step : Q → A → Q} {l r : E → Q} {pick : E → A} {next : E → E}
      (_finiteE : Fintype E) [Nonempty E] [Fintype Q]
      (_tr : Follows step l r pick next) (_sp : Spans l r) (s : ℕ),
    ∃ p : ℕ, s < p ∧ ∀ (f : Q → C) n, Fintype.card Q - 2 ≤ n →
      ∀ x y, MatchRows step f n x y ↔ MatchRows step f (n + p) x y :=
  ExactWidth.uniform_shift

public theorem problem_onset_bound :
    ∀ {Q A E C : Type} {step : Q → A → Q} {l r : E → Q} {pick : E → A} {next : E → E}
      (_finiteE : Fintype E) [Nonempty E] [Fintype Q]
      (_tr : Follows step l r pick next) (_sp : Spans l r) (f : Q → C) (s d : ℕ)
      (_per : ∀ j, s ≤ j → ∀ x y, MatchRows step f j x y ↔ MatchRows step f (j + d) x y)
      (n : ℕ) (_hn : Fintype.card Q - 2 ≤ n) (x y : Q),
    MatchRows step f n x y ↔ MatchRows step f (n + d) x y :=
  ExactWidth.onset_bound

public theorem problem_tight :
    ∀ (k : ℕ),
    ∃ (t : Fin (k + 3) → Bool → Fin (k + 3)) (b : Fin (k + 3) → Bool)
      (u v : Fin (k + 2) → Fin (k + 3)) (a : Fin (k + 2) → Bool)
      (g : Fin (k + 2) → Fin (k + 2)),
      Spans u v ∧ Follows t u v a g ∧ t 0 false = 0 ∧
      (∀ x, ∃ w : List Bool, w.foldl t 0 = x) ∧
      (∀ x y, x ≠ y → ∃ w, eval t b x w ≠ eval t b y w) ∧
      ∀ n d : ℕ, 0 < d →
        ((∀ x y, MatchRows t b n x y ↔ MatchRows t b (n + d) x y) ↔ k + 1 ≤ n) :=
  ExactWidth.tight

public theorem problem_cyclic_test :
    ∀ {Q A E : Type} {step : Q → A → Q} {l r : E → Q} {pick : E → A} {next : E → E}
      (_tr : Follows step l r pick next) (_sp : Spans l r)
      {N : ℕ} (_pos : 0 < N) (_cycle : ∀ e, hop next N e = e) (o : Q → Bool) (d : ℕ),
    Period step o d ↔ ∀ e, Calm o l r e ↔ Calm o l r (hop next d e) :=
  ExactWidth.cyclic_test

public theorem problem_period_120 :
    ∃ (t : Fin 14 → Bool → Fin 14) (b : Fin 14 → Bool) (q : Fin 14),
      t q false = q ∧ (∀ x, ∃ w : List Bool, w.foldl t q = x) ∧
      (∀ x y, x ≠ y → ∃ w, eval t b x w ≠ eval t b y w) ∧
      ∀ d : ℕ, Period t b d ↔ 120 ∣ d :=
  ExactWidth.period_120

public theorem problem_weight_dilate :
    ∀ {a n : ℕ} (_ha : 0 < a) (_hn : 0 < n),
    max 1 (NP13.weight (a * n)) ≤ a * max 1 (NP13.weight n) :=
  NP13.weight_dilate

public theorem problem_weight_of_blocks :
    ∀ {n P : ℕ} (_cert : NP13.HasBlocks n P), NP13.weight P ≤ n - 1 :=
  NP13.weight_of_blocks

public theorem problem_subexponential :
    ∀ (m : ℕ) (_hm : 0 < m),
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ s N : ℕ, 0 < N →
      s ≤ max 1 (n - 2) * n.choose 2 → NP13.weight N ≤ n - 1 → (s + N) ^ m < 2 ^ n :=
  NP13.subexponential

public theorem problem_layer_subexp_of_blocks :
    ∀ (m : ℕ) (_hm : 0 < m),
    ∃ n₀ : ℕ, ∀ (Q B : Type) [Fintype Q], n₀ ≤ Fintype.card Q →
      ∀ (k : ℕ) (φ : Q → List Q) (_ : ∀ x, (φ x).length = k) (h : Q → B),
      (∀ d, NP13.Least φ h d → NP13.HasBlocks (Fintype.card Q) d) →
        (NP13.R φ h) ^ m < 2 ^ Fintype.card Q :=
  NP13.layer_subexp_of_blocks

public theorem problem_permuted_period :
    ∀ {Q B : Type} {k : ℕ} [Fintype Q] (φ : Q → List Q)
      (u : ∀ x, (φ x).length = k) (h : Q → B) (d : Fin k) (σ : Equiv.Perm Q)
      (_col : NP13.IsColumn φ u d σ) (P : ℕ) (_least : NP13.Least φ h P),
    P ∣ orderOf σ ∧ NP13.weight P ≤ Fintype.card Q - 1 :=
  NP13.permuted_period

public theorem problem_permuted_bound :
    ∀ {Q B : Type} {k : ℕ} [Fintype Q] (φ : Q → List Q)
      (u : ∀ x, (φ x).length = k) (h : Q → B) (d : Fin k) (σ : Equiv.Perm Q)
      (_col : NP13.IsColumn φ u d σ),
    NP13.R φ h ≤ max 1 (Fintype.card Q - 2) * (Fintype.card Q).choose 2 + orderOf σ :=
  NP13.permuted_bound

public theorem problem_permuted_subexponential :
    ∀ (m : ℕ) (_hm : 0 < m),
    ∃ n₀ : ℕ, ∀ (Q B : Type) [Fintype Q], n₀ ≤ Fintype.card Q →
      ∀ (k : ℕ) (φ : Q → List Q) (u : ∀ x, (φ x).length = k) (h : Q → B)
        (d : Fin k) (σ : Equiv.Perm Q), NP13.IsColumn φ u d σ →
          (NP13.R φ h) ^ m < 2 ^ Fintype.card Q :=
  NP13.permuted_subexponential
