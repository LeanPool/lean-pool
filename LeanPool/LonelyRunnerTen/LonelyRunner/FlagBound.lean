/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto
public import LeanPool.LonelyRunnerTen.LonelyRunner.Defs
public import LeanPool.LonelyRunnerTen.LonelyRunner.ProductBound
public import LeanPool.LonelyRunnerTen.LonelyRunner.Budget

/-!
# Flag-Level Bounds: Theorem G and Lemma X

This file formalizes the mathematical derivations of **Theorem G** (§2.4) and **Lemma X(X2)** (§2.5)
that connect the weighted subspace rounding lemma **T6** (`LonelyRunner.ProductBound`) and the exact
rational budget test **T7** (`LonelyRunner.Budget`) to flag-level Gram–Schmidt lower bounds and
counterexample speed-product bounds (`hprod` in `LonelyRunner.Glue`).

## Main results

### 1. Speed-weight properties (`speedWeight`)
* `speedWeight u := 1 + 2 * u - u ^ 2`: the diagonal metric weight `q_k` for normalized speed
  `u_k = v_k / max v ∈ (0, 1]`.
* `speedWeight_bounds`: for `0 < u ≤ 1`, `1 < speedWeight u ∧ speedWeight u ≤ 2`.
* `sq_div_speedWeight_le_half`: for `0 ≤ u ≤ 1`, `u ^ 2 / speedWeight u ≤ 1 / 2`
  (from `1 + 2u - 3u² = (1 - u)(1 + 3u) ≥ 0`).

### 2. Cauchy–Schwarz and Lemma R+ matroid margin bounds
* `sum_sqrt_cost_le`: for weights `0 < q_k ≤ 2`, subspace `L ≤ V` with `finrank L ≤ j`, and
  `F : Finset (Fin n)` with `rank(V|_F) ≤ ρ`,
  `∑ k ∈ F, √(q_k * h_k) ≤ √(2 * |F| * min ρ j)`.
* `margin_sum_le_of_withinBudget`: if `Budget.WithinBudget g R_δ F.card ρ (min ρ j)` holds, then
  `∑ k ∈ F, (2 * g + 2 * R_δ * √(q_k * h_k)) ≤ ρ`, showing that the margin vector lies in the
  matroid independence polytope off the coloops `S` (and `margin_with_coloops_sum_le` on all `E`).

### 3. Theorem G: rounding torus margin points to Lonely Runner witnesses
* `dist1_sub_le`: triangle inequality `dist1 a - |a - b| ≤ dist1 b`.
* `theorem_G_T1`: combining a torus margin point `θ ∈ V` (from Lemma W+) with nearest-plane
  lattice rounding `wNormSq q (wProjOff q v_real (θ - z)) ≤ R ^ 2` when `R ≤ R_δ` produces a
  Lonely Runner witness `t = τ*` for `v`, contradicting `IsCounterexample v`.
* `theorem_G_T1_four_sq_lt` / `theorem_G_T1_tSum_gt`: contrapositive Gram–Schmidt sum bound
  `4 * (δ - g) ^ 2 < tSum`.
* `theorem_G_T3w`: parallel-class contraction variant (T3w) of Theorem G.

### 4. Lemma X(X2): parallel-class shape and product inequalities
* `lemma_X2_shape`: for normalized speeds `u : Fin n → ℝ` in `(0, 1]`, nonempty `C : Finset (Fin
  n)`,
  `e = n - C.card`, and weight share `ρ_C = X / (X + Y) ∈ (0, 1)`,
  1. `∑ k ∈ C, (u k) ^ 2 ≤ e * ρ_C / (1 - ρ_C)`,
  2. `∏ k, (u k) ^ 2 ≤ (e * ρ_C / (C.card * (1 - ρ_C))) ^ C.card`.
* `lemma_X2_log_prod_le`: logarithmic form bounding `log (∏ k, v_k)` via `max v` and `ρ_C`.
-/

@[expose] public section

namespace LonelyRunner

open scoped BigOperators

/-! ### 1. Speed-weight properties -/

/-- The speed-adapted metric weight `q(u) = 1 + 2u - u²` for normalized speed `u ∈ (0, 1]`. -/
def speedWeight (u : ℝ) : ℝ := 1 + 2 * u - u ^ 2

/-- On `[0, 1]`, `1 ≤ speedWeight u`. -/
theorem one_le_speedWeight {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 ≤ speedWeight u := by
  unfold speedWeight
  nlinarith

/-- On `[0, 1]`, `0 < speedWeight u`. -/
theorem speedWeight_pos_of_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < speedWeight u :=
  lt_of_lt_of_le zero_lt_one (one_le_speedWeight hu0 hu1)

/-- For `0 < u ≤ 1`, `1 < speedWeight u ∧ speedWeight u ≤ 2`. -/
theorem speedWeight_bounds {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 < speedWeight u ∧ speedWeight u ≤ 2 := by
  unfold speedWeight
  refine ⟨?_, ?_⟩
  · have h : 0 < u * (2 - u) := mul_pos hu0 (by linarith)
    nlinarith
  · have h : 0 ≤ (1 - u) ^ 2 := sq_nonneg (1 - u)
    nlinarith

theorem one_lt_speedWeight {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 < speedWeight u :=
  (speedWeight_bounds hu0 hu1).1

theorem speedWeight_le_two {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    speedWeight u ≤ 2 :=
  (speedWeight_bounds hu0 hu1).2

theorem speedWeight_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    0 < speedWeight u :=
  lt_trans zero_lt_one (one_lt_speedWeight hu0 hu1)

/-- Key rational inequality for Lemma X(X2): for `0 ≤ u ≤ 1`, `u² / (1 + 2u - u²) ≤ 1 / 2`,
since `1 + 2u - u² - 2u² = (1 - u)(1 + 3u) ≥ 0`. -/
theorem sq_div_speedWeight_le_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ^ 2 / speedWeight u ≤ 1 / 2 := by
  have hq_pos : 0 < speedWeight u := speedWeight_pos_of_nonneg hu0 hu1
  rw [div_le_iff₀ hq_pos]
  unfold speedWeight
  have hfac : 0 ≤ (1 - u) * (1 + 3 * u) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- Since `0 < speedWeight u ≤ 2` on `[0, 1]`, `u² ≤ 2 * (u² / speedWeight u)`. -/
theorem sq_le_two_mul_sq_div_speedWeight {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ^ 2 ≤ 2 * (u ^ 2 / speedWeight u) := by
  have hq_pos : 0 < speedWeight u := speedWeight_pos_of_nonneg hu0 hu1
  have hq_le : speedWeight u ≤ 2 := by
    unfold speedWeight
    nlinarith [sq_nonneg (1 - u)]
  rw [← mul_div_assoc, le_div_iff₀ hq_pos]
  nlinarith [sq_nonneg u, hq_le]

/-! ### 2. Cauchy–Schwarz + Lemma R+ margin bound -/

/-- Elementary Cauchy–Schwarz inequality for `1` and `a` on any `Finset`:
`(∑ i ∈ F, a i)² ≤ |F| * ∑ i ∈ F, (a i)²`, proved via `∑_{i,j ∈ F} (a_i - a_j)² ≥ 0`. -/
theorem sq_sum_le_card_mul_sum_sq {ι : Type*} (F : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ F, a i) ^ 2 ≤ (F.card : ℝ) * ∑ i ∈ F, a i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ F, ∑ j ∈ F, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexpand :
      ∑ i ∈ F, ∑ j ∈ F, (a i - a j) ^ 2 =
        2 * ((F.card : ℝ) * (∑ i ∈ F, a i ^ 2) - (∑ i ∈ F, a i) ^ 2) := by
    have hinner : ∀ i : ι,
        ∑ j ∈ F, (a i - a j) ^ 2 =
          (F.card : ℝ) * a i ^ 2 - 2 * a i * (∑ j ∈ F, a j) + ∑ j ∈ F, a j ^ 2 := by
      intro i
      have h1 : ∀ j : ι, (a i - a j) ^ 2 = a i ^ 2 - 2 * a i * a j + a j ^ 2 := fun j => by ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    have hmul : ∑ x ∈ F, 2 * a x * (∑ j ∈ F, a j) = 2 * (∑ i ∈ F, a i) ^ 2 := by
      rw [← Finset.sum_mul]
      have h2 : ∑ x ∈ F, 2 * a x = 2 * ∑ x ∈ F, a x := (Finset.mul_sum F a 2).symm
      rw [h2]
      ring
    rw [hmul]
    ring
  linarith

/-- Subset weighted leverage sum bound: for `0 < q_k ≤ 2`, `L ≤ V`, `finrank L ≤ j`, and
`rank(V|_F) ≤ ρ`, `∑_{k ∈ F} q_k * h_k ≤ 2 * min ρ j`. -/
theorem sum_cost_subset_le {n : ℕ} (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    {L V : Submodule ℝ (Fin n → ℝ)} (hLV : L ≤ V) {j ρ : ℕ}
    (hL : Module.finrank ℝ L ≤ j)
    (F : Finset (Fin n)) (hF : Module.finrank ℝ (V.map (restrictToF F)) ≤ ρ) :
    ∑ k ∈ F, q k * leverageScore q hq L k ≤ 2 * (min ρ j : ℝ) := by
  have h1 : ∑ k ∈ F, q k * leverageScore q hq L k ≤ 2 * ∑ k ∈ F, leverageScore q hq L k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    exact mul_le_mul_of_nonneg_right (hq2 k) (leverageScore_nonneg q hq L k)
  have hsub_ρ : ∑ k ∈ F, leverageScore q hq L k ≤ (ρ : ℝ) := by
    refine (sum_leverageScore_subset_le_of_le q hq hLV F).trans ?_
    exact_mod_cast hF
  have hsub_j : ∑ k ∈ F, leverageScore q hq L k ≤ (j : ℝ) := by
    calc
      ∑ k ∈ F, leverageScore q hq L k
          ≤ ∑ k : Fin n, leverageScore q hq L k :=
            Finset.sum_le_univ_sum_of_nonneg fun k => leverageScore_nonneg q hq L k
      _ = (Module.finrank ℝ L : ℝ) := sum_leverageScore q hq L
      _ ≤ (j : ℝ) := by exact_mod_cast hL
  have hmin : ∑ k ∈ F, leverageScore q hq L k ≤ (min ρ j : ℝ) :=
    le_min hsub_ρ hsub_j
  linarith

/-- **Cauchy–Schwarz + Lemma R+ square-root cost bound:**
`∑_{k ∈ F} √(q_k * h_k) ≤ √(2 * |F| * min ρ j)`. -/
theorem sum_sqrt_cost_le {n : ℕ} (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    {L V : Submodule ℝ (Fin n → ℝ)} (hLV : L ≤ V) {j ρ : ℕ}
    (hL : Module.finrank ℝ L ≤ j)
    (F : Finset (Fin n)) (hF : Module.finrank ℝ (V.map (restrictToF F)) ≤ ρ) :
    ∑ k ∈ F, Real.sqrt (q k * leverageScore q hq L k) ≤
      Real.sqrt (2 * (F.card : ℝ) * (min ρ j : ℝ)) := by
  have hc_nonneg : ∀ k : Fin n, 0 ≤ q k * leverageScore q hq L k :=
    fun k => mul_nonneg (hq k).le (leverageScore_nonneg q hq L k)
  have hcs := sq_sum_le_card_mul_sum_sq F (fun k => Real.sqrt (q k * leverageScore q hq L k))
  have hsq_eq :
      ∑ k ∈ F, (Real.sqrt (q k * leverageScore q hq L k)) ^ 2 =
        ∑ k ∈ F, q k * leverageScore q hq L k :=
    Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hc_nonneg k)
  rw [hsq_eq] at hcs
  have hcost := sum_cost_subset_le q hq hq2 hLV hL F hF
  have hsq_le :
      (∑ k ∈ F, Real.sqrt (q k * leverageScore q hq L k)) ^ 2 ≤
        2 * (F.card : ℝ) * (min ρ j : ℝ) := by
    have hmul : (F.card : ℝ) * ∑ k ∈ F, q k * leverageScore q hq L k ≤
        (F.card : ℝ) * (2 * (min ρ j : ℝ)) :=
      mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg F.card)
    linarith
  exact Real.le_sqrt_of_sq_le hsq_le

/-- **Independence-polytope margin bound (connecting `leverageScore` to `Budget.WithinBudget`):**
If `Budget.WithinBudget g R_δ F.card ρ (min ρ j)` holds (with `0 ≤ R_δ`), then the margin vector
`m_k = 2g + 2 R_δ √(q_k * h_k)` satisfies `∑_{k ∈ F} m_k ≤ ρ`. -/
theorem margin_sum_le_of_withinBudget {n : ℕ} (q : Fin n → ℝ)
    (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    {L V : Submodule ℝ (Fin n → ℝ)} (hLV : L ≤ V) {j ρ : ℕ}
    (hL : Module.finrank ℝ L ≤ j)
    (F : Finset (Fin n)) (hF : Module.finrank ℝ (V.map (restrictToF F)) ≤ ρ)
    {g R_δ : ℝ} (hR : 0 ≤ R_δ)
    (hbud : Budget.WithinBudget g R_δ F.card ρ (min ρ j)) :
    ∑ k ∈ F, (2 * g + 2 * R_δ * Real.sqrt (q k * leverageScore q hq L k)) ≤ (ρ : ℝ) := by
  unfold Budget.WithinBudget at hbud
  rw [Nat.cast_min] at hbud
  have hsqrt := sum_sqrt_cost_le q hq hq2 hLV hL F hF
  have hsum_eq :
      ∑ k ∈ F, (2 * g + 2 * R_δ * Real.sqrt (q k * leverageScore q hq L k)) =
        2 * g * (F.card : ℝ) +
          2 * R_δ * ∑ k ∈ F, Real.sqrt (q k * leverageScore q hq L k) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hsum_eq]
  have hmul :
      2 * R_δ * ∑ k ∈ F, Real.sqrt (q k * leverageScore q hq L k) ≤
        2 * R_δ * Real.sqrt (2 * (F.card : ℝ) * (min ρ j : ℝ)) :=
    mul_le_mul_of_nonneg_left hsqrt (by linarith)
  linarith

/-- Full Theorem G(T1) margin vector on `Fin n`: `1` on the coloop set `S`, and
`2g + 2 R_δ √(q_k * h_k)` off `S`. -/
noncomputable def flagMargin {n : ℕ} (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) (S : Finset (Fin n)) (g R_δ : ℝ) (k : Fin n) : ℝ :=
  if k ∈ S then 1 else 2 * g + 2 * R_δ * Real.sqrt (q k * leverageScore q hq L k)

theorem flagMargin_nonneg {n : ℕ} (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (L : Submodule ℝ (Fin n → ℝ)) (S : Finset (Fin n))
    {g R_δ : ℝ} (hg : 0 ≤ g) (hR : 0 ≤ R_δ) (k : Fin n) :
    0 ≤ flagMargin q hq L S g R_δ k := by
  unfold flagMargin
  split_ifs
  · norm_num
  · positivity

/-- For any subset `E : Finset (Fin n)`, splitting `E` into `E ∩ S` (coloops) and `E \ S` shows
that `∑_{k ∈ E} flagMargin k ≤ |E ∩ S| + ρ` whenever `E \ S` has rank `≤ ρ` and satisfies
`WithinBudget`. -/
theorem margin_with_coloops_sum_le {n : ℕ} (q : Fin n → ℝ)
    (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    {L V : Submodule ℝ (Fin n → ℝ)} (hLV : L ≤ V) {j ρ : ℕ}
    (hL : Module.finrank ℝ L ≤ j)
    (S E : Finset (Fin n))
    (hES : Module.finrank ℝ (V.map (restrictToF (E \ S))) ≤ ρ)
    {g R_δ : ℝ} (hR : 0 ≤ R_δ)
    (hbud : Budget.WithinBudget g R_δ (E \ S).card ρ (min ρ j)) :
    ∑ k ∈ E, flagMargin q hq L S g R_δ k ≤ (((E ∩ S).card + ρ : ℕ) : ℝ) := by
  have hsplit :
      ∑ k ∈ E, flagMargin q hq L S g R_δ k =
        (∑ k ∈ E ∩ S, flagMargin q hq L S g R_δ k) +
          ∑ k ∈ E \ S, flagMargin q hq L S g R_δ k := by
    have hcov : (E ∩ S) ∪ (E \ S) = E := by
      ext k
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hdisj : Disjoint (E ∩ S) (E \ S) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact (Finset.mem_sdiff.mp hk2).2 (Finset.mem_inter.mp hk1).2
    rw [← Finset.sum_union hdisj, hcov]
  have hon : ∑ k ∈ E ∩ S, flagMargin q hq L S g R_δ k = ((E ∩ S).card : ℝ) := by
    have hcongr : ∀ k ∈ E ∩ S, flagMargin q hq L S g R_δ k = 1 := by
      intro k hk
      unfold flagMargin
      simp [(Finset.mem_inter.mp hk).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hoff_eq :
      ∑ k ∈ E \ S, flagMargin q hq L S g R_δ k =
        ∑ k ∈ E \ S, (2 * g + 2 * R_δ * Real.sqrt (q k * leverageScore q hq L k)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    unfold flagMargin
    simp [(Finset.mem_sdiff.mp hk).2]
  have hoff := margin_sum_le_of_withinBudget q hq hq2 hLV hL (E \ S) hES hR hbud
  rw [hsplit, hon, hoff_eq, Nat.cast_add]
  linarith

/-! ### 3. Rounding-to-witness step of Theorem G -/

/-- `dist1 (x - z) = dist1 x` for every integer `z`. -/
theorem dist1_sub_int (x : ℝ) (z : ℤ) : dist1 (x - z) = dist1 x := by
  have h : x - (z : ℝ) = x + ((-z : ℤ) : ℝ) := by push_cast; ring
  rw [h, dist1_add_int]

/-- Triangle inequality for `dist1`: `dist1 a - |a - b| ≤ dist1 b`. -/
theorem dist1_sub_le (a b : ℝ) : dist1 a - |a - b| ≤ dist1 b := by
  have h1 : dist1 a ≤ |a - (round b : ℝ)| := dist1_le_abs_sub_int a (round b)
  have h2 : |a - (round b : ℝ)| ≤ |a - b| + |b - (round b : ℝ)| := by
    have heq : a - (round b : ℝ) = (a - b) + (b - (round b : ℝ)) := by ring
    rw [heq]
    exact abs_add_le (a - b) (b - (round b : ℝ))
  unfold dist1 at h1 ⊢
  linarith

/-- Equivalent additive form of the `dist1` triangle inequality. -/
theorem dist1_le_add_abs_sub (a b : ℝ) : dist1 a ≤ dist1 b + |a - b| := by
  linarith [dist1_sub_le a b]

/-- Pointwise rounding-to-witness core of **Theorem G (T1)**: given a single torus point `θ ∈ V`
and an integer vector `z : Fin n → ℤ` with `θ - z ∈ V` and residual norm `≤ R²` (`0 ≤ R ≤ R_δ`),
the projection time `τ*` is a Lonely Runner witness for `v`, contradicting `IsCounterexample v`. -/
theorem theorem_G_T1_at_point {n : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun k => (v k : ℝ)) ∈ V)
    (S : Finset (Fin n))
    {R R_δ : ℝ} (hR0 : 0 ≤ R) (hRR : R ≤ R_δ)
    (θ : Fin n → ℝ)
    (hθ_off : ∀ k ∉ S,
      1 / ((n : ℝ) + 1) +
        R_δ * Real.sqrt (q k * leverageScore q hq (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) k) ≤
          dist1 (θ k))
    (hθ_on : ∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k))
    (hS : S.Nonempty → Real.sqrt 2 * R_δ ≤ 1 / 2 - 1 / ((n : ℝ) + 1))
    (z : Fin n → ℤ)
    (hyV : (θ - fun k => (z k : ℝ)) ∈ V)
    (hnorm : wNormSq q (wProjOff q (fun k => (v k : ℝ)) (θ - fun k => (z k : ℝ))) ≤ R ^ 2) :
    False := by
  set vR : Fin n → ℝ := fun k => (v k : ℝ)
  set y : Fin n → ℝ := θ - fun k => (z k : ℝ)
  set L : Submodule ℝ (Fin n → ℝ) := V ⊓ wOrthogonal q vR
  set τ : ℝ := wInner q y vR / wNormSq q vR
  set g : ℝ := 1 / ((n : ℝ) + 1)
  have hRδ0 : 0 ≤ R_δ := le_trans hR0 hRR
  have hsqrt_norm : Real.sqrt (wNormSq q (wProjOff q vR y)) ≤ R_δ := by
    calc
      Real.sqrt (wNormSq q (wProjOff q vR y))
          ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hnorm
      _ = R := Real.sqrt_sq hR0
      _ ≤ R_δ := hRR
  apply hv.2
  refine ⟨τ, fun k => ?_⟩
  have hproj_k : wProjOff q vR y k = y k - τ * vR k := rfl
  have hcoord := coord_rounding_bound_projOff q hq V hvV hyV k
  rw [hproj_k] at hcoord
  have herr : |y k - τ * vR k| ≤ R_δ * Real.sqrt (q k * leverageScore q hq L k) :=
    hcoord.trans (mul_le_mul_of_nonneg_right hsqrt_norm (Real.sqrt_nonneg _))
  have hdist_y : dist1 (y k) = dist1 (θ k) := dist1_sub_int (θ k) (z k)
  have htri : dist1 (θ k) - |y k - τ * vR k| ≤ dist1 (τ * vR k) := by
    rw [← hdist_y]
    exact dist1_sub_le (y k) (τ * vR k)
  by_cases hk : k ∈ S
  · have hSne : S.Nonempty := ⟨k, hk⟩
    have hS_bound := hS hSne
    have hqh_le_two : q k * leverageScore q hq L k ≤ 2 := by
      calc
        q k * leverageScore q hq L k
            ≤ q k * 1 := mul_le_mul_of_nonneg_left (leverageScore_le_one q hq L k) (hq k).le
        _ = q k := mul_one _
        _ ≤ 2 := hq2 k
    have hsqrt_le : Real.sqrt (q k * leverageScore q hq L k) ≤ Real.sqrt 2 :=
      Real.sqrt_le_sqrt hqh_le_two
    have herr_S : |y k - τ * vR k| ≤ 1 / 2 - g := by
      calc
        |y k - τ * vR k|
            ≤ R_δ * Real.sqrt (q k * leverageScore q hq L k) := herr
        _ ≤ R_δ * Real.sqrt 2 := mul_le_mul_of_nonneg_left hsqrt_le hRδ0
        _ = Real.sqrt 2 * R_δ := mul_comm _ _
        _ ≤ 1 / 2 - g := hS_bound
    have hon := hθ_on k hk
    linarith
  · have hoff := hθ_off k hk
    linarith

/-- **Theorem G (T1):** If `v` is a counterexample, `V` contains `(v k : ℝ)`, Lemma W+ supplies a
torus margin point `θ ∈ V` with margins `g + R_δ √(q_k h_k)` off `S` and `1/2` on `S`, and
nearest-plane lattice approximation holds on `V` with radius `R ≤ R_δ` (`0 ≤ R`), then `False`. -/
theorem theorem_G_T1 {n : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun k => (v k : ℝ)) ∈ V)
    (S : Finset (Fin n))
    {R R_δ : ℝ} (hR0 : 0 ≤ R) (hRR : R ≤ R_δ)
    (hmargin : ∃ θ ∈ V,
      (∀ k ∉ S,
        1 / ((n : ℝ) + 1) +
          R_δ * Real.sqrt (q k * leverageScore q hq (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) k) ≤
            dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k)))
    (hS : S.Nonempty → Real.sqrt 2 * R_δ ≤ 1 / 2 - 1 / ((n : ℝ) + 1))
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun k => (z k : ℝ)) ∈ V ∧
      wNormSq q (wProjOff q (fun k => (v k : ℝ)) (θ - fun k => (z k : ℝ))) ≤ R ^ 2) :
    False := by
  rcases hmargin with ⟨θ, hθV, hθ_off, hθ_on⟩
  rcases hround θ hθV with ⟨z, hyV, hnorm⟩
  exact theorem_G_T1_at_point hv q hq hq2 V hvV S hR0 hRR θ hθ_off hθ_on hS z hyV hnorm

/-- Contrapositive radius lower bound from **Theorem G (T1)**: under nearest-plane rounding at
radius `R ≥ 0` and Lemma W+ at `R_δ`, necessarily `R_δ < R`. -/
theorem theorem_G_T1_lt_R {n : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun k => (v k : ℝ)) ∈ V)
    (S : Finset (Fin n))
    {R R_δ : ℝ} (hR0 : 0 ≤ R)
    (hmargin : ∃ θ ∈ V,
      (∀ k ∉ S,
        1 / ((n : ℝ) + 1) +
          R_δ * Real.sqrt (q k * leverageScore q hq (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) k) ≤
            dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k)))
    (hS : S.Nonempty → Real.sqrt 2 * R_δ ≤ 1 / 2 - 1 / ((n : ℝ) + 1))
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun k => (z k : ℝ)) ∈ V ∧
      wNormSq q (wProjOff q (fun k => (v k : ℝ)) (θ - fun k => (z k : ℝ))) ≤ R ^ 2) :
    R_δ < R := by
  by_contra hle
  exact theorem_G_T1 hv q hq hq2 V hvV S hR0 (not_lt.mp hle) hmargin hS hround

/-- Contrapositive Gram–Schmidt sum bound from **Theorem G (T1)** (`tSum = 4 * R ^ 2`):
when `1 / (n + 1) ≤ δ` and `tSum = 4 * R ^ 2` (`0 ≤ R`), `4 * (δ - 1 / (n + 1)) ^ 2 < tSum`. -/
theorem theorem_G_T1_four_sq_lt {n : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun k => (v k : ℝ)) ∈ V)
    (S : Finset (Fin n))
    {R δ tSum : ℝ} (hR0 : 0 ≤ R) (hgδ : 1 / ((n : ℝ) + 1) ≤ δ) (htSum : tSum = 4 * R ^ 2)
    (hmargin : ∃ θ ∈ V,
      (∀ k ∉ S,
        1 / ((n : ℝ) + 1) +
          (δ - 1 / ((n : ℝ) + 1)) *
            Real.sqrt (q k * leverageScore q hq (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) k) ≤
            dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k)))
    (hS : S.Nonempty →
      Real.sqrt 2 * (δ - 1 / ((n : ℝ) + 1)) ≤ 1 / 2 - 1 / ((n : ℝ) + 1))
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun k => (z k : ℝ)) ∈ V ∧
      wNormSq q (wProjOff q (fun k => (v k : ℝ)) (θ - fun k => (z k : ℝ))) ≤ R ^ 2) :
    4 * (δ - 1 / ((n : ℝ) + 1)) ^ 2 < tSum := by
  have hlt : δ - 1 / ((n : ℝ) + 1) < R :=
    theorem_G_T1_lt_R hv q hq hq2 V hvV S hR0 hmargin hS hround
  have hnonneg : 0 ≤ δ - 1 / ((n : ℝ) + 1) := sub_nonneg.mpr hgδ
  have hsq : (δ - 1 / ((n : ℝ) + 1)) ^ 2 < R ^ 2 :=
    pow_lt_pow_left₀ hlt hnonneg (by decide)
  linarith

/-- Direct `tSum` form (`tSum = t_1 + ⋯ + t_j`, rounding bound `wNormSq ≤ tSum / 4`):
if `0 ≤ tSum` and `1 / (n + 1) ≤ δ`, then `4 * (δ - 1 / (n + 1)) ^ 2 < tSum`. -/
theorem theorem_G_T1_tSum_gt {n : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun k => (v k : ℝ)) ∈ V)
    (S : Finset (Fin n))
    {δ tSum : ℝ} (htSum0 : 0 ≤ tSum) (hgδ : 1 / ((n : ℝ) + 1) ≤ δ)
    (hmargin : ∃ θ ∈ V,
      (∀ k ∉ S,
        1 / ((n : ℝ) + 1) +
          (δ - 1 / ((n : ℝ) + 1)) *
            Real.sqrt (q k * leverageScore q hq (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) k) ≤
            dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k)))
    (hS : S.Nonempty →
      Real.sqrt 2 * (δ - 1 / ((n : ℝ) + 1)) ≤ 1 / 2 - 1 / ((n : ℝ) + 1))
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun k => (z k : ℝ)) ∈ V ∧
      wNormSq q (wProjOff q (fun k => (v k : ℝ)) (θ - fun k => (z k : ℝ))) ≤ tSum / 4) :
    4 * (δ - 1 / ((n : ℝ) + 1)) ^ 2 < tSum := by
  set R : ℝ := Real.sqrt tSum / 2
  have hR0 : 0 ≤ R := div_nonneg (Real.sqrt_nonneg tSum) (by norm_num)
  have hRsq : R ^ 2 = tSum / 4 := by
    change (Real.sqrt tSum / 2) ^ 2 = tSum / 4
    rw [div_pow, Real.sq_sqrt htSum0]
    norm_num
  have htSum_eq : tSum = 4 * R ^ 2 := by linarith
  refine theorem_G_T1_four_sq_lt hv q hq hq2 V hvV S hR0 hgδ htSum_eq hmargin hS ?_
  intro θ hθ
  rcases hround θ hθ with ⟨z, hzV, hznorm⟩
  exact ⟨z, hzV, by rwa [hRsq]⟩

/-- **Theorem G (T3w)** — parallel-class contraction variant: if `θ ∈ V` has margin `≥ ML` on `C`
(with `√2 * R_δ ≤ ML - g`), margin `≥ 1/2` on `S` (with `√2 * R_δ ≤ 1/2 - g` when `S.Nonempty`),
and margin `≥ g + R_δ √(q_k h_k)` outside `C ∪ S`, then nearest-plane rounding at `R ≤ R_δ`
contradicts `IsCounterexample v`. -/
theorem theorem_G_T3w {n : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun k => (v k : ℝ)) ∈ V)
    (S C : Finset (Fin n))
    {R R_δ ML : ℝ} (hR0 : 0 ≤ R) (hRR : R ≤ R_δ)
    (hmargin : ∃ θ ∈ V,
      (∀ k, k ∉ S → k ∉ C →
        1 / ((n : ℝ) + 1) +
          R_δ * Real.sqrt (q k * leverageScore q hq (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) k) ≤
            dist1 (θ k)) ∧
      (∀ k ∈ C, ML ≤ dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k)))
    (hC : C.Nonempty → Real.sqrt 2 * R_δ ≤ ML - 1 / ((n : ℝ) + 1))
    (hS : S.Nonempty → Real.sqrt 2 * R_δ ≤ 1 / 2 - 1 / ((n : ℝ) + 1))
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun k => (z k : ℝ)) ∈ V ∧
      wNormSq q (wProjOff q (fun k => (v k : ℝ)) (θ - fun k => (z k : ℝ))) ≤ R ^ 2) :
    False := by
  rcases hmargin with ⟨θ, hθV, hθ_out, hθ_C, hθ_S⟩
  refine theorem_G_T1 hv q hq hq2 V hvV S hR0 hRR ⟨θ, hθV, ?_, hθ_S⟩ hS hround
  intro k hkS
  by_cases hkC : k ∈ C
  · set L := V ⊓ wOrthogonal q (fun i => (v i : ℝ))
    have hRδ0 : 0 ≤ R_δ := le_trans hR0 hRR
    have hqh_le_two : q k * leverageScore q hq L k ≤ 2 := by
      calc
        q k * leverageScore q hq L k
            ≤ q k * 1 := mul_le_mul_of_nonneg_left (leverageScore_le_one q hq L k) (hq k).le
        _ = q k := mul_one _
        _ ≤ 2 := hq2 k
    have hsqrt_le : Real.sqrt (q k * leverageScore q hq L k) ≤ Real.sqrt 2 :=
      Real.sqrt_le_sqrt hqh_le_two
    have h1 : R_δ * Real.sqrt (q k * leverageScore q hq L k) ≤ ML - 1 / ((n : ℝ) + 1) := by
      calc
        R_δ * Real.sqrt (q k * leverageScore q hq L k)
            ≤ R_δ * Real.sqrt 2 := mul_le_mul_of_nonneg_left hsqrt_le hRδ0
        _ = Real.sqrt 2 * R_δ := mul_comm _ _
        _ ≤ ML - 1 / ((n : ℝ) + 1) := hC ⟨k, hkC⟩
    have h2 := hθ_C k hkC
    linarith
  · exact hθ_out k hkS hkC

/-! ### 4. Lemma X(X2): parallel-class shape inequality -/

/-- Part 1 of **Lemma X(X2)**: for normalized speeds `u : Fin n → ℝ` in `(0, 1]`, subset
`C : Finset (Fin n)`, `e = n - C.card`, `X = ∑_{k ∈ C} u_k² / q_k`, `Y = ∑_{k ∈ Cᶜ} u_k² / q_k`,
and `ρ_C = X / (X + Y) ∈ (0, 1)`, we have `∑_{k ∈ C} u_k² ≤ e * ρ_C / (1 - ρ_C)`. -/
theorem lemma_X2_sum_sq_le {n : ℕ} (u : Fin n → ℝ) (hu : ∀ k, 0 < u k ∧ u k ≤ 1)
    (C : Finset (Fin n))
    {e : ℕ} (he : e = n - C.card)
    {X Y ρ_C : ℝ}
    (hX : X = ∑ k ∈ C, (u k) ^ 2 / speedWeight (u k))
    (hY : Y = ∑ k ∈ Cᶜ, (u k) ^ 2 / speedWeight (u k))
    (hρ_eq : ρ_C = X / (X + Y))
    (hρ : 0 < ρ_C ∧ ρ_C < 1) :
    ∑ k ∈ C, (u k) ^ 2 ≤ (e : ℝ) * ρ_C / (1 - ρ_C) := by
  have hterm_nonneg : ∀ k : Fin n, 0 ≤ (u k) ^ 2 / speedWeight (u k) :=
    fun k => div_nonneg (sq_nonneg (u k)) (speedWeight_pos (hu k).1 (hu k).2).le
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact Finset.sum_nonneg fun k _ => hterm_nonneg k
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact Finset.sum_nonneg fun k _ => hterm_nonneg k
  have hXY_pos : 0 < X + Y := by
    by_contra hle
    push Not at hle
    have hX_eq0 : X = 0 := le_antisymm (by linarith) hX0
    rw [hX_eq0, zero_div] at hρ_eq
    linarith [hρ.1]
  have hrel : X * (1 - ρ_C) = Y * ρ_C := by
    rw [hρ_eq]
    field_simp [hXY_pos.ne']
    ring
  have hY_le : 2 * Y ≤ (e : ℝ) := by
    have hcard_compl : Cᶜ.card = e := by
      rw [Finset.card_compl, Fintype.card_fin, he]
    have hsum : Y ≤ ∑ _k ∈ Cᶜ, (1 / 2 : ℝ) := by
      rw [hY]
      exact Finset.sum_le_sum fun k _ => sq_div_speedWeight_le_half (hu k).1.le (hu k).2
    rw [Finset.sum_const, nsmul_eq_mul, hcard_compl] at hsum
    linarith
  have hsum_le_2X : ∑ k ∈ C, (u k) ^ 2 ≤ 2 * X := by
    rw [hX, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => sq_le_two_mul_sq_div_speedWeight (hu k).1.le (hu k).2
  have h1_sub_pos : 0 < 1 - ρ_C := sub_pos.mpr hρ.2
  rw [le_div_iff₀ h1_sub_pos]
  calc
    (∑ k ∈ C, (u k) ^ 2) * (1 - ρ_C)
        ≤ (2 * X) * (1 - ρ_C) := mul_le_mul_of_nonneg_right hsum_le_2X h1_sub_pos.le
    _ = 2 * (X * (1 - ρ_C)) := by ring
    _ = (2 * Y) * ρ_C := by rw [hrel]; ring
    _ ≤ (e : ℝ) * ρ_C := mul_le_mul_of_nonneg_right hY_le hρ.1.le

/-- **Lemma X(X2) — Parallel-class shape inequality (`lemma_X2_shape`):**
For normalized speeds `u : Fin n → ℝ` with `0 < u_k ≤ 1`, nonempty `C : Finset (Fin n)`
(`0 < C.card`), `e = n - C.card`, `X = ∑_{k ∈ C} u_k² / speedWeight u_k`,
`Y = ∑_{k ∈ Cᶜ} u_k² / speedWeight u_k`, and `ρ_C = X / (X + Y)` with `0 < ρ_C < 1`:
1. `∑ k ∈ C, (u k) ^ 2 ≤ e * ρ_C / (1 - ρ_C)`
2. `∏ k : Fin n, (u k) ^ 2 ≤ (e * ρ_C / (C.card * (1 - ρ_C))) ^ C.card`. -/
theorem lemma_X2_shape {n : ℕ} (u : Fin n → ℝ) (hu : ∀ k, 0 < u k ∧ u k ≤ 1)
    (C : Finset (Fin n)) (hC : 0 < C.card)
    {e : ℕ} (he : e = n - C.card)
    {X Y ρ_C : ℝ}
    (hX : X = ∑ k ∈ C, (u k) ^ 2 / speedWeight (u k))
    (hY : Y = ∑ k ∈ Cᶜ, (u k) ^ 2 / speedWeight (u k))
    (hρ_eq : ρ_C = X / (X + Y))
    (hρ : 0 < ρ_C ∧ ρ_C < 1) :
    (∑ k ∈ C, (u k) ^ 2 ≤ (e : ℝ) * ρ_C / (1 - ρ_C)) ∧
      (∏ k : Fin n, (u k) ^ 2 ≤ ((e : ℝ) * ρ_C / ((C.card : ℝ) * (1 - ρ_C))) ^ C.card) := by
  have hpart1 := lemma_X2_sum_sq_le u hu C he hX hY hρ_eq hρ
  refine ⟨hpart1, ?_⟩
  have hsplit : (∏ k ∈ Cᶜ, (u k) ^ 2) * (∏ k ∈ C, (u k) ^ 2) = ∏ k : Fin n, (u k) ^ 2 :=
    Finset.prod_compl_mul_prod C (fun k => (u k) ^ 2)
  have hcompl_le_one : ∏ k ∈ Cᶜ, (u k) ^ 2 ≤ 1 := by
    calc
      ∏ k ∈ Cᶜ, (u k) ^ 2 ≤ ∏ _k ∈ Cᶜ, (1 : ℝ) := by
        gcongr with k _
        exact pow_le_one₀ (hu k).1.le (hu k).2
      _ = 1 := Finset.prod_const_one
  have hprod_C_nonneg : 0 ≤ ∏ k ∈ C, (u k) ^ 2 :=
    Finset.prod_nonneg fun k _ => sq_nonneg (u k)
  have hprod_le_C : ∏ k : Fin n, (u k) ^ 2 ≤ ∏ k ∈ C, (u k) ^ 2 := by
    rw [← hsplit]
    calc
      (∏ k ∈ Cᶜ, (u k) ^ 2) * (∏ k ∈ C, (u k) ^ 2)
          ≤ 1 * (∏ k ∈ C, (u k) ^ 2) :=
            mul_le_mul_of_nonneg_right hcompl_le_one hprod_C_nonneg
      _ = ∏ k ∈ C, (u k) ^ 2 := one_mul _
  have hC_ne : C.Nonempty := Finset.card_pos.mp hC
  have hamgm := prod_le_avg_pow C hC_ne (fun k => (u k) ^ 2) (fun k _ => sq_nonneg (u k))
  have hcard_pos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hC
  have havg_nonneg : 0 ≤ (∑ k ∈ C, (u k) ^ 2) / (C.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg (u k)) hcard_pos.le
  have havg_le :
      (∑ k ∈ C, (u k) ^ 2) / (C.card : ℝ) ≤
        (e : ℝ) * ρ_C / ((C.card : ℝ) * (1 - ρ_C)) := by
    calc
      (∑ k ∈ C, (u k) ^ 2) / (C.card : ℝ)
          ≤ ((e : ℝ) * ρ_C / (1 - ρ_C)) / (C.card : ℝ) :=
            div_le_div_of_nonneg_right hpart1 hcard_pos.le
      _ = (e : ℝ) * ρ_C / ((C.card : ℝ) * (1 - ρ_C)) := by
            rw [div_div, mul_comm (1 - ρ_C) (C.card : ℝ)]
  exact hprod_le_C.trans (hamgm.trans (pow_le_pow_left₀ havg_nonneg havg_le C.card))

/-- Weight share `ρ_C = (∑_{k ∈ C} u_k² / q_k) / (∑_k u_k² / q_k)` of a parallel class `C`. -/
noncomputable def classWeightShare {n : ℕ} (u : Fin n → ℝ) (C : Finset (Fin n)) : ℝ :=
  (∑ k ∈ C, (u k) ^ 2 / speedWeight (u k)) / ∑ k : Fin n, (u k) ^ 2 / speedWeight (u k)

/-- If both `C` and `Cᶜ` are nonempty and `0 < u_k ≤ 1`, then `0 < classWeightShare u C < 1`
holds automatically. -/
theorem classWeightShare_bounds {n : ℕ} (u : Fin n → ℝ) (hu : ∀ k, 0 < u k ∧ u k ≤ 1)
    (C : Finset (Fin n)) (hC : C.Nonempty) (hCc : Cᶜ.Nonempty) :
    0 < classWeightShare u C ∧ classWeightShare u C < 1 := by
  have hterm_pos : ∀ k : Fin n, 0 < (u k) ^ 2 / speedWeight (u k) :=
    fun k => div_pos (sq_pos_of_pos (hu k).1) (speedWeight_pos (hu k).1 (hu k).2)
  have hX_pos : 0 < ∑ k ∈ C, (u k) ^ 2 / speedWeight (u k) :=
    Finset.sum_pos (fun k _ => hterm_pos k) hC
  have hY_pos : 0 < ∑ k ∈ Cᶜ, (u k) ^ 2 / speedWeight (u k) :=
    Finset.sum_pos (fun k _ => hterm_pos k) hCc
  have htot :
      ∑ k : Fin n, (u k) ^ 2 / speedWeight (u k) =
        (∑ k ∈ C, (u k) ^ 2 / speedWeight (u k)) +
          ∑ k ∈ Cᶜ, (u k) ^ 2 / speedWeight (u k) := by
    rw [add_comm, Finset.sum_compl_add_sum C]
  unfold classWeightShare
  rw [htot]
  refine ⟨div_pos hX_pos (by linarith), ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

/-- Logarithmic bridge from **Lemma X(X2)** to `hprod`: for positive natural speeds `v : Fin n → ℕ`
bounded by `M` (`∀ k, (v k : ℝ) ≤ M`, `0 < M`), with `u_k = v_k / M`, nonempty `C` and `Cᶜ`:
`log (∏ k, v_k) ≤ n * log M + (C.card / 2) * log ((n - C.card) * ρ_C / (C.card * (1 - ρ_C)))`. -/
theorem lemma_X2_log_prod_le {n : ℕ} (v : Fin n → ℕ) (hv : ∀ k, 0 < v k)
    {M : ℝ} (hM : ∀ k, (v k : ℝ) ≤ M)
    (C : Finset (Fin n)) (hC : 0 < C.card) (hCc : Cᶜ.Nonempty) :
    let u : Fin n → ℝ := fun k => (v k : ℝ) / M
    let ρ_C : ℝ := classWeightShare u C
    Real.log (∏ k : Fin n, (v k : ℝ)) ≤
      (n : ℝ) * Real.log M +
        ((C.card : ℝ) / 2) *
          Real.log (((n - C.card : ℕ) : ℝ) * ρ_C / ((C.card : ℝ) * (1 - ρ_C))) := by
  intro u ρ_C
  rcases Finset.card_pos.mp hC with ⟨k0, hk0⟩
  have hv0_pos : (0 : ℝ) < (v k0 : ℝ) := Nat.cast_pos.mpr (hv k0)
  have hM_pos : 0 < M := lt_of_lt_of_le hv0_pos (hM k0)
  have hu : ∀ k : Fin n, 0 < u k ∧ u k ≤ 1 := by
    intro k
    refine ⟨div_pos (Nat.cast_pos.mpr (hv k)) hM_pos, (div_le_one hM_pos).mpr (hM k)⟩
  have hρ_bounds : 0 < ρ_C ∧ ρ_C < 1 :=
    classWeightShare_bounds u hu C ⟨k0, hk0⟩ hCc
  have htot :
      ∑ k : Fin n, (u k) ^ 2 / speedWeight (u k) =
        (∑ k ∈ C, (u k) ^ 2 / speedWeight (u k)) +
          ∑ k ∈ Cᶜ, (u k) ^ 2 / speedWeight (u k) := by
    rw [add_comm, Finset.sum_compl_add_sum C]
  have hρ_eq :
      ρ_C =
        (∑ k ∈ C, (u k) ^ 2 / speedWeight (u k)) /
          ((∑ k ∈ C, (u k) ^ 2 / speedWeight (u k)) +
            ∑ k ∈ Cᶜ, (u k) ^ 2 / speedWeight (u k)) := by
    change classWeightShare u C = _
    unfold classWeightShare
    rw [htot]
  have hshape := (lemma_X2_shape u hu C hC rfl rfl rfl hρ_eq hρ_bounds).2
  have hprod_u_pos : 0 < ∏ k : Fin n, (u k) ^ 2 :=
    Finset.prod_pos fun k _ => sq_pos_of_pos (hu k).1
  have he_pos : (0 : ℝ) < ((n - C.card : ℕ) : ℝ) := by
    have hlt_card : C.card < n := by
      have hcompl_pos : 0 < Cᶜ.card := hCc.card_pos
      rw [Finset.card_compl, Fintype.card_fin] at hcompl_pos
      omega
    exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt_card)
  have hbase_pos :
      0 < ((n - C.card : ℕ) : ℝ) * ρ_C / ((C.card : ℝ) * (1 - ρ_C)) :=
    div_pos (mul_pos he_pos hρ_bounds.1)
      (mul_pos (Nat.cast_pos.mpr hC) (sub_pos.mpr hρ_bounds.2))
  have hlog_u := Real.log_le_log hprod_u_pos hshape
  rw [Real.log_pow] at hlog_u
  have hlog_lhs :
      Real.log (∏ k : Fin n, (u k) ^ 2) =
        2 * Real.log (∏ k : Fin n, (v k : ℝ)) - 2 * (n : ℝ) * Real.log M := by
    have hu_sq : (∏ k : Fin n, (u k) ^ 2) = (∏ k : Fin n, u k) ^ 2 :=
      Finset.prod_pow Finset.univ 2 u
    have hprod_u_eq : (∏ k : Fin n, u k) = (∏ k : Fin n, (v k : ℝ)) / M ^ n := by
      simp only [u, div_eq_mul_inv]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        inv_pow, ← div_eq_mul_inv]
    have hprod_v_pos : 0 < ∏ k : Fin n, (v k : ℝ) :=
      Finset.prod_pos fun k _ => Nat.cast_pos.mpr (hv k)
    rw [hu_sq, Real.log_pow, hprod_u_eq,
      Real.log_div hprod_v_pos.ne' (pow_pos hM_pos n).ne', Real.log_pow]
    push_cast
    ring
  rw [hlog_lhs] at hlog_u
  linarith

end LonelyRunner
