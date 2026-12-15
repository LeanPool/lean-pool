/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Fekete.DeBruijnErdos
public import LeanPool.Fekete.Sharpness
public import LeanPool.Fekete.SupermultiplicativeCounterexample
public import LeanPool.Fekete.Window
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_tendsto_atBot_or_exists_tendsto :
    ∀ {μ : ℝ} {N : ℕ} {u : ℕ → ℝ},
      1 < μ →
        NearlySubadditive 0 μ N u →
          Filter.Tendsto (β := ℝ) (fun (n : ℕ) ↦ u n / (↑n : ℝ)) Filter.atTop Filter.atBot ∨
            ∃ (L : ℝ), Filter.Tendsto (fun (n : ℕ) ↦ u n / (↑n : ℝ)) Filter.atTop (nhds L) :=
  _root_.NearlySubadditive.tendsto_atBot_or_exists_tendsto

public theorem problem_tendsto_lim :
    ∀ {μ : ℝ} {N : ℕ} {u : ℕ → ℝ},
      1 < μ →
        NearlySubadditive 0 μ N u →
          BddBelow (α := ℝ) (Set.range fun (n : ℕ) ↦ u n / (↑n : ℝ)) →
            Filter.Tendsto (fun (n : ℕ) ↦ u n / (↑n : ℝ)) Filter.atTop
              (nhds (NearlySubadditive.lim N u)) :=
  _root_.NearlySubadditive.tendsto_lim

public theorem problem_tendsto_atBot_or_exists_tendsto_of_summable :
    ∀ {f u : ℕ → ℝ} {μ : ℝ} {N : ℕ},
      1 < μ →
        NearlySubadditive f μ N u →
          Monotone f →
            (Summable (α := ℝ) fun (n : ℕ) ↦ f n / HPow.hPow (α := ℝ) (↑n : ℝ) 2) →
              Filter.Tendsto (β := ℝ) (fun (n : ℕ) ↦ u n / (↑n : ℝ)) Filter.atTop Filter.atBot ∨
                ∃ (L : ℝ), Filter.Tendsto (fun (n : ℕ) ↦ u n / (↑n : ℝ)) Filter.atTop (nhds L) :=
  _root_.NearlySubadditive.tendsto_atBot_or_exists_tendsto_of_summable

public theorem problem_summable_div_sq_iff_forall_not_tendsto_atTop :
    ∀ {f : ℕ → ℝ},
      0 ≤ f →
        Monotone f →
          ((Summable (α := ℝ) fun (n : ℕ) ↦ f n / HPow.hPow (α := ℝ) (↑n : ℝ) 2) ↔
            ∀ (u : ℕ → ℝ),
              (∀ (m n : ℕ), u (m + n) ≤ u m + u n + f (m + n)) →
                ¬Filter.Tendsto (β := ℝ) (fun (n : ℕ) ↦ u n / (↑n : ℝ)) Filter.atTop
                  Filter.atTop) :=
  _root_.summable_div_sq_iff_forall_not_tendsto_atTop

public theorem problem_exists_nonneg_not_tendsto_rpow_inv :
    ∃ (u : ℕ → ℝ),
      (∀ (n : ℕ), 0 ≤ u n) ∧
        Supermultiplicative u ∧
          ¬∃ (L : ℝ),
              Filter.Tendsto (fun (n : ℕ) ↦ HPow.hPow (β := ℝ) (u n) (↑n : ℝ)⁻¹) Filter.atTop
                (nhds L) :=
  _root_.Supermultiplicative.exists_nonneg_not_tendsto_rpow_inv
