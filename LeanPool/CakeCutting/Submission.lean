/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CakeCutting.ThreeAgents
public import LeanPool.CakeCutting.SelfridgeConway
public import LeanPool.CakeCutting.DubinsSpanier
meta import LeanPoolLinters.Challenge

/-! # Challenges for the envy-free cake-cutting formalization -/

challenge_pair

open Cake Set

public theorem problem_three_agents_six :
    ∀ (P : Protocol 3), CorrectEF P → ∀ {A : Fin 3 → Set ℝ} {q : ℕ},
      Exec (fun _ => uniform) P A q → 6 ≤ q :=
  Cake.three_agents_six

public theorem problem_combined_lower_bound :
    ∀ {n : ℕ}, 3 ≤ n → ∀ (P : Protocol n), CorrectEF P →
      ∀ {A : Fin n → Set ℝ} {q : ℕ},
        Exec (fun _ => uniform) P A q → n * max (n / 2) 2 ≤ q :=
  Cake.combined_lower_bound

public theorem problem_selfridge_conway :
    ∀ (v : Fin 3 → Valuation), ∃ A : Allocation 3, EnvyFree v A :=
  Cake.selfridge_conway

public theorem problem_dubins_spanier :
    ∀ {n : ℕ}, 0 < n → ∀ (v : Fin n → Valuation), ∃ A : Allocation n, Proportional v A :=
  Cake.dubins_spanier
