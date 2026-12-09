/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CencovPetz.CencovFinite
public import LeanPool.CencovPetz.MonotoneMetricContinuity
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open LeanPool.CencovPetz

public theorem problem_eq_smul_fisher :
    ∀ (G : MonotoneMetricFamily) {α : Type} [Fintype α]
      (p : Simplex α) (u v : tangentSpace (α := α)),
      G.g p u v = G.uniformScalar 2 (Nat.le_refl 2) * fisherBilin p u v :=
  _root_.LeanPool.CencovPetz.MonotoneMetricFamily.eq_smul_fisher

public theorem problem_continuous_g_apply.{u} :
    ∀ {α : Type u} [Fintype α] (G : LeanPool.CencovPetz.MonotoneMetricFamily.{u})
      (v w : ↥(LeanPool.CencovPetz.tangentSpace α)),
      Continuous (Y := ℝ) fun (p : LeanPool.CencovPetz.Simplex α) ↦
        (((G.g p :
                  ↥(LeanPool.CencovPetz.tangentSpace α) →
                    ↥(LeanPool.CencovPetz.tangentSpace α) →ₗ[ℝ] ℝ)
                v :
              ↥(LeanPool.CencovPetz.tangentSpace α) →ₗ[ℝ] ℝ) :
            ↥(LeanPool.CencovPetz.tangentSpace α) → ℝ)
          w :=
  _root_.LeanPool.CencovPetz.MonotoneMetricFamily.continuous_g_apply
