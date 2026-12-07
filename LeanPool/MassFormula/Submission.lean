/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MassFormula.First
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_tsum_one_div_q_pow_c.{u_1} :
    ∀ (K : Type u_1) [Field K] [ValuativeRel K] [UniformSpace K]
      [IsUniformAddGroup K] [IsNonarchimedeanLocalField K] (n : ℕ),
      0 < n →
        Eq (α := ENNReal)
          (∑' (L : (↑(MassFormula.sigma K n) : Type u_1)),
            1 /
              HPow.hPow (α := ENNReal) (↑(MassFormula.q K) : ENNReal)
                (MassFormula.c (↑L : IntermediateField K (SeparableClosure K))))
          (↑n : ENNReal) :=
  _root_.MassFormula.tsum_one_div_q_pow_c
