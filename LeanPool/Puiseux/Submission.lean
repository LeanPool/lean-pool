/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Puiseux.AlgClosed
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_isAlgClosure.{u_2} :
    ∀ (K : Type u_2) [Field K] [IsAlgClosed K] [CharZero K],
      IsAlgClosure.{u_2, u_2} (LaurentSeries K) (PuiseuxSeries K) :=
  _root_.PuiseuxSeries.isAlgClosure

public theorem problem_exists_root_mem_subfield.{u_1} :
    ∀ {K : Type u_1} [Field K] [IsAlgClosed K] [CharZero K] (n : ℕ+)
      {p : Polynomial (LaurentSeries K)},
      p.Monic →
        1 ≤ p.natDegree →
          ∃ (x : HahnSeries ℚ K),
            Membership.mem (γ := Subfield (HahnSeries ℚ K)) (PuiseuxSeries.subfield K) x ∧
              Polynomial.eval x (Polynomial.map (LaurentSeries.toHahn K n) p) = 0 :=
  _root_.PuiseuxSeries.exists_root_mem_subfield
