/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.HilbertInvariantSubspace.Main
public import LeanPool.HilbertInvariantSubspace.Solution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_no_invariant_subspace :
    ∃ (T : HilbertInvariantSubspace.ℓ2 →L[ℂ] HilbertInvariantSubspace.ℓ2),
      ∀ (M : Submodule ℂ HilbertInvariantSubspace.ℓ2),
        IsClosed (↑M : Set HilbertInvariantSubspace.ℓ2) →
          (∀ x ∈ M,
              Membership.mem (α := HilbertInvariantSubspace.ℓ2) M
                ((T : HilbertInvariantSubspace.ℓ2 → HilbertInvariantSubspace.ℓ2) x :
                  HilbertInvariantSubspace.ℓ2)) →
            M = ⊥ ∨ M = ⊤ :=
  _root_.HilbertInvariantSubspace.exists_no_invariant_subspace

public theorem problem_not_ISP :
    ¬HilbertInvariantSubspace.Statement.ISP :=
  _root_.HilbertInvariantSubspace.not_ISP

public theorem problem_exists_on_separable_hilbert_space :
    ∃ (H : Type) (_x : NormedAddCommGroup H) (_x_1 : InnerProductSpace ℂ H) (_ :
      CompleteSpace H),
      TopologicalSpace.SeparableSpace H ∧
        ¬FiniteDimensional ℂ H ∧
          ∃ (T : H →L[ℂ] H),
            ∀ (M : Submodule ℂ H),
              IsClosed (↑M : Set H) →
                (∀ x_3 ∈ M, Membership.mem (α := H) M ((T : H → H) x_3 : H)) → M = ⊥ ∨ M = ⊤ :=
  _root_.HilbertInvariantSubspace.exists_on_separable_hilbert_space
