/-
Copyright (c) 2026 Lasse Rempe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lasse Rempe
-/
module

public import LeanPool.EremenkosConjecture.ComplexApproximation.HolomorphicLimit

/-! # Limits of successive entire approximations -/

@[expose] public section

open Set Filter
open scoped Topology

namespace EremenkosConjecture

/-- Entire maps with locally summable successive corrections converge locally uniformly
to an entire map. -/
theorem exists_entire_limit_of_locally_summable_corrections
    (F : ℕ → ℂ → ℂ) (hF : ∀ n, Differentiable ℂ (F n))
    (hlocal : ∀ z : ℂ, ∃ A ∈ 𝓝 z, ∃ ε : ℕ → ℝ, Summable ε ∧
      ∀ᶠ n : ℕ in atTop, ∀ w ∈ A, ‖F (n + 1) w - F n w‖ ≤ ε n) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ TendstoLocallyUniformly F f atTop :=
  ComplexApproximation.exists_entire_limit_of_eventually_holomorphic_corrections F
    (fun z => ⟨univ, isOpen_univ, mem_univ z,
      Eventually.of_forall fun n => (hF n).differentiableOn⟩) hlocal

end EremenkosConjecture
