/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SpectralTheory.SpectralStoneSolution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_spectral_theorem_intrinsic.{u_1} :
    ∀ {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [CompleteSpace E] (A : E →ₗ.[ℂ] E),
      IsSelfAdjoint A →
        ∃ (E_pvm : PalomarSpectralStone.PVM E),
          E_pvm.Represents A ∧
            ∀ (F_pvm : PalomarSpectralStone.PVM E),
              F_pvm.Represents A →
                ∀ (S : Set ℝ), MeasurableSet S → E_pvm.proj S = F_pvm.proj S :=
  _root_.PalomarSpectralStone.spectral_theorem_intrinsic
