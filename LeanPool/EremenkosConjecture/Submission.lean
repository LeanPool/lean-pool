/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.EremenkosConjecture
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_theorem_1_2 :
    ∀ (K : Set ℂ),
      IsCompact K →
        IsConnected K →
          IsConnected Kᶜ →
            ∃ (f : ℂ → ℂ),
              EremenkosConjecture.Palomar.IsTranscendentalEntire f ∧
                ∃ z ∈ EremenkosConjecture.Palomar.escapingSet f,
                  connectedComponentIn (EremenkosConjecture.Palomar.escapingSet f) z = K :=
  _root_.EremenkosConjecture.Palomar.theorem_1_2

public theorem problem_theorem_7_1 :
    have ray : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.im = 0};
    ∃ (f : ℂ → ℂ),
      EremenkosConjecture.Palomar.IsTranscendentalEntire f ∧
        ray ⊆ EremenkosConjecture.Palomar.juliaSet f ∧
          0 ∈ EremenkosConjecture.Palomar.escapingSet f ∧
            ray \ {0} ⊆ EremenkosConjecture.Palomar.bungeeSet f ∧
              connectedComponentIn
                    (EremenkosConjecture.Palomar.juliaSet f ∪
                        EremenkosConjecture.Palomar.escapingSet f ∪
                      EremenkosConjecture.Palomar.bungeeSet f)
                    0 =
                  ray ∧
                connectedComponentIn (EremenkosConjecture.Palomar.escapingSet f) 0 = {0} :=
  _root_.EremenkosConjecture.Palomar.theorem_7_1

public theorem problem_eremenko_conjecture_false :
    ∃ (f : ℂ → ℂ),
      EremenkosConjecture.Palomar.IsTranscendentalEntire f ∧
        ∃ z ∈ EremenkosConjecture.Palomar.escapingSet f,
          ∃ R > 0,
            ∀ w ∈ connectedComponentIn (EremenkosConjecture.Palomar.escapingSet f) z,
              ‖w‖ ≤ R :=
  _root_.EremenkosConjecture.Palomar.eremenko_conjecture_false
