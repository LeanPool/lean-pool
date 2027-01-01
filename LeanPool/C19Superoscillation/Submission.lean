/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Superoscillation
meta import LeanPoolLinters.Challenge

/-! # C19Superoscillation challenge pair -/

challenge_pair

open Complex C19Wigner C19Talbot C19SpeedLimit Superoscillation
open scoped ComplexConjugate

/-- A uniform amplitude error bounds normalized detector intensity with
preparation cost retained. -/
public theorem problem_general_intensity_of_error :
    ∀ {a : ℝ}, 1 ≤ a → ∀ {L N : ℕ}, [NeZero L] →
    ∀ {h x η : ℝ} (n : ℕ) (j : Fin 2), η ≤ 1 →
    ‖generalObservation a L N h n j x - unitPhase (a * x)‖ ≤ η →
    (1-η)^2 / generalPower a N ≤ generalIntensity a L N h n j x ∧
    generalIntensity a L N h n j x ≤
      (1+η)^2 / generalPower a N :=
  Superoscillation.general_intensity_of_error
