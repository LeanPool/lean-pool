/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.SecantChordality.Main
meta import LeanPoolLinters.Challenge

/-! # Choe–Jung's higher secant chordality question -/

challenge_pair

open ChoeJung2502

public theorem problem_secantChordalStep :
    ∀ (n q : ℕ) (G : SimpleGraph (Fin n)),
      3 ≤ q → IsFq1Free G q → IsFq2Free G q →
        ¬ HasInducedCycle G (2 * q + 3) → IsFq1Free G (q + 1) :=
  ChoeJung2502.secantChordalStep_true
