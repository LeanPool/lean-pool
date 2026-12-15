/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

module

public import LeanPool.FixedSunPlanetaryKAM.Frozen.Planetary.Theorems.FixedSunPlanetaryKAM
meta import LeanPoolLinters.Challenge

/-! # Fixed-Sun planetary KAM problem -/

challenge_pair

public theorem problem_fixedSunPlanetaryKAM :
    ∀ {n : ℕ}, 2 ≤ n → ∀ (G m0 : ℝ) (m a : Fin n → ℝ),
      0 < G → 0 < m0 → (∀ i, 0 < m i) →
      (∀ i, 0 < a i) → (∀ i j, i < j → a i < a j) →
      ∀ eta : ℝ, 0 < eta →
        ∃ eps0 d D : ℝ, 0 < eps0 ∧ 0 < d ∧ d < D ∧
          ∀ eps : ℝ, 0 < eps → eps < eps0 →
            ∃ S : Set (KAM.Planetary.Phase (n * 2)),
              0 < MeasureTheory.volume S ∧ MeasureTheory.volume S < ⊤ ∧
                KAM.Planetary.FixedKolmogorovSet G m0 m a eps eta d D S :=
  KAM.Planetary.fixedSunPlanetaryKAM
