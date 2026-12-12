/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.NemytskiiLebesgue.ConverseImplication
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_memLp_nemytskii_volume_iff_growth :
    ∀ {m k : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)},
      NemytskiiLebesgue.IsCaratheodory f MeasureTheory.MeasureSpace.volume →
        ∀ {p : ENNReal},
          1 ≤ p →
            p < ⊤ →
              ∀ {q : ENNReal},
                1 ≤ q →
                  q < ⊤ →
                    ((∀ (u : ℝ → EuclideanSpace ℝ (Fin m)),
                        MeasureTheory.MemLp (m0 :=
                            MeasureTheory.MeasureSpace.toMeasurableSpace) u p
                            MeasureTheory.MeasureSpace.volume →
                          MeasureTheory.MemLp (ε := EuclideanSpace ℝ (Fin k)) (m0 :=
                            MeasureTheory.MeasureSpace.toMeasurableSpace)
                            (fun (x : ℝ) ↦ f x (u x)) q MeasureTheory.MeasureSpace.volume) ↔
                      ∃ (a : ℝ → ℝ),
                        MeasureTheory.MemLp (m0 :=
                            MeasureTheory.MeasureSpace.toMeasurableSpace) a q
                            MeasureTheory.MeasureSpace.volume ∧
                          ∃ (C : ℝ),
                            0 ≤ C ∧
                              ∀ᵐ (x : ℝ),
                                ∀ (ξ : EuclideanSpace ℝ (Fin m)),
                                  ‖f x ξ‖ ≤ |a x| + C * ‖ξ‖ ^ (p / q).toReal) :=
  _root_.NemytskiiLebesgue.IsCaratheodory.memLp_nemytskii_volume_iff_growth
