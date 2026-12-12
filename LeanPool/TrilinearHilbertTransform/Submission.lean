/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.TrilinearHilbertTransform.Theorems
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_trilinear_ht_bound :
    ∃ (C : ℝ),
      ∀ (f : Fin 3 → SchwartzMap ℝ ℂ),
        @MeasureTheory.eLpNorm _ _ _ _ Real.measurableSpace
            (TrilinearHT.T fun (i : Fin 3) ↦ (⇑(f i) : ℝ → ℂ)) 1
            MeasureTheory.MeasureSpace.volume ≤
          ENNReal.ofReal C *
            ∏ i : Fin 3,
              @MeasureTheory.eLpNorm ℝ ℂ _ _ Real.measurableSpace (⇑(f i) : ℝ → ℂ) 3
                MeasureTheory.MeasureSpace.volume :=
  _root_.TrilinearHT.trilinear_ht_bound
