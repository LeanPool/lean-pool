/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryActualPassageErrorFinal
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonLongBound

/-! # Brownian melon long bound wired -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace PathLaws.DL

/-- DOV `P:longbound` gives summable limsup tails for the centered actual
Brownian melon prefixes, using the actual Airy passage error estimate. -/
theorem brownian_melon_longbound (x : ℝ) (hx : 0 < x)
    (z : ℕ+ → ℝ) (ε : ℝ) (hε : 0 < ε) :
    (∑' k : ℕ+, Filter.limsup (fun n : ℕ =>
      if hk : k.val - 1 ≤ n then
        if ht : 2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)) <
            rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ (z k) then
          (brownianMelonCenteredPrefixLaw n (k.val - 1) hk x (z k) hx ht).toMeasure
            {v | ε * Real.sqrt k.val < |v - 2 * Real.sqrt (2 * k.val * x)|}
        else 0
      else 0) atTop) ≠ ∞ := by
  exact brownian_melon_longbound_of_deps airy_actual_passage_error_summable x hx z ε hε

end PathLaws.DL
