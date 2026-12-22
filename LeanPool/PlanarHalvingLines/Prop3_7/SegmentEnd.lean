/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop3_7.Defs

/-! # Positivity at the end of a segment -/

@[expose] public section

noncomputable section


namespace Halving
namespace HorizInfo

open Finset Process

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

section SigFacts

variable (π : Proc N Φ C) (l : ℕ) (g : Φ)
open Classical in
theorem hm_pos : 0 < hm π l g := by
  unfold hm
  exact lt_of_lt_of_le (π.μ_pos g)
    (Finset.single_le_sum (fun g' _ => (π.μ_pos g').le) (by simp))

open Classical in
theorem sig_nonneg (g' : Φ) : 0 ≤ sig π l g g' := by
  unfold sig
  split_ifs
  · exact div_nonneg (π.μ_pos g').le (hm_pos π l g).le
  · exact le_refl 0

end SigFacts

end HorizInfo
end Halving
