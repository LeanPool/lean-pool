/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/C19Core at commit
42fa2f292425e150ec916830c7422ad3d5ef5d6b.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.C19Core.Dynamics

/-! # Reversibility and uniqueness of the coupled two-layer step -/

@[expose] public section

namespace LeanGauge

open LeanDirac

variable {S E : Type} [Fintype S] [Fintype E]

/-- Reversal for the complete coupled two-layer map. -/
theorem advance_reverse (h : ℝ) (b : E → Bond S) (p q : State S) :
    advance h b (advance h b p q) q = p := by
  cases p
  simp only [advance]
  congr 1 <;> funext x j <;> ring

theorem advance_unique (h : ℝ) (b : E → Bond S) (p q : State S) :
    ∃! next : State S, advance h b next q = p := by
  refine ⟨advance h b p q, advance_reverse h b p q, ?_⟩
  intro next hn
  rw [← hn, advance_reverse]

end LeanGauge
