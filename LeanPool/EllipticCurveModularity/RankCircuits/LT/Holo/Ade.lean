/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Holo.Halo
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Base.Ade
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Amp.Group

/-! # Adelic averaging and cuspidality -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL.Auto

variable {K : Type} [Field K] [NumberField K]

/-- Invariance of a function on the adeles under translation by the diagonally embedded field `K`.
-/
def HoloPeriodic (f : Ade K → ℂ) : Prop :=
  ∀ (a : K) x, f (Ade.diag a + x) = f x

/-- A chosen averaging functional on the adeles of `K` satisfying `Holo` for `K`-periodic functions.
-/
@[no_expose] def holoMean (K : Type) [Field K] [NumberField K] : Amp (Ade K) :=
  Classical.epsilon fun A => A.Holo HoloPeriodic

/-- The cuspidality condition: the `holoMean` over `x` of `f (GL2.upper x * g)` vanishes for every
`g`. -/
def Cuspidal (f : GL2 (Ade K) → ℂ) : Prop :=
  ∀ g, holoMean K (fun x => f (GL2.upper x * g)) = 0

lemma holoMean_of_compact
    (hc : ∃ s : Set (Ade K), IsCompact s ∧ ∀ x, ∃ a, x + Ade.diag a ∈ s) :
    (holoMean K).Holo HoloPeriodic := by
  obtain ⟨s, c, h⟩ := hc
  refine Classical.epsilon_spec (Amp.exists_holo s c ?_)
  intro x
  obtain ⟨a, ha⟩ := h x
  refine ⟨_, ha, fun f hf z => ?_⟩
  rw [← add_assoc, add_comm (z+x), hf]

end OAI.NumberTheory.RankCircuits.LT
