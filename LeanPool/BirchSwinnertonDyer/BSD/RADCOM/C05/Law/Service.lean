/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Law.Photo
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Law.Seed
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Swing.Good
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Linear.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.KB

/-! # Two-law service statement -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Law
open Energy Filter Topology

universe uI uL

/-- The statement that good orchards with calls, under suitable asymptotic parameters, yield the two
laws. -/
class TwoLaws : Prop where
  get (l : Ultrafilter ℕ) (hl : (l : Filter ℕ) ≤ atTop)
      {R : ℕ → ℕ} (hr : ∀ i, 2 ≤ R i)
      (O : ∀ i, Orchard.{uI,uL} (launchDims (R i)))
      (good : ∀ i, (O i).Good)
      (calls : ∀ i, (O i).Calls)
      {C : Sheet} [C.Length] [C.Complete] [C.Ab] [C.Linear KB]
      {K γ : ℝ} {n : ℕ → ℕ} {τ : ℕ → ℝ}
      (hK : 1 ≤ K) (hg : 0 < γ)
      (large : Tendsto n l atTop) (small : Tendsto τ l (𝓝 0))
      (seed : ∀ i, (O i).Seeded C K γ (n i) (τ i)) :
    ∃ (β : ℝ) (M : ℕ → ℝ), 0 < β ∧ (∀ j, 1 ≤ M j) ∧
      ∀ d, 2 ≤ d → ∃ (P : Album O d) (H : Labels d P.E), P.Success l β M H

end OAI.NumberTheory.BSD.RADCOM.C05.Law
