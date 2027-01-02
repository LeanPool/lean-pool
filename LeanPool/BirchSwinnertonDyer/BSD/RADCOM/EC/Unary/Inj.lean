/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Cover
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.H.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Cover.Consequences

/-! # Injectivity of cohomology pullback by scalars -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open CategoryTheory AG AG.Space Function

/-- Hypothesis class: pullback by `[n]`, with `n` nonzero in `F`, is injective on cohomology of
bundles on products of curves. -/
class UnaryCoh : Prop where
  injective {ι m : Type} [Finite ι] [Fintype m] [DecidableEq m]
    (E : ι → Curve) {F : Type} [Field F] [IsAlgClosed F] [∀ i, (E i).Smooth F]
    {n : ℤ} (hn : (n:F) ≠ 0) (V : Bundle (pi fun i => (E i).X F) m) (q : ℕ) :
    Injective (V.Hpull (n • 𝟙 _) q)

end OAI.NumberTheory.BSD.RADCOM
