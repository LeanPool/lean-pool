/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.C.Support.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

public class SupportTheory : Prop where
  rotations {W : Coh} [W.Here] {P : GoodSet} {tr : Nat.Primes → ℤ}
    {c : ℕ → PhaseRF W P ⊤ → Prop} (h : Tested tr c) :
    ∃ R : Rotation (W.evalBase P) ⊤, R.Trace tr ∧ ∀ {i F}, c i F → F.Transport R

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
