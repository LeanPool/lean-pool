/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Spect.Defs

/-! # Spectator bounds on a chosen object -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Tensor] [C.Rectangle] {n : ℕ}

/-- The cut of `T*P` cut out by `D` between levels `a`, `b`, the bound `M` and the conditions given
by `K` and `Z`. -/
def spectSlice (T P : C.Ob) (D : C.Cut) (K : Fin n → C.Cut)
    (a b M : C.Cut) (Z : Fin n → C.Cut) : C.Cut :=
  Finset.univ.fold (· ⊓ ·) ((D*b ⊔ (T*P).full*a) ⊓ T.full*M)
    fun j => K j * (P.full*b) ⊔ T.full * Z j

/-- The lengths of the slices for `K` and `K'` differ by at most `r * (len b - len a)`, for all
admissible `a`, `b`, `M`, `Z` over `Y`. -/
def SpectOn [C.Length] (T P : C.Ob) (D : C.Cut) (K K' : Fin n → C.Cut) (r : ℝ) (Y : C.Ob) : Prop :=
  ∀ a b, a ≤ b → b ≤ Y.full →
    ∀ M Z, P.full*a ≤ M → M ≤ P.full*b → (∀ j, P.full*a ≤ Z j) → (∀ j, Z j ≤ P.full*b) →
    |len (spectSlice T P D K a b M Z) - len (spectSlice T P D K' a b M Z)| ≤ r*(len b - len a)

end OAI.NumberTheory.BSD.RADCOM.Sheet
