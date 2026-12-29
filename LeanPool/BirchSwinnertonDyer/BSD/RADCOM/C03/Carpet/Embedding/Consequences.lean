/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Carpet.Grid
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Carpet.Embedding
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Carpet.Win.Trial.Consequences

/-! # Consequences of `Theory` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open OAI.NumberTheory.HeckeWeil.AR

variable {S : Studio} {P Q R : Carpet S} {A B C : S.Obj}

namespace Emb
variable (e : P.Emb Q)

namespace Better
variable {e} (h : e.Better)

include h

end Better

end Emb

theorem extend_ready {N} (h : P.Input N) (hs : P.Standard) :
    ∃ Q : Carpet S, Q.Input N ∧ Q.Ready ∧ Q.Upper ∧ ∃ e : P.Emb Q, e.Better := by
  obtain ⟨Q, hQ, hu, e, he⟩ := Theory.extend h
  exact ⟨Q, hQ, hQ.ready (he.standard hs), hu, e, he⟩

end OAI.NumberTheory.BSD.RADCOM.Carpet
