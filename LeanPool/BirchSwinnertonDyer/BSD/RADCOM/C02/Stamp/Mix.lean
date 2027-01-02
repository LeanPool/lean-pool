/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.Tour

/-!
# Common quote survives mixing
-/

@[expose] public noncomputable section

open Filter
open OAI.NumberTheory.BSD.RADCOM.Layout

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

lemma Spec.Common.mix {A : Type*} {u : Ultrafilter A} {f : A → Spec S}
    {cold : Cold D} (h : ∀ᶠ a in u, (f a).Common cold) :
    (Spec.mix u f).Common cold := by
  intro L g N hN
  exact h.mono fun _ ha => ha g hN

variable {P : Type} {ν : P → ℝ} {R : C02.Rhythm ν} {V : Venue R I D}

lemma Venue.Common.outer (h : V.Common) (i v j) :
    (V.outer i v j).Common V.cold := by
  apply Spec.Common.mix
  exact Eventually.of_forall fun _ => h i v _

end OAI.NumberTheory.BSD.RADCOM.Stamp
