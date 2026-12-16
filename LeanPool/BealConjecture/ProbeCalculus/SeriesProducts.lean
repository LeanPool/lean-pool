/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module
public import LeanPool.BealConjecture.ProbeCalculus.Validity
public import LeanPool.BealConjecture.Asymptotic.Iteration

/-! # Series Products in the Probe Calculus development -/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter

variable {ι κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ}

/-- The packing of type `Series (tensor u v)` used in the probe model. -/
abbrev Series.pack (L : ι → Series v) : Series (tensor u v) :=
  ⟨fun z => (L z.1).lab z.2⟩

variable {L : ι → Series v}
variable {X : ι → κ → Type}

theorem valid_pack {u : Ultrafilter ι}
    [∀ i j, Finite (X i j)] [∀ i j, AddCommGroup (X i j)]
    {b : ∀ i j, Body ((L i).lab j) (X i j)}
    (h : ∀ᶠ i in u, Valid (L i) (b i)) :
    Valid (Series.pack u L) (fun z => b z.1 z.2) := by
  intro ε hε
  exact (h.mono fun _ hi => hi ε hε : ∀ᶠ i in u, ∀ᶠ j in v, Good (b i j) ε)

end OAI.NumberTheory.Beal.ProbeCalculus
