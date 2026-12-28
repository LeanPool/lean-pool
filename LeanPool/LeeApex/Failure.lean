/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Geometry.ColourFull

/-! The common evaluation-fibre event for the colouring construction. -/

@[expose] public section

noncomputable section
namespace Apex

open Thresholds.Clean Thresholds.Colour

open scoped Classical in
/-- The polynomial space used for colours in the lower-bound construction. -/
abbrev Space (K : Type) [Field K] := ↥(polyT K 3 0 15)

open scoped Classical in
/-- Triples of polynomials whose common evaluation fibre exceeds the cutoff. -/
def failure {K : Type} [Field K] (b : Point K 3 0) : Set (Fin 3 → Space K) :=
  {f | 3375 < {x | ∀ i, evaluation K (polyT K 3 0 15) x (f i) =
    evaluation K (polyT K 3 0 15) b (f i)}.ncard}

end Apex
