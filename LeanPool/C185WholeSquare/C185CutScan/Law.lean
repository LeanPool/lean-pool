/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185CutScan.Chart

/-! The original, observable overlapping collar scan. Both exact definitions
moved unchanged from the checked target's upstream modules. The common
statement surface supplies no claim about accuracy or sufficiency of the scan. -/

@[expose] public section

noncomputable section
open C185General C185Interior C185Scan C185Square C185Collar C185Multi

namespace C185CutScan

/-- Count occurrences of every retained label with its two eight-edge collars. -/
def collared (P : Pair) {N : ℕ} (w : Field N) : Labels P→ℕ :=
  fun u=>countScan u.val.2 w

/-- Atom masses of the full overlapping collar scan under material `v`. -/
def scanLaw (P : Pair) (N : ℕ) (v : Bool) (s : ℝ) : (Labels P→ℕ)→ℝ :=
  law (grid N (P v).μ) (collared P ∘ squareField N s)

end C185CutScan
end
