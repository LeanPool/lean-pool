/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public meta import Lean.Elab.Term

/-!
# Formatting large certificate numerals

The macro joins decimal fragments into one Lean numeral at elaboration time. The kernel
receives the literal directly, so checking a certificate does not repeatedly parse its data.
-/

public meta section

namespace Collatz

/-- Join the decimal fragments of a natural-number literal. -/
scoped macro "decimalNat" "[" chunks:str,* "]" : term =>
  pure (Lean.Syntax.mkNumLit (String.join (chunks.getElems.toList.map (·.getString))))

end Collatz
