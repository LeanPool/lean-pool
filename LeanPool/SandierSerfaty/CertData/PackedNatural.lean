/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public meta import Lean.Elab.Term

/-!
# Decimal literals in the interval certificate

The parser joins the fragments before elaborating the numeral. The certificate evaluator receives
the same natural number as it would from a single decimal literal.
-/

public meta section

namespace SandierSerfaty.CertificateNumerals

/-- Join the decimal fragments of a numeral in generated certificate data. -/
scoped macro "decimalNat" "[" chunks:str,* "]" : term =>
  pure (Lean.Syntax.mkNumLit (String.join (chunks.getElems.toList.map (·.getString))))

/-- Join the hexadecimal fragments of a numeral in generated certificate data. -/
scoped macro "hexadecimalNat" "[" chunks:str,* "]" : term =>
  pure (Lean.Syntax.mkNumLit ("0x" ++ String.join (chunks.getElems.toList.map (·.getString))))

end SandierSerfaty.CertificateNumerals
