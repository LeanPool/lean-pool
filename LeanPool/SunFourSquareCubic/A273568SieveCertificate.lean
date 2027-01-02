/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public meta import Lean.Elab.Term
public meta import LeanPool.SunFourSquareCubic.A273568SieveDefs

/-! # Sieve mask generation at elaboration time -/

public section

open Lean Elab Term

/-- Generate a finite sieve mask as a literal. The interval proof checks the literal in the kernel. -/
elab "sunSieveMask%" start:num count:num : term =>
  pure (mkRawNatLit (Sun273568.throughRange start.getNat count.getNat &&& Sun273568.full))
