/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Normed.Lp.ProdLp

/-! Trap erasure on raw tuples, before introducing the physical L² instances. -/

@[expose] public section

namespace C187.PassB

variable {S D : Type*} [Zero S]

/-- The graph tuple with its trap component replaced by zero. -/
def eraseTrapTuple (z : WithLp 2 (S × WithLp 2 (D × S))) :
    WithLp 2 (S × WithLp 2 (D × S)) :=
  WithLp.toLp 2 (z.fst, WithLp.toLp 2 (z.snd.fst, 0))

theorem eraseTrapTuple_fst (z : WithLp 2 (S × WithLp 2 (D × S))) :
    (eraseTrapTuple z).fst = z.fst := rfl

end C187.PassB
