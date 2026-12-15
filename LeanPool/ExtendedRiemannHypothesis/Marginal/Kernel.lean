/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Pi

/-!
# Local interpolation kernels for the marginal bound

Let `L` (old) and `M` (added) be signal families on X.
To realize the marginal degeneration we need, for each n,
local factors (depending also on a degeneration parameter t):

* `center`: depends on original n-tuple x, fresh m-tuple y, and
  replacement n-tuple u, of labels in X.
* `old` at signal `L i`: depends on `L i` of x and of y, and a
  dedicated output index `o i`.
* `added` at signal `M j`: depends on `M j` of y, and a dedicated
  output index `p j`.

Summing out y, for t ≠ 0 their product must yield polynomial
values in t. At zero the polynomials must give the indicator
that the output indices are the old signals of u and the added
signals of x, i.e., the desired copies.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal

variable {I J G X : Type} [Fintype I] [Fintype J] [Fintype X]

open scoped Classical in
/-- A kernel as in t:marginal, witnessing degeneration
with m fresh inputs for n originals. -/
structure Kernel (F : Type) [Field F]
    (L : I → X → G) (M : J → X → G) (n m : ℕ) where
  /-- The central kernel indexed by original inputs, fresh inputs and output state. -/
  center (t : F) (x : Fin n → X) (y : Fin m → X) (u : Fin n → X) : F
  /-- The kernel for a marginal that is present in the original state. -/
  old (t : F) (lx : Fin n → G) (ly : Fin m → G) (o : Fin n → G) : F
  /-- The kernel for a newly added marginal, evaluated on the fresh inputs. -/
  added (t : F) (my : Fin m → G) (p : Fin n → G) : F
  /-- The polynomial whose evaluation gives the summed product of the central and marginal kernels.
  -/
  poly (x u : Fin n → X) (o : I → Fin n → G) (p : J → Fin n → G) : Polynomial F
  eval (x u o p) {t : F} (ht : t ≠ 0) :
    (poly x u o p).eval t = ∑ y, center t x y u *
      ((∏ i, old t (L i ∘ x) (L i ∘ y) (o i)) *
        (∏ j, added t (M j ∘ y) (p j)))
  at_zero (x u o p) :
    (poly x u o p).eval 0 =
      if (∀ i, L i ∘ u = o i) ∧ (∀ j, M j ∘ x = p j) then 1 else 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
