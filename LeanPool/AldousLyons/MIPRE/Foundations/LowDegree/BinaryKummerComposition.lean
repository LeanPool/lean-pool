/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module
public import LeanPool.AldousLyons.MIPRE.Foundations.LowDegree.BinaryNonresidueAlgebra
public import Mathlib.FieldTheory.KummerExtension
public import LeanPool.AldousLyons.MIPRE.Tactics

/-! # Irreducibility of the flat odd-prime-power extension -/

@[expose] public section

namespace MIPRE.LowDegree.BinaryPolynomial

open Polynomial IntermediateField

/-- A nonresidue at the specified quotient root suffices for every odd-prime-power
composition by the irreducible-composition criterion in the quotient field. -/
theorem irreducible_comp_prime_pow_of_nonresidue {F : Type*} [Field F]
    (f : Polynomial F) (_hf : f.Monic) (hi : Irreducible f)
    (q s : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hn : ∀ b : AdjoinRoot f, b ^ q ≠ AdjoinRoot.root f) :
    Irreducible (f.comp (X ^ (q ^ s))) := by
  have : Fact (Irreducible f) := ⟨hi⟩
  refine Polynomial.irreducible_comp hi ?_
  simpa only [Polynomial.map_pow, map_X] using
    irreducible_X_pow_sub_C_of_prime_pow_of_ne_two hq hq2 s hn

/-- The next substitution is reducible only if the current root is a residue. -/
theorem residue_of_not_irreducible_comp {F : Type*} [Field F]
    (f : Polynomial F) (hf : f.Monic) (hi : Irreducible f)
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hred : ¬ Irreducible (f.comp (X ^ q))) :
    ∃ b : AdjoinRoot f, b ^ q = AdjoinRoot.root f := by
  by_contra h
  have hn : ∀ b : AdjoinRoot f, b ^ q ≠ AdjoinRoot.root f := by simpa using h
  apply hred
  simpa only [pow_one] using irreducible_comp_prime_pow_of_nonresidue f hf hi q 1 hq hq2 hn

end MIPRE.LowDegree.BinaryPolynomial

end
