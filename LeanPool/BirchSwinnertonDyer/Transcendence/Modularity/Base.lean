/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Cardinality
import LeanPool.BirchSwinnertonDyer.Transcendence.Arith.Local.StdEmb

/-!
# Convention on coefficients for modularity

As in e.g. MumfordTate.Companions.Tags or MixedTate.Modular.ASD.
Independent of StdEmb.
-/

namespace OAI.NumberTheory.Transcendence.Modularity

noncomputable section

variable (p : Nat.Primes)

public section

scoped instance modFact : Fact (Nat.Prime p) := ⟨p.property⟩

end

open Cardinal in
private lemma exists_ιp : Nonempty (PadicAlgCl p ≃+* ℂ) := by
  have e : #(PadicAlgCl p) = 𝔠 := le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans
      (max_le (Arith.Local.mk_padic_le_continuum p) aleph0_le_continuum))
    ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans
      (mk_le_of_injective (algebraMap _ _).injective))
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (aleph0_lt_continuum.trans_eq e.symm) (Cardinal.eq.mp (e.trans mk_complex.symm))

/-- Fixed identification for coefficients of automorphic forms. -/
public def ιp : PadicAlgCl p ≃+* ℂ :=
  Classical.choice (exists_ιp p)

end
end OAI.NumberTheory.Transcendence.Modularity
