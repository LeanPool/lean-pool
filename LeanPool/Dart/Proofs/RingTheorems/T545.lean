/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P5.Def
public import Mathlib.RingTheory.Length
public import LeanPool.Dart.Proofs.ChainConditions.GoldieDimension

/-! # Database of Ring Theory logic entry 000545 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- A simple submodule is uniform: it is an atom, so its only nonzero submodule is itself. -/
theorem isUniformSubmodule_of_isSimpleModule {M : Type*} [AddCommGroup M] [Module R M]
    {U : Submodule R M} (h : IsSimpleModule R U) : IsUniformSubmodule U := by
  have hatom : IsAtom U := isSimpleModule_iff_isAtom.mp h
  refine ⟨hatom.1, fun K L hK hL hK0 hL0 => ?_⟩
  rw [(hatom.le_iff.mp hK).resolve_left hK0, (hatom.le_iff.mp hL).resolve_left hL0, inf_idem]
  exact hatom.1

/-- Over a semisimple ring, a module of composition length `n` is an internal direct sum of `n`
uniform (indeed simple) submodules: peel off a simple summand and its complement. -/
theorem isUniformSum_top_of_length [IsSemisimpleRing R] :
    ∀ (n : ℕ) (M : Type u) [AddCommGroup M] [Module R M],
      Module.length R M = (n : ℕ∞) → IsUniformSum n (⊤ : Submodule R M) := by
  intro n
  induction n with
  | zero =>
      intro M _ _ h
      have : Subsingleton M := Module.length_eq_zero_iff.mp (by simpa using h)
      exact ((Submodule.subsingleton_iff R).mpr this).elim _ _
  | succ n ih =>
      intro M _ _ h
      have : Nontrivial M := Module.length_pos_iff.mp (by rw [h]; exact_mod_cast n.succ_pos)
      obtain ⟨U, hU⟩ := IsSemisimpleModule.exists_simple_submodule (R := R) (M := M)
      obtain ⟨A, hcompl⟩ := exists_isCompl U
      have hsplit : Module.length R U + Module.length R A = ((n : ℕ∞) + 1) := by
        rw [← Module.length_prod, (U.prodEquivOfIsCompl A hcompl).length_eq, h]
        exact_mod_cast rfl
      have hlen : Module.length R A = (n : ℕ∞) := by
        have := hU
        rw [Module.length_eq_one R U, add_comm (1 : ℕ∞) (Module.length R A)] at hsplit
        simpa using hsplit
      refine ⟨U, A, isUniformSubmodule_of_isSimpleModule hU, ?_, hcompl.disjoint,
        hcompl.sup_eq_top.symm⟩
      simpa using (ih A hlen).map A.subtype_injective

/-- DART `LOG_000545`: *"ring is semisimple AND has composition length X on the right `===>`
has uniform dimension X on the right."*

DART states this with a free variable `X` shared between the hypothesis and conclusion
(`ring_dim_deduced(X,3,2) → ring_dim_deduced(X,3,6)`), which we state instead as a direct
equality of the two quantities. Semisimplicity is two-sided, so
the left-handed reading below is equivalent to DART's right-handed one. -/
@[dart_ring_theorem]
theorem T545 : P5 R → Module.length R R = udim R R := by
  intro hR
  have hss : IsSemisimpleRing R := hR
  have hne : Module.length R R ≠ ⊤ := Module.length_ne_top
  have hn : Module.length R R = ((Module.length R R).toNat : ℕ∞) := (ENat.natCast_toNat hne).symm
  rw [hn, udim_eq_of_isUniformSum (isUniformSum_top_of_length _ R hn) isEssential_top]

end DartLean
