/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD

/-! # Lifting projective covers along a superfluous quotient

Projective covers are `TauCeti.IsProjectiveCover` (Lam, *A First Course in Noncommutative Rings*
(2nd ed., GTM 131), (24.9)), with uniqueness `TauCeti.IsProjectiveCover.exists_linearEquiv`
(Lam (24.10)) and `TauCeti.isProjectiveCover_mkQ_iff` (Lam (24.11)(1)).  This file adds the lift
of a projective cover of `M ⧸ N` to one of `M` when `N` is superfluous (Lam, Ex. (24.2)), the last
step of Bass's construction of projective covers over a perfect ring. -/

@[expose] public section

namespace DartLean

universe u v w



section

variable {R : Type u} [Ring R]
variable {P : Type v} [AddCommGroup P] [Module R P]
variable {M : Type w} [AddCommGroup M] [Module R M]

/-- **A projective cover of `M ⧸ N` lifts to a projective cover of `M`, when `N` is superfluous.**

If `N ≤ M` is superfluous and `f : P →ₗ[R] M ⧸ N` is a projective cover, then any lift `g` of `f`
along `M ↠ M ⧸ N` (which exists by projectivity of `P`) is already a projective cover of `M`, and
its kernel is contained in that of `f`.  Lam, *FCNR*, Ex. (24.2). -/
theorem isProjectiveCover_of_mkQ_comp {N : Submodule R M} (hN : TauCeti.IsSuperfluous N)
    {f : P →ₗ[R] M ⧸ N} (hf : TauCeti.IsProjectiveCover f) {g : P →ₗ[R] M}
    (hg : N.mkQ ∘ₗ g = f) :
    TauCeti.IsProjectiveCover g ∧ LinearMap.ker g ≤ LinearMap.ker f := by
  have hker : LinearMap.ker g ≤ LinearMap.ker f := hg ▸ LinearMap.ker_le_ker_comp g N.mkQ
  refine ⟨⟨hf.projective, ?_, hf.isSuperfluous_ker.mono hker⟩, hker⟩
  exact (Submodule.ker_mkQ N ▸ hN).surjective_of_surjective_comp (by rw [hg]; exact hf.surjective)

/-- Existence form of `isProjectiveCover_of_mkQ_comp`: a projective cover of `M ⧸ N` for a
superfluous `N` produces a projective cover of `M` on the *same* projective module. -/
theorem exists_isProjectiveCover_lift {N : Submodule R M} (hN : TauCeti.IsSuperfluous N)
    {f : P →ₗ[R] M ⧸ N} (hf : TauCeti.IsProjectiveCover f) :
    ∃ g : P →ₗ[R] M, TauCeti.IsProjectiveCover g ∧ LinearMap.ker g ≤ LinearMap.ker f := by
  have := hf.projective
  obtain ⟨g, hg⟩ := Module.projective_lifting_property N.mkQ f N.mkQ_surjective
  exact ⟨g, isProjectiveCover_of_mkQ_comp hN hf hg⟩

end

end DartLean
