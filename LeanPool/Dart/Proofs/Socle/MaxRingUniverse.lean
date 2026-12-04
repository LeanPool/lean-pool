/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Module.CharacterModule

/-!
# Max rings: the universe of the test modules does not matter

If every nonzero `R`-module in `R`'s own universe `Type v` has a maximal submodule, then so does
every nonzero `R`-module in an arbitrary universe.

Proof: given `0 ≠ m ∈ M`, pick a character `c : M →+ ℚ/ℤ` with `c m ≠ 0` and let `K` be the largest
submodule contained in `ker c`, i.e. `K = {x | ∀ r, c (r • x) = 0}`. Then `m ∉ K`, and
`x ↦ (r ↦ c (r • x))` embeds `M ⧸ K` into `R → ℚ/ℤ : Type v`, so `M ⧸ K` is `v`-small. The
hypothesis gives a maximal submodule of (a `Type v` copy of) `M ⧸ K`, whose preimage in `M` is
maximal.
-/

@[expose] public section

universe v w

namespace DartLean

/-- The largest submodule of `M` contained in the kernel of an additive map `c : M →+ A`. -/
def Submodule.coreOfAddHom {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    {A : Type*} [AddCommGroup A] (c : M →+ A) : Submodule R M where
  carrier := {x | ∀ r : R, c (r • x) = 0}
  add_mem' {a b} ha hb r := by simp [smul_add, ha r, hb r]
  zero_mem' r := by simp
  smul_mem' s x hx r := by simpa [smul_smul] using hx (r * s)

/-- `M ⧸ coreOfAddHom c` is `v`-small when `R : Type v` and `A : Type v`. -/
theorem Submodule.small_quotient_coreOfAddHom {R : Type v} [Ring R] {M : Type*} [AddCommGroup M]
    [Module R M] {A : Type v} [AddCommGroup A] (c : M →+ A) :
    Small.{v} (M ⧸ (Submodule.coreOfAddHom (R := R) c)) := by
  let K := Submodule.coreOfAddHom (R := R) c
  let F : M ⧸ K → R → A := fun q => Quotient.liftOn' q (fun x r => c (r • x)) (by
    intro a b hab
    have hab' : a - b ∈ K := (Submodule.quotientRel_def K).mp hab
    funext r
    have := hab' r
    rw [smul_sub, map_sub, sub_eq_zero] at this
    exact this)
  refine small_of_injective (f := F) ?_
  intro q₁ q₂ hq
  induction q₁ using Submodule.Quotient.induction_on with | _ a => ?_
  induction q₂ using Submodule.Quotient.induction_on with | _ b => ?_
  rw [Submodule.Quotient.eq]
  intro r
  have := congrFun hq r
  change c (r • a) = c (r • b) at this
  rw [smul_sub, map_sub, this, sub_self]

/-- If every nonzero module in `R`'s universe has a maximal submodule, then every nonzero module
(in any universe) does. -/
theorem exists_isCoatom_of_small {R : Type v} [Ring R]
    (h : ∀ (M : Type v) [AddCommGroup M] [Module R M],
      Nontrivial M → ∃ N : Submodule R M, IsCoatom N)
    (M : Type w) [AddCommGroup M] [Module R M] [Nontrivial M] :
    ∃ N : Submodule R M, IsCoatom N := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hm
  let c' : M →+ ULift.{v} (AddCircle (1 : ℚ)) :=
    (AddEquiv.ulift.symm : AddCircle (1 : ℚ) ≃+ ULift.{v} (AddCircle (1 : ℚ))).toAddMonoidHom.comp c
  have hc' : c' m ≠ 0 := fun h0 => hc (congrArg ULift.down h0)
  let K := Submodule.coreOfAddHom (R := R) c'
  have hmK : m ∉ K := fun hK => hc' (by simpa using hK 1)
  have : Small.{v} (M ⧸ K) := Submodule.small_quotient_coreOfAddHom _
  have : Nontrivial (M ⧸ K) :=
    ⟨⟨Submodule.Quotient.mk m, 0, fun h => hmK ((Submodule.Quotient.mk_eq_zero K).mp h)⟩⟩
  let e := Shrink.linearEquiv.{v} R (M ⧸ K)
  have : Nontrivial (Shrink.{v} (M ⧸ K)) := e.toEquiv.nontrivial
  obtain ⟨N, hN⟩ := h (Shrink.{v} (M ⧸ K)) inferInstance
  have hN' : IsCoatom (N.map e.toLinearMap) :=
    (Submodule.orderIsoMapComap e).isCoatom_iff N |>.mpr hN
  exact ⟨_, (Submodule.isCoatom_comap_iff (Submodule.mkQ_surjective K)).mpr hN'⟩

end DartLean
