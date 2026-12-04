/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P28.Def
public import LeanPool.Dart.Proofs.RingProperties.P81.Def
public import TauCeti.RingTheory.Semisimple.SimpleArtinian

/-! # Database of Ring Theory logic entry 000255 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The left half of DART `LOG_000255`: a primary ring is left Kasch.

`P28` gives `J := Ring.jacobson R` nilpotent with `R ⧸ J` *simple* artinian. The proof:

1. Pick `k` maximal with `J ^ k ≠ ⊥` (it exists by nilpotency, and `k` is well defined because
   `J ^ 0 = 1 = ⊤ ≠ ⊥`, `R` being nontrivial as `R ⧸ J` is simple).
2. `J * J ^ k = J ^ (k + 1) = ⊥`, so every left ideal contained in `J ^ k` is annihilated by `J`
   and is therefore a module over the semisimple ring `R ⧸ J`; hence `J ^ k` is a semisimple
   `R`-module (`Module.IsTorsionBySet.isSemisimpleModule_iff`), and being nonzero it contains a
   simple submodule, which pushes forward along `(J ^ k).subtype` to a minimal left ideal `N` of
   `R`.
3. Any simple left `R`-module `M` is killed by `J` (`IsSemisimpleModule.jacobson_le_annihilator`),
   so `M` and `↥N` are both simple `R ⧸ J`-modules
   (`LinearMap.isSimpleModule_iff_of_bijective` along the identity, which is
   `Ideal.Quotient.mk J`-semilinear).
4. `R ⧸ J` is a *simple* artinian ring, so all its simple modules are isomorphic:
   `IsIsotypicOfType.of_isSimpleRing` applied to `⊤ : Submodule (R ⧸ J) M` yields
   `M ≃ₗ[R ⧸ J] ↥N`. An `R ⧸ J`-linear map between modules killed by `J` is `R`-linear
   (`Ideal.Quotient.mk J r • x = r • x` holds by `rfl`), giving `M ≃ₗ[R] ↥N`.

Simplicity of `R ⧸ J` — the second half of "primary" — is exactly what rules out a mismatch
between the simple module `M` and the ones appearing in `J ^ k`; over a merely semiprimary ring
several isomorphism classes of simple modules can occur. -/
theorem T255_left : P28 R → P81.left R := by
  classical
  dsimp [P28, P81]
  rintro ⟨hsemiprimary, hsimple⟩
  have := hsemiprimary
  have := hsimple
  intro M _ _ hM
  have := hM
  have : Nontrivial R := (Ideal.Quotient.mk (Ring.jacobson R)).domain_nontrivial
  -- Step 1: choose `k` maximal with `Ring.jacobson R ^ k ≠ 0`.
  obtain ⟨k, hk, hk1⟩ : ∃ k : ℕ, Ring.jacobson R ^ k ≠ ⊥ ∧ Ring.jacobson R ^ (k + 1) = ⊥ := by
    obtain ⟨n, hn⟩ := hsemiprimary.isNilpotent
    have hex : ∃ m : ℕ, Ring.jacobson R ^ (m + 1) = ⊥ := ⟨n, by rw [Submodule.pow_succ, hn]; simp⟩
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    cases hf : Nat.find hex with
    | zero =>
      rw [Submodule.pow_zero]
      intro h
      have : (1 : R) ∈ (⊥ : Ideal R) := h ▸ (Ideal.one_eq_top (R := R) ▸ Submodule.mem_top)
      simp at this
    | succ j => exact hf ▸ Nat.find_min hex (m := j) (by omega)
  -- Step 2: any left ideal inside `Ring.jacobson R ^ k` is annihilated by `Ring.jacobson R`.
  have hmul : Ring.jacobson R * Ring.jacobson R ^ k = Ring.jacobson R ^ (k + 1) := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rw [Submodule.pow_zero, zero_add, Submodule.pow_one, Ideal.one_eq_top, Ideal.mul_top]
    · exact (Submodule.pow_succ' (Ring.jacobson R) hpos.ne').symm
  have tors_of_le : ∀ X : Submodule R R, X ≤ Ring.jacobson R ^ k → Module.IsTorsionBySet R X
    (Ring.jacobson R : Ideal R) := by
    intro X hX x a
    have hax : (a : R) * (x : R) ∈ Ring.jacobson R ^ (k + 1) := by
      rw [← hmul]
      exact Ideal.mul_mem_mul a.property (hX x.property)
    rw [hk1] at hax
    exact Subtype.ext (by simpa [smul_eq_mul] using hax)
  have : RingHomSurjective (Ideal.Quotient.mk (Ring.jacobson R)) := ⟨Ideal.Quotient.mk_surjective⟩
  -- Step 3: `Ring.jacobson R ^ k` is a nonzero semisimple `R`-module, so it contains a minimal
  -- left ideal.
  have htk := tors_of_le (Ring.jacobson R ^ k) le_rfl
  let := htk.module
  have : IsSemisimpleModule R ↥(Ring.jacobson R ^ k) := htk.isSemisimpleModule_iff.mp inferInstance
  have : Nontrivial ↥(Ring.jacobson R ^ k) := (Submodule.nontrivial_iff_ne_bot).mpr hk
  obtain ⟨A, hA⟩ := IsSemisimpleModule.exists_simple_submodule R ↥(Ring.jacobson R ^ k)
  set N : Submodule R R := A.map (Ring.jacobson R ^ k).subtype with hNdef
  have hNle : N ≤ Ring.jacobson R ^ k := Submodule.map_subtype_le _ A
  have eAN : A ≃ₗ[R] ↥N := Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) A
  have hNsimple : IsSimpleModule R ↥N := IsSimpleModule.congr eAN.symm
  -- Step 4: both `M` and `N` are killed by `Ring.jacobson R`, hence are simple `R ⧸ Ring.jacobson
  -- R`-modules.
  have hNtors := tors_of_le N hNle
  have hMtors : Module.IsTorsionBySet R M (Ring.jacobson R : Ideal R) := fun x a =>
    Module.mem_annihilator.mp
      (IsSemisimpleModule.jacobson_le_annihilator R M (SetLike.mem_coe.mp a.property)) x
  let := hNtors.module
  let := hMtors.module
  have : IsSimpleModule (R ⧸ Ring.jacobson R) M :=
    (hMtors.semilinearMap.isSimpleModule_iff_of_bijective Function.bijective_id).mp hM
  have : IsSimpleModule (R ⧸ Ring.jacobson R) ↥N :=
    (hNtors.semilinearMap.isSimpleModule_iff_of_bijective Function.bijective_id).mp hNsimple
  -- Step 5: `R ⧸ Ring.jacobson R` is simple artinian, so all its simple modules are isomorphic.
  have : IsSimpleModule (R ⧸ Ring.jacobson R) ↥(⊤ : Submodule (R ⧸ Ring.jacobson R) M) :=
    IsSimpleModule.congr (Submodule.topEquiv (R := R ⧸ Ring.jacobson R) (M := M))
  have hiso := IsIsotypicOfType.of_isSimpleRing (R ⧸ Ring.jacobson R) (↥N) M
  obtain ⟨e⟩ := hiso (⊤ : Submodule (R ⧸ Ring.jacobson R) M)
  let e' : M ≃ₗ[R ⧸ Ring.jacobson R] ↥N := Submodule.topEquiv.symm.trans e
  refine ⟨N, hNsimple, ⟨?_⟩⟩
  exact
    { toFun := e'
      map_add' := e'.map_add
      map_smul' := fun r x => e'.map_smul (Ideal.Quotient.mk (Ring.jacobson R) r) x
      invFun := e'.symm
      left_inv := e'.left_inv
      right_inv := e'.right_inv }

/-- DART `LOG_000255`: *"ring is primary `===>` ring is Kasch on the left and right."*

`P28` (primary) is a `SymmetricRingProperty` with DART side code `0`; `P81` (Kasch) is a plain
`RingProperty` and the conclusion carries DART side code `1` ("on the left and right"), which this
repo spells `P81.left R ∧ P81.right R`.

Both halves come from the single left-handed statement `T255_left`: the right-handed half is
`T255_left` instantiated at `R := Rᵐᵒᵖ`, fed by `P28.symmetric` (primary is left-right symmetric,
proved in `P28/Def.lean` from the symmetry of the Jacobson radical). So no separate right-handed
argument is needed, and the only mathematical content is in `T255_left`. -/
@[dart_ring_theorem]
theorem T255 : P28 R → P81.left R ∧ P81.right R :=
  fun h => ⟨T255_left h, T255_left (P28.symmetric h)⟩

end DartLean
