/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.Proofs.RingProperties.P102.Def
public import LeanPool.Dart.Proofs.RingProperties.P178.Def
public import LeanPool.Dart.Proofs.Injectivity.SelfInjective

/-! # Database of Ring Theory logic entry 000587 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- A commutative, self-injective, subdirectly irreducible ring is local.

Let `s` generate the monolith (the unique minimal nonzero ideal). If `a * s ≠ 0` then the
annihilator of `a` is zero (a nonzero annihilator would contain `s`), so
`isUnit_of_annihilator_eq_bot` — the principal case of `ann (ann I) = I` for self-injective
commutative rings — makes `a` a unit. Given `a + (1 - a) = 1` we get `a*s + (1-a)*s = s ≠ 0`, so
one of the two is a unit. -/
theorem T587_local (hcomm : P1 R) (hinj : P80.left R) (hsi : P178 R) : P23 R := by
  dsimp [P1, P80, P178, P23, RingProperty.left] at hcomm hinj hsi ⊢
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hbaer : Module.Baer R R := Module.Baer.of_injective hinj
  obtain ⟨s, hs0, hsmin⟩ := exists_mem_of_ne_bot_of_subdirectlyIrreducible hsi
  -- The key step: an element that does not kill the monolith generator is a unit.
  have key : ∀ a : R, a * s ≠ 0 → IsUnit a := by
    intro a ha
    refine isUnit_of_annihilator_eq_bot hbaer ?_
    by_contra hne
    exact ha (by
      have := hsmin _ hne
      rw [Submodule.mem_annihilator_span_singleton] at this
      rw [mul_comm]; simpa using this)
  have : Nontrivial R := nontrivial_of_ne s 0 hs0
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_contra hc
  push Not at hc
  have ha : a * s = 0 := by by_contra h'; exact hc.1 (key a h')
  have hb : (1 - a) * s = 0 := by by_contra h'; exact hc.2 (key (1 - a) h')
  exact hs0 (by
    have : a * s + (1 - a) * s = s := by ring
    rw [ha, hb, add_zero] at this; exact this.symm)

/-- A commutative, self-injective, subdirectly irreducible ring is a cogenerator ring
(left-handed half).

Given `0 ≠ m : M`, the map `R ⧸ ann m → R`, `r ↦ r * s` (`s` the monolith generator) is well
defined: a scalar with `r * s ≠ 0` is a unit and so cannot kill `m`. It is defined on a copy of
`R ⧸ ann m` embedded in `M` via `r ↦ r • m`, so self-injectivity extends it to `F : M →ₗ[R] R`,
and `F m = s ≠ 0`. -/
theorem T587_cogen (hcomm : P1 R) (hinj : P80.left R) (hsi : P178 R) : P102.left R := by
  dsimp [P1, P80, P178, P102, RingProperty.left] at hcomm hinj hsi ⊢
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hbaer : Module.Baer R R := Module.Baer.of_injective hinj
  obtain ⟨s, hs0, hsmin⟩ := exists_mem_of_ne_bot_of_subdirectlyIrreducible hsi
  have key : ∀ a : R, a * s ≠ 0 → IsUnit a := by
    intro a ha
    refine isUnit_of_annihilator_eq_bot hbaer ?_
    by_contra hne
    exact ha (by
      have := hsmin _ hne
      rw [Submodule.mem_annihilator_span_singleton] at this
      rw [mul_comm]; simpa using this)
  intro M _ _ m hm
  have : Module.Injective R R := hinj
  -- `R ⧸ ann m ↪ M` via `r ↦ r • m`, and `r ↦ r * s` kills `ann m` because a scalar that
  -- does not kill `s` is a unit, hence does not kill `m`.
  set T : R →ₗ[R] M := LinearMap.toSpanSingleton R M m with hT
  set K : Ideal R := LinearMap.ker T with hK
  have hKle : K ≤ LinearMap.ker
      ({ toFun := fun r : R => r * s
         map_add' := fun a b => by simp [add_mul]
         map_smul' := fun c a => by simp [mul_assoc] } : R →ₗ[R] R) := by
    intro r hr
    simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
    by_contra hrs
    obtain ⟨c, hc⟩ := isUnit_iff_exists_inv'.mp (key r hrs)
    apply hm
    have hr' : r • m = 0 := hr
    calc m = (c * r) • m := by rw [hc, one_smul]
      _ = c • r • m := mul_smul c r m
      _ = 0 := by rw [hr', smul_zero]
  let φ : (R ⧸ K) →ₗ[R] M := K.liftQ T le_rfl
  let g : (R ⧸ K) →ₗ[R] R := K.liftQ _ hKle
  have hφinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  obtain ⟨F, hF⟩ := Module.Injective.extension_property R R _ _ φ hφinj g
  refine ⟨F, ?_⟩
  have hval := congrArg (fun (f : (R ⧸ K) →ₗ[R] R) => f (Submodule.Quotient.mk 1)) hF
  simp only [LinearMap.comp_apply] at hval
  have hφ1 : φ (Submodule.Quotient.mk (1 : R)) = m := by
    change T 1 = m
    rw [hT, LinearMap.toSpanSingleton_apply, one_smul]
  have hg1 : g (Submodule.Quotient.mk (1 : R)) = s := by
    change (1 : R) * s = s
    rw [one_mul]
  rw [hφ1, hg1] at hval
  rw [hval]
  exact hs0

/-- DART `LOG_000587`: *"ring is commutative AND ring is self-injective AND ring is subdirectly
irreducible `===>` ring is local AND ring is cogenerator ring on the left and right."*

**Handedness.** `PROP_000001` (commutative), `PROP_000023` (local) and `PROP_000178` (subdirectly
irreducible) all have side `0` and are `SymmetricRingProperty`s.  `PROP_000080` (self-injective)
carries side `3`, mirrored to `P80.left R` per this repo's convention (and harmless either way,
because `R` is assumed commutative).  `PROP_000102` (cogenerator ring) has side `1` ("on the left
and right"), spelled `P102.left R ∧ P102.right R`.

**Redundancy:** with `R` commutative, `R ≃+* Rᵐᵒᵖ`, so the "left and
right" on the conclusion (and any sidedness on the self-injectivity hypothesis) carries no
information — see the bridge below, which derives the right-handed conjunct from the left-handed
one via `RingProperty.right_of_isMulCommutative`.

**Mathematical content.** A commutative self-injective subdirectly irreducible ring `R` is the
injective hull of its unique minimal ideal `S`; `S` is simple, `ann S` is the unique maximal ideal
(so `R` is local), and `E(R/m) = R` makes `R` a cogenerator.  See Lam, *Lectures on Modules and
Rings*, §19 (cogenerator rings), and Nicholson–Yousif, *Quasi-Frobenius Rings*, Ch. 1. -/
@[dart_ring_theorem]
theorem T587 : P1 R ∧ P80.left R ∧ P178 R → P23 R ∧ (P102.left R ∧ P102.right R) := by
  rintro ⟨hcomm, hinj, hsi⟩
  refine ⟨T587_local hcomm hinj hsi, T587_cogen hcomm hinj hsi, ?_⟩
  exact RingProperty.right_of_isMulCommutative hcomm (T587_cogen hcomm hinj hsi)

end DartLean
