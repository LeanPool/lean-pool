/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.RingProperties.P63.Def
public import LeanPool.Dart.Proofs.Injectivity.Dieudonne
public import LeanPool.Dart.Proofs.QuasiFrobenius.Frobenius
public import LeanPool.Dart.Proofs.RingProperties.P18.Def
public import LeanPool.Dart.Proofs.RingProperties.P98.Def

/-! # `T564` (`LOG_000564`)

> ring is local AND ring is Artinian on the left and right AND ring is simple socle on the left and
> right `<==>` ring is local AND ring is Artinian on the left and right AND ring is Frobenius.

DART cites Lam, *Lectures on Modules and Rings*, GTM 189, §16 Exercise 1, p. 453
(`CITE_000574` → `PUB_000001`), and the citation checks out verbatim: for a local artinian ring
`(R, m)` Lam lists as equivalent (1) `R` is QF, (1)' `R` is Frobenius, (2) `soc(R_R)` is a simple
right module and `soc(_R R)` is a simple left module, plus five more conditions.  Exercise 2 on the
same page is the companion counterexample showing that *both* socles must be assumed simple: for a
field endomorphism `σ` of `K` with `[K : σ(K)] = n > 1`, the local artinian ring `K[x; σ]/(x²)` has
`soc(_R R)` simple but `soc(R_R)` of length `n`, and is not QF.

Both conjuncts common to the two sides ("local", "artinian on the left and right") are carried
along unchanged, so the mathematical content is

  `soc(_R R)` and `soc(R_R)` simple  `↔`  `R` is Frobenius,

over a two-sided artinian local ring.

* **← (Frobenius ⟹ simple socles)** is `isSimpleModule_socle_of_isLocalRing`
  (`DartLean/Slop/QuasiFrobenius/Frobenius.lean`): `1` is a primitive idempotent of a local ring,
    so `_R R` is an
  injective indecomposable, hence uniform, and its socle is simple.  Applying the same statement to
  `Rᵐᵒᵖ` — legitimate because `P23`, `P19` and the artinian hypothesis are all available on the
  right — gives the other side.
* **⟹ (simple socles ⟹ Frobenius)** is the substantive direction.  The quasi-Frobenius half is
  `Dieudonne.P19_of_isSimpleModule_socle` (`DartLean/Slop/Injectivity/Dieudonne.lean`), a length
    count going
  back to Lam (16.1)–(16.2), pp. 422–423, which produces both double-annihilator conditions and
  feeds them to `P19_of_isNoetherianRing_of_dual`.  The remaining socle isomorphism
  `soc(_R R) ≅ R ⧸ J(R)` is `nonempty_socle_linearEquiv_quotient_jacobson_of_isLocalRing` below:
  a simple socle over a *local* ring is automatically `R ⧸ J(R)`, since `R c ≅ R ⧸ l(c)` and every
  proper left ideal of a local ring lies in `J(R)`.

**Hypothesis note.**  The forward direction does not use locality at all — see the module docstring
of `DartLean/Slop/Injectivity/Dieudonne.lean`.  The backward direction genuinely does (`M₂(k)` is
    Frobenius with
socle `M₂(k)`, which is not simple), so DART's equivalence is correctly stated as it is.
-/

@[expose] public section

namespace DartLean

universe u



variable {R : Type u} [Ring R]

/-- An element with a nonzero right multiple annihilated by it is a nonunit. -/
theorem not_isUnit_of_mul_eq_zero {c d : R} (hc : c ≠ 0) (h : d * c = 0) : ¬ IsUnit d := by
  intro hu
  obtain ⟨u, hu'⟩ := hu.exists_left_inv
  exact hc (by rw [← one_mul c, ← hu', mul_assoc, h, mul_zero])

/-- **In a local ring every proper left ideal lies in the radical**, elementwise: if `x c = 0` for
some `c ≠ 0` then `x ∈ J(R)`.

Indeed `y x` also kills `c` for every `y`, so `-(y x)` is a nonunit, so `1 + y x` is a unit by
locality; that is the left quasi-regularity characterization of the Jacobson radical. -/
theorem mem_jacobson_of_mul_eq_zero [IsLocalRing R] {c : R} (hc : c ≠ 0) {x : R}
    (hx : x * c = 0) : x ∈ Ring.jacobson R := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  have hd : (-(y * x)) * c = 0 := by rw [neg_mul, mul_assoc, hx, mul_zero, neg_zero]
  have h := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-(y * x))
    (mem_nonunits_iff.mpr (not_isUnit_of_mul_eq_zero hc hd))
  simpa using h

/-- **The simple socle of a local ring is `R ⧸ J(R)`.**

Pick `0 ≠ c` in the socle.  Then `x ↦ x c` has range `R ∙ c = soc(R)` (a nonzero submodule of a
simple module) and kernel `J(R)`: the inclusion `J(R) ⊆ l(c)` is `jacobson_mul_socle_eq_zero`, and
`l(c) ⊆ J(R)` is `mem_jacobson_of_mul_eq_zero`, which is where locality is used. -/
theorem nonempty_socle_linearEquiv_quotient_jacobson_of_isLocalRing (R : Type u) [Ring R]
    [IsLocalRing R] (hS : IsSimpleModule R ↥(Ring.socle R)) :
    Nonempty (↥(Ring.socle R) ≃ₗ[R] R ⧸ Ring.jacobson R) := by
  obtain ⟨c, hcmem, hc0⟩ := (Submodule.ne_bot_iff _).mp (isSimpleModule_iff_isAtom.mp hS).1
  set f : R →ₗ[R] R := LinearMap.toSpanSingleton R R c with hf
  have hrange : LinearMap.range f = Ring.socle R := by
    rw [hf, LinearMap.range_toSpanSingleton]
    have hle : (R ∙ c) ≤ Ring.socle R :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hcmem)
    rcases lt_or_eq_of_le hle with h | h
    · exact absurd ((isSimpleModule_iff_isAtom.mp hS).2 _ h) fun hbot =>
        hc0 (by simpa [hbot] using (Submodule.mem_span_singleton_self c : c ∈ (R ∙ c)))
    · exact h
  have hker : LinearMap.ker f = Ring.jacobson R := by
    ext x
    rw [LinearMap.mem_ker, hf, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    exact ⟨mem_jacobson_of_mul_eq_zero hc0, fun hx => jacobson_mul_socle_eq_zero hx hcmem⟩
  exact ⟨(hker ▸ (LinearMap.quotKerEquivRange f).trans (LinearEquiv.ofEq _ _ hrange)).symm⟩

/-- **`LOG_000564`** — Lam, *Lectures on Modules and Rings*, §16 Exercise 1, p. 453. -/
@[dart_ring_theorem]
theorem T564 :
    (P23 R ∧ (P63.left R ∧ P63.right R) ∧ (P98.left R ∧ P98.right R)) ↔
    (P23 R ∧ (P63.left R ∧ P63.right R) ∧ P18 R) := by
  constructor
  · rintro ⟨hloc, ⟨hart, hartop⟩, hS, hSop⟩
    have _ : IsLocalRing R := hloc
    have _ : IsArtinianRing R := hart
    have _ : IsArtinianRing Rᵐᵒᵖ := hartop
    exact ⟨hloc, ⟨hart, hartop⟩, Dieudonne.P19_of_isSimpleModule_socle hS hSop,
      nonempty_socle_linearEquiv_quotient_jacobson_of_isLocalRing R hS⟩
  · rintro ⟨hloc, ⟨hart, hartop⟩, hqf, -⟩
    have _ : IsLocalRing R := hloc
    have _ : IsArtinianRing R := hart
    have _ : IsArtinianRing Rᵐᵒᵖ := hartop
    have _ : IsLocalRing Rᵐᵒᵖ := P23.symmetric hloc
    have hqfop : P19 Rᵐᵒᵖ := P19.symmetric hqf
    exact ⟨hloc, ⟨hart, hartop⟩, isSimpleModule_socle_of_isLocalRing R hqf.2,
      isSimpleModule_socle_of_isLocalRing Rᵐᵒᵖ hqfop.2⟩

end DartLean
