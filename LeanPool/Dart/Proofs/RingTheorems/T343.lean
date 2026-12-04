/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P79.Def
public import LeanPool.Dart.RingProperties.P112.Def
public import LeanPool.Dart.Proofs.Valuation.Prufer

/-! # Database of Ring Theory logic entry 000343 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- Reduction for `P79`: a finite family of functionals `g i : M →ₗ[R] R` together with elements
`m i : M` whose "trace" `∑ i, g i (m i)` is `1` produces the surjection `Mⁿ ↠ R` that `P79`
asks for.  In other words, `P79 R` for a fixed `M` is exactly the statement that the *trace ideal*
of `M` contains `1`.  This holds over an arbitrary (possibly noncommutative) ring. -/
theorem exists_surjective_of_sum_eq_one {M : Type u} [AddCommGroup M] [Module R M] {n : ℕ}
    (g : Fin n → (M →ₗ[R] R)) (m : Fin n → M) (h : ∑ i, g i (m i) = 1) :
    ∃ (k : ℕ) (f : (Fin k → M) →ₗ[R] R), Function.Surjective f := by
  refine ⟨n, ∑ i, (g i).comp (LinearMap.proj i), fun r => ⟨fun i => r • m i, ?_⟩⟩
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    map_smul, smul_eq_mul, ← Finset.mul_sum, h, mul_one]

/-- A Prüfer domain is FPF (left-handed half).

This is the whole mathematical content of `T343`; the sidedness half of the rule is discharged in
`T343` below.  The two inputs are `exists_dual_ne_zero_of_finite_faithful` (a f.g. faithful module
over a domain has a nonzero functional) and `Ideal.trace_eq_one_of_projective` (a nonzero
projective ideal of a domain has trace ideal `R`), both in `DartLean/Slop/Valuation/Prufer.lean`. -/
theorem T343_left (hpruf : P112 R) : P79.left R := by
  intro M _ _ hfin hfaith
  -- Reduced (via `exists_surjective_of_sum_eq_one`) to: the trace ideal of `M` contains `1`.
  have key : ∃ (n : ℕ) (g : Fin n → (M →ₗ[R] R)) (m : Fin n → M), ∑ i, g i (m i) = 1 := by
    obtain ⟨hcomm, hdom, hproj⟩ := hpruf
    let : CommRing R := IsMulCommutative.instCommRing
    -- A finitely generated faithful module over a domain admits a nonzero functional to `R`
    -- (`exists_dual_ne_zero_of_finite_faithful`, proved in `DartLean/Slop/Valuation/Prufer.lean`;
    -- this uses
    -- only `IsDomain`, not the Prüfer hypothesis).
    have := hfin
    have := hfaith
    have hfunc : ∃ (φ : M →ₗ[R] R) (m₀ : M), φ m₀ ≠ 0 :=
      exists_dual_ne_zero_of_finite_faithful M
    obtain ⟨φ, m₀, hm₀⟩ := hfunc
    -- The image of `φ` is a nonzero finitely generated ideal, hence projective, hence — by
    -- `Ideal.trace_eq_one_of_projective` — has trace ideal `R`.
    have hIfg : (LinearMap.range φ).FG := by
      have := (Module.Finite.fg_top (R := R) (M := M)).map φ
      rwa [Submodule.map_top] at this
    have : Module.Projective R (LinearMap.range φ) := hproj _ hIfg
    obtain ⟨n, ψ, i, hsum⟩ := Ideal.trace_eq_one_of_projective (LinearMap.range φ)
      ⟨φ m₀, LinearMap.mem_range_self φ m₀⟩ hm₀
    -- pull the trace back along `φ`
    have hpre : ∀ k, ∃ mk : M, φ mk = ((i k : R)) := fun k => LinearMap.mem_range.mp (i k).property
    choose m hm using hpre
    refine ⟨n, fun k => (ψ k).comp φ.rangeRestrict, m, ?_⟩
    have hstep : ∀ k, ((ψ k).comp φ.rangeRestrict) (m k) = ψ k (i k) := by
      intro k
      simp only [LinearMap.comp_apply]
      exact congrArg (ψ k) (Subtype.ext (hm k))
    simp only [hstep]
    exact hsum
  obtain ⟨n, g, m, hgm⟩ := key
  refine ⟨n, ∑ i, (g i).comp (LinearMap.proj i), fun r => ⟨fun i => r • m i, ?_⟩⟩
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    map_smul, smul_eq_mul, ← Finset.mul_sum, hgm, mul_one]

/-- DART `LOG_000343`: *"ring is Prüfer domain AND ring is commutative `===>` ring is commutative
AND ring is finitely pseudo-Frobenius on the left."*

**Handedness.** `PROP_000112` (Prüfer domain) and `PROP_000001` (commutative) both have side `0`
and are `SymmetricRingProperty`s.  `PROP_000079` (FPF) has side `2` ("on the left"), which is this
repo's `.left` directly (`.left := toPred R`; see the corrected note in `T417`'s docstring).

**Two redundancies.**  (1) The hypothesis "AND ring is commutative" is
redundant: `P112` is built with `SymmetricRingProperty.ofCommRingProperty`, so a Prüfer domain is
commutative by definition.  (2) Since `R` is commutative, `R ≃+* Rᵐᵒᵖ` and `P79.left R ↔
P79.right R`, so the sidedness of the conclusion carries no information either.

**Citation.** DART's chain is `LOG_000343 → CITE_000074 → PUB_000030` = C. Faith, "Subrings of
self-injective and FPF rings", in *Advances in Noncommutative Ring Theory*, Lecture Notes in Math.
951, Springer (1982) (`location: (page needed)`).  The standard
modern reference for "a commutative domain is FPF iff it is Prüfer" is Faith–Page, *FPF Ring
Theory*, LMS 88 (1984), Ch. 1, but that is **not** what DART cites.

**Mathematical content.**  Let `M` be finitely generated and faithful.  Faithfulness plus finite
generation over a domain gives an `m₀ : M` with zero annihilator, hence (localizing at `R⁰` and
clearing denominators on a generating set) a nonzero functional `φ : M →ₗ[R] R`
(`exists_dual_ne_zero_of_finite_faithful`).  Its range is a nonzero finitely generated ideal, so the
Prüfer hypothesis makes it projective, and a nonzero projective ideal of a domain has trace ideal
`R` (`Ideal.trace_eq_one_of_projective`).  Pulling that trace back along `φ` gives functionals
`g k : M →ₗ[R] R` and elements `m k` with `∑ k, g k (m k) = 1`, i.e. the surjection `Mⁿ ↠ R` that
`P79` asks for.  Note the textbook route (pass to the torsion-free quotient `M/tors M`, which
    over a
Prüfer domain is projective, hence a direct sum of invertible ideals) is *not* the one taken here:
a single functional suffices, which avoids needing "f.g. torsion-free over a Prüfer domain is
projective". -/
@[dart_ring_theorem]
theorem T343 : P112 R ∧ P1 R → P1 R ∧ P79.left R := by
  rintro ⟨hpruf, hcomm⟩
  exact ⟨hcomm, T343_left hpruf⟩

end DartLean
