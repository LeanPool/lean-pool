/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P95.Def
public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Principal injectivity via annihilators

This file proves the annihilator characterization of principal injectivity — Nicholson–Yousif,
*Quasi-Frobenius Rings*, Cambridge Tracts in Mathematics 158 (2003), **Lemma 5.1, p. 96**, whose
equivalent conditions (for a *right* P-injective ring, in the book's handedness) are

1. `R` is right P-injective;
2. `l(r(a)) = Ra` for all `a`;
3. `r(a) ⊆ r(b)` implies `Rb ⊆ Ra`;
5. every `R`-linear `γ : aR → R` satisfies `γ a ∈ Ra`.

This repo formalizes DART's one-sided properties left-handedly (`P95` extends maps out of the
*left* ideal `Ra`), so everything below is the left-right mirror of the book's statement: the
annihilator identity mirrors to `r(l(a)) = aR`.

This is step 1 of the proof skeleton of `T417` (Rutter's theorem: a P-injective ring with the
corresponding chain condition on annihilators is artinian on the other side); it is the only step
of that skeleton that is self-contained enough to formalize against current Mathlib.

Right multiplication by `c`, as an endomorphism of `R` as a *left* module over itself, is
Mathlib's `LinearMap.mulRight R c` — its `IsScalarTower R A A` hypothesis is designed to allow
exactly the noncommutative case `A := R` used here. -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- A left `R`-linear endomorphism of `R` is right multiplication by its value at `1`. -/
theorem eq_mulRight_one (g : R →ₗ[R] R) : g = LinearMap.mulRight R (g 1) :=
  LinearMap.ext_ring (by simp)

/-- The principal left ideal `Ra` is the range of right multiplication by `a`. -/
theorem range_mulRight (a : R) : LinearMap.range (LinearMap.mulRight R a) = Ideal.span {a} := by
  ext x
  simp [Submodule.mem_span_singleton, eq_comm]

/-- **Lemma 5.1 ((1) ↔ (3) ↔ (5)), Nicholson–Yousif, *Quasi-Frobenius Rings*, p. 96**, mirrored
to the left-handed convention: maps out of the principal left ideal `Ra` extend to `R` if and only
if `r(l a) ⊆ aR`, i.e. every `b` annihilated on the left by everything that annihilates `a` on the
left already lies in `aR`. -/
theorem extends_span_singleton_iff (a : R) :
    (∀ f : (Ideal.span {a} : Ideal R) →ₗ[R] R, IdealHomExtension.Extends f) ↔
      ∀ b : R, (∀ x : R, x * a = 0 → x * b = 0) → ∃ c : R, b = a * c := by
  have ha : a ∈ (Ideal.span {a} : Ideal R) := Ideal.subset_span rfl
  constructor
  · intro h b hb
    -- `l(a) ⊆ l(b)` says exactly that `· * b` kills the kernel of `· * a`, so it factors
    -- through `R ⧸ l(a) ≃ₗ Ra`, giving a map `f : Ra →ₗ[R] R` with `f (x * a) = x * b`.
    have hker : LinearMap.ker (LinearMap.mulRight R a) ≤ LinearMap.ker (LinearMap.mulRight R b) :=
      fun x hx => hb x hx
    set f : (Ideal.span {a} : Ideal R) →ₗ[R] R :=
      (LinearMap.ker (LinearMap.mulRight R a)).liftQ (LinearMap.mulRight R b) hker ∘ₗ
        ((LinearMap.mulRight R a).quotKerEquivRange.symm : _ →ₗ[R] _) ∘ₗ
        (LinearEquiv.ofEq _ _ (range_mulRight a).symm).toLinearMap with hf
    obtain ⟨g, hg⟩ := h f
    refine ⟨g 1, ?_⟩
    have h1 : f ⟨a, ha⟩ = b := by
      have hmem : LinearMap.mulRight R a 1 ∈ LinearMap.range (LinearMap.mulRight R a) := ⟨1, rfl⟩
      have he : (LinearEquiv.ofEq _ _ (range_mulRight a).symm) ⟨a, ha⟩
          = ⟨LinearMap.mulRight R a 1, hmem⟩ := Subtype.ext (by simp)
      simp only [hf, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply, he,
        LinearMap.quotKerEquivRange_symm_apply_image]
      simp
    rw [← h1, ← hg a ha, eq_mulRight_one g]
    simp
  · intro h f
    have hb : ∀ x : R, x * a = 0 → x * f ⟨a, ha⟩ = 0 := by
      intro x hx
      have hxa : (x : R) • (⟨a, ha⟩ : (Ideal.span {a} : Ideal R)) = 0 :=
        Subtype.ext (by simpa [smul_eq_mul] using hx)
      have hsmul := f.map_smul x ⟨a, ha⟩
      rw [hxa, map_zero] at hsmul
      simpa [smul_eq_mul] using hsmul.symm
    obtain ⟨c, hc⟩ := h (f ⟨a, ha⟩) hb
    refine ⟨LinearMap.mulRight R c, fun x hx => ?_⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [show f ⟨r • a, hx⟩ = r * (a * c) from by
      rw [show (⟨r • a, hx⟩ : (Ideal.span {a} : Ideal R)) = r • ⟨a, ha⟩ from rfl, map_smul,
        smul_eq_mul, hc]]
    simp [smul_eq_mul, mul_assoc]

/-- `P95` (principal injectivity, left-handed) is equivalent to the annihilator identity
`r(l a) = aR` for every `a` — Nicholson–Yousif, *Quasi-Frobenius Rings*, Lemma 5.1 (1) ↔ (2),
p. 96, mirrored. -/
theorem P95_iff (R : Type u) [Ring R] :
    P95.left R ↔ ∀ a b : R, (∀ x : R, x * a = 0 → x * b = 0) → ∃ c : R, b = a * c :=
  forall_congr' fun a => extends_span_singleton_iff a

/-! ## Consequences

A left self-injective ring is in particular left P-injective, so the annihilator identity
`r(l(a)) = aR` — which several files previously re-derived from Baer's criterion by hand — is
just `P95_iff` applied through `pInjective_of_injective`. -/

/-- **A left self-injective ring is left P-injective.** Baer's criterion extends a map out of
*any* left ideal, in particular out of `R ∙ a`; `Module.Baer` is literally
`IdealHomExtension.Extends` quantified over all ideals. -/
theorem pInjective_of_injective (h : Module.Injective R R) : P95.left R :=
  fun a f => Module.Baer.of_injective h (Ideal.span {a}) f

/-- **The elementwise double-annihilator identity `r(l(a)) ⊆ aR` for a left self-injective ring**:
if everything that kills `a` on the left kills `b` on the left, then `b ∈ aR`.

This is `P95_iff` fed through `pInjective_of_injective`; self-injectivity is far more than the
statement needs. -/
theorem exists_eq_mul_of_leftAnn_le (inj : Module.Injective R R) {a b : R}
    (hab : ∀ x : R, x * a = 0 → x * b = 0) : ∃ c : R, b = a * c :=
  (P95_iff R).mp (pInjective_of_injective inj) a b hab

/-- `r(l(a)) = aR` in a left self-injective ring, as an iff: `b` is annihilated by every left
annihilator of `a` exactly when `b` is a right multiple of `a`. -/
theorem leftAnn_le_iff_exists_eq_mul (inj : Module.Injective R R) {a b : R} :
    (∀ x : R, x * a = 0 → x * b = 0) ↔ ∃ c : R, b = a * c := by
  refine ⟨exists_eq_mul_of_leftAnn_le inj, ?_⟩
  rintro ⟨c, rfl⟩ x hx
  rw [← mul_assoc, hx, zero_mul]

/-- **In a Dedekind-finite left P-injective ring, an element with zero left annihilator is a
unit.**

`P95_iff` at `b := 1` gives `1 = x * c` directly; Dedekind finiteness upgrades that one-sided
inverse to a genuine unit. -/
theorem isUnit_of_leftAnn_eq_bot (hdf : IsDedekindFiniteMonoid R) (hpi : P95.left R) {x : R}
    (hx : ∀ y : R, y * x = 0 → y = 0) : IsUnit x := by
  obtain ⟨c, hc⟩ := (P95_iff R).mp hpi x 1 (fun y hy => by rw [hx y hy, zero_mul])
  exact ⟨⟨x, c, hc.symm, hdf.mul_eq_one_symm hc.symm⟩, rfl⟩

end DartLean
