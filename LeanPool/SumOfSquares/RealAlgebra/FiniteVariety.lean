/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Artinian.Module

/-!
# Nonnegativity on a finite variety

* `Algebra.exists_sum_mul_self_mul_of_forall_nonneg`: in a reduced commutative `ℝ`-algebra `R`
  of finite dimension, if `φ f ≥ 0` for every `ℝ`-algebra homomorphism `φ : R → ℝ` that is
  nonnegative on a set `G`, then `f = ∑ aᵢ² bᵢ` with every `bᵢ` equal to `1` or in `G`.

For `R = ℝ[x] ⧸ I`, with `I` a zero-dimensional radical ideal, this is Parrilo's theorem: a
polynomial nonnegative on the real points of the finite variety of `I` where the polynomials of `G`
are nonnegative is a sum of squares and of squares times elements of `G`, modulo `I`.

**Proof.** `R` is Artinian and reduced, so it is the finite product of its residue fields `R ⧸ m`
(`IsArtinianRing.equivPi`), each of finite dimension over `ℝ`. Such a field is isomorphic to `ℝ`
or to `ℂ` over `ℝ` (`Real.nonempty_algEquiv_or`: it embeds in `ℂ`, and `[ℂ : ℝ] = 2`). In a
factor isomorphic to `ℂ` every element is a square. A factor isomorphic to `ℝ` gives a
homomorphism `φ : R → ℝ`; there `f` is a square if `φ f ≥ 0`, and otherwise `φ g < 0` for some
`g ∈ G` by the hypothesis, and `f` is a square times `g`, as `φ f / φ g > 0`. Put these together
over the factors.
-/

@[expose] public section

namespace Algebra

/-- One factor: for an `ℝ`-algebra homomorphism `q` from `R` to a field of finite dimension over
`ℝ`, `q f` is a square times `q b` with `b` equal to `1` or in `G`. -/
private lemma exists_mul_self_mul_of_forall_nonneg {R F : Type*} [CommRing R] [Algebra ℝ R]
    [Field F] [Algebra ℝ F] [Module.Finite ℝ F] (q : R →ₐ[ℝ] F) {G : Set R} {f : R}
    (hf : ∀ φ : R →ₐ[ℝ] ℝ, (∀ g ∈ G, 0 ≤ φ g) → 0 ≤ φ f) :
    ∃ (c : F) (b : R), (b = 1 ∨ b ∈ G) ∧ q f = c * c * q b := by
  have : Algebra.IsAlgebraic ℝ F := Algebra.IsAlgebraic.of_finite ℝ F
  obtain h | h := Real.nonempty_algEquiv_or F
  · obtain ⟨e⟩ := h
    let φ : R →ₐ[ℝ] ℝ := (e : F →ₐ[ℝ] ℝ).comp q
    have hφ (x : R) : φ x = e (q x) := rfl
    by_cases hf0 : 0 ≤ φ f
    · refine ⟨e.symm √(φ f), 1, .inl rfl, e.injective ?_⟩
      rw [map_one, mul_one, map_mul, e.apply_symm_apply, Real.mul_self_sqrt hf0, hφ]
    · obtain ⟨g, hg, hφg⟩ : ∃ g ∈ G, φ g < 0 := by
        by_contra! h'
        exact hf0 (hf φ h')
      refine ⟨e.symm √(φ f / φ g), g, .inr hg, e.injective ?_⟩
      rw [map_mul, map_mul, e.apply_symm_apply,
        Real.mul_self_sqrt (div_nonneg_of_nonpos (not_le.1 hf0).le hφg.le), ← hφ, ← hφ,
        div_mul_cancel₀ _ hφg.ne]
  · obtain ⟨e⟩ := h
    obtain ⟨z, hz⟩ := IsAlgClosed.isSquare (e (q f))
    refine ⟨e.symm z, 1, .inl rfl, e.injective ?_⟩
    rw [map_one, mul_one, map_mul, e.apply_symm_apply, hz]

/-- In a reduced commutative `ℝ`-algebra of finite dimension, an element that is nonnegative under
every `ℝ`-algebra homomorphism to `ℝ` nonnegative on `G` is a sum of squares and of squares times
elements of `G`. -/
theorem exists_sum_mul_self_mul_of_forall_nonneg {R : Type*} [CommRing R] [Algebra ℝ R]
    [Module.Finite ℝ R] [IsReduced R] {G : Set R} {f : R}
    (hf : ∀ φ : R →ₐ[ℝ] ℝ, (∀ g ∈ G, 0 ≤ φ g) → 0 ≤ φ f) :
    ∃ (n : ℕ) (a b : Fin n → R), (∀ i, b i = 1 ∨ b i ∈ G) ∧ f = ∑ i, a i * a i * b i := by
  classical
  have : IsArtinianRing R := IsArtinianRing.of_finite ℝ R
  have : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  have key (m : MaximalSpectrum R) : ∃ (c : R ⧸ m.asIdeal) (b : R), (b = 1 ∨ b ∈ G) ∧
      Ideal.Quotient.mk m.asIdeal f = c * c * Ideal.Quotient.mk m.asIdeal b := by
    have := m.isMaximal
    let _ : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
    exact exists_mul_self_mul_of_forall_nonneg (Ideal.Quotient.mkₐ ℝ m.asIdeal) hf
  choose c b hb hc using key
  let a (m : MaximalSpectrum R) : R := (IsArtinianRing.equivPi R).symm (Pi.single m (c m))
  let e := Fintype.equivFin (MaximalSpectrum R)
  refine ⟨Fintype.card (MaximalSpectrum R), a ∘ e.symm, b ∘ e.symm, fun i ↦ hb _, ?_⟩
  change f = ∑ i, a (e.symm i) * a (e.symm i) * b (e.symm i)
  rw [e.symm.sum_comp (fun m ↦ a m * a m * b m)]
  apply (IsArtinianRing.equivPi R).injective
  funext m
  simp only [map_sum, map_mul, Finset.sum_apply, Pi.mul_apply, a, AlgEquiv.apply_symm_apply]
  rw [Fintype.sum_eq_single m fun x hx ↦ by simp [Pi.single_eq_of_ne hx.symm]]
  simpa using hc m

end Algebra
