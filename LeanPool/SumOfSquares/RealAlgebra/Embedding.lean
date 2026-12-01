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

public import LeanPool.SumOfSquares.RealAlgebra.RealClosed
public import LeanPool.SumOfSquares.RealAlgebra.Sturm
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Extending order embeddings into real closed fields

* `IsRealClosed.exists_strictMono_extend_adjoin`: let `E` be a subfield of a real closed ordered
  field `M` and `φ : E →+* U` a strictly monotone ring hom into a real closed ordered field. For
  `α ∈ M` algebraic over `E`, `φ` extends to a strictly monotone ring hom on `E⟮α⟯`.

**Proof** (the classical argument, as in Lang's *Algebra*, XI §2). Make `U` an `E`-algebra by
`φ`. A finite-dimensional intermediate field `K` of `M / E` embeds into `U` over `E`
(`IsRealClosed.Embedding.nonempty_algHom`): by the primitive element theorem `K = E⟮γ⟯`, and the
minimal polynomial of `γ` has a root in `M`, hence one in `U`
(`Polynomial.exists_isRoot_map_of_exists_isRoot`). There are finitely many `E`-embeddings of
`L = E⟮α⟯` into `U`. If none sent positive elements to positive ones, each `σ` would send some
positive `b_σ ∈ L` to a nonpositive element. Adjoin the square roots `√b_σ ∈ M` to `L`: the
restriction to `L` of an embedding of the result is one of the `σ`, yet sends every
`b_σ = (√b_σ)²` to a square, so `σ b_σ = 0`, a contradiction
(`IsRealClosed.Embedding.exists_algHom_pos`). An injective ring hom that sends positive elements
to positive ones is strictly monotone.
-/

@[expose] public section

namespace IsRealClosed

open IntermediateField Polynomial

namespace Embedding

variable {M U : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [IsRealClosed M]
  [Field U] [LinearOrder U] [IsStrictOrderedRing U] [IsRealClosed U]

/-- A finite-dimensional intermediate field of `M / E` embeds into `U` over `E`. -/
theorem nonempty_algHom (E : Subfield M) [Algebra E U] (hφ : StrictMono (algebraMap E U))
    (K : IntermediateField E M) [FiniteDimensional E K] : Nonempty (K →ₐ[E] U) := by
  let pb := Field.powerBasisOfFiniteOfSeparable E K
  obtain ⟨y, hy⟩ := Polynomial.exists_isRoot_map_of_exists_isRoot (algebraMap E M)
    (fun _ _ h => h) (algebraMap E U) hφ (p := minpoly E pb.gen)
    ⟨(pb.gen : M), by
      rw [IsRoot, ← eval₂_eq_eval_map, ← aeval_def]
      exact (aeval_algebraMap_apply M pb.gen _).trans (by rw [minpoly.aeval, map_zero])⟩
  exact ⟨pb.lift y (by rwa [IsRoot, ← eval₂_eq_eval_map, ← aeval_def] at hy)⟩

/-- For finitely many positive elements `b i` of a finite-dimensional intermediate field `L` of
`M / E`, some `E`-embedding of `L` into `U` sends every `b i` to a nonnegative element. -/
theorem exists_algHom_nonneg (E : Subfield M) [Algebra E U] (hφ : StrictMono (algebraMap E U))
    (L : IntermediateField E M) [FiniteDimensional E L] {ι : Type*} [Finite ι] (b : ι → L)
    (hb : ∀ i, 0 < b i) : ∃ σ : L →ₐ[E] U, ∀ i, 0 ≤ σ (b i) := by
  choose r hr using fun i => (nonneg_iff_isSquare (x := (b i : M))).1 (hb i).le
  have hint : ∀ x ∈ Set.range r, IsIntegral E x := by
    rintro _ ⟨i, rfl⟩
    refine IsIntegral.of_pow two_pos ?_
    rw [sq, ← hr i]
    exact (IntermediateField.isIntegral_iff).1 (Algebra.IsIntegral.isIntegral (b i))
  have := finiteDimensional_adjoin hint
  let K := L ⊔ adjoin E (Set.range r)
  have hLK : L ≤ K := le_sup_left
  have hrK : ∀ i, r i ∈ K := fun i =>
    (le_sup_right : adjoin E (Set.range r) ≤ K) (subset_adjoin E _ ⟨i, rfl⟩)
  obtain ⟨τ⟩ := nonempty_algHom E hφ K
  refine ⟨τ.comp (inclusion hLK), fun i => ?_⟩
  have : inclusion hLK (b i) = ⟨r i, hrK i⟩ * ⟨r i, hrK i⟩ := Subtype.ext (hr i)
  rw [AlgHom.comp_apply, this, map_mul]
  exact mul_self_nonneg _

/-- Some `E`-embedding of a finite-dimensional intermediate field `L` of `M / E` into `U` sends
positive elements to positive elements. -/
theorem exists_algHom_pos (E : Subfield M) [Algebra E U] (hφ : StrictMono (algebraMap E U))
    (L : IntermediateField E M) [FiniteDimensional E L] :
    ∃ σ : L →ₐ[E] U, ∀ x, 0 < x → 0 < σ x := by
  by_contra! h
  choose b hb hσb using h
  obtain ⟨σ, hσ⟩ := exists_algHom_nonneg E hφ L b hb
  exact (hb σ).ne' ((map_eq_zero σ).1 ((hσb σ).antisymm (hσ σ)))

end Embedding

/-- **Extension of order embeddings to an algebraic element.** A strictly monotone ring hom from a
subfield `E` of a real closed ordered field `M` into a real closed ordered field `U` extends to a
strictly monotone ring hom on `E⟮α⟯`, for every `α ∈ M` algebraic over `E`. -/
theorem exists_strictMono_extend_adjoin {M U : Type*} [Field M] [LinearOrder M]
    [IsStrictOrderedRing M] [IsRealClosed M] [Field U] [LinearOrder U] [IsStrictOrderedRing U]
    [IsRealClosed U] (E : Subfield M) (φ : E →+* U) (hφ : StrictMono φ) {α : M}
    (hα : IsAlgebraic E α) :
    ∃ ψ : IntermediateField.adjoin E {α} →+* U,
      StrictMono ψ ∧ ∀ c : E, ψ (algebraMap E _ c) = φ c := by
  let _ : Algebra E U := φ.toAlgebra
  have := adjoin.finiteDimensional hα.isIntegral
  obtain ⟨σ, hσ⟩ := Embedding.exists_algHom_pos E hφ (adjoin E {α})
  refine ⟨σ.toRingHom, fun x y hxy => ?_, fun c => σ.commutes c⟩
  have h : (0 : adjoin E {α}) < y - x := by
    change (0 : M) < (y : M) - (x : M)
    exact sub_pos.2 hxy
  have := hσ _ h
  rw [map_sub, sub_pos] at this
  exact this

end IsRealClosed
