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

public import LeanPool.SumOfSquares.RealAlgebra.Embedding
public import LeanPool.SumOfSquares.RealAlgebra.Ultrapower
public import LeanPool.SumOfSquares.RealAlgebra.Cut

/-!
# Transfer from a real closure of a simple transcendental extension

* `Subfield.exists_eval_of_isAlgebraic_adjoin`: let `S` be a real closed subfield of a real closed
  ordered field `M` and `t ∈ M` transcendental over `S`. A finite system of polynomial
  inequalities `p ≥ 0` and equations `q = 0` over `S`, with a solution in `M` whose coordinates are
  algebraic over `S⟮t⟯`, has a solution in `S`.

**Proof.** Realize the cut of `t` over `S` by a germ `t'` of an ultrapower `U` of `S`
(`Filter.Germ.exists_ultrafilter_cut`); `U` is real closed (`Filter.Germ.isRealClosed`). The cut
gives a strictly monotone ring hom `S⟮t⟯ → U` over `S`
(`IsRealClosed.exists_strictMono_adjoin_of_cut`). The coordinates of the solution generate a finite
extension of `S⟮t⟯`, which is `S⟮t⟯⟮α⟯` for a primitive element `α`, and the ring hom extends to it
(`IsRealClosed.exists_strictMono_extend_adjoin`).
The image of the solution solves the system in `U`, hence in `S`
(`Filter.Germ.exists_eval_of_eval_germ`).
-/

@[expose] public section

open MvPolynomial

namespace Subfield

namespace OneTranscendental

/-- Finitely many algebraic elements lie in a simple algebraic extension (primitive element
theorem). -/
private theorem exists_adjoin_simple {E M : Type*} [Field E] [CharZero E] [Field M] [Algebra E M]
    {m : ℕ} (ξ : Fin m → M) (hξ : ∀ i, IsAlgebraic E (ξ i)) :
    ∃ α : M, IsAlgebraic E α ∧ ∀ i, ξ i ∈ IntermediateField.adjoin E {α} := by
  let K := IntermediateField.adjoin E (Set.range ξ)
  have : FiniteDimensional E K := IntermediateField.finiteDimensional_adjoin <| by
    rintro _ ⟨i, rfl⟩
    exact (hξ i).isIntegral
  obtain ⟨α, hα⟩ := Field.exists_primitive_element E K
  have hK : IntermediateField.adjoin E {(α : M)} = K := by
    rw [← IntermediateField.lift_adjoin_simple, hα, IntermediateField.lift_top]
  refine ⟨α, IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic α), fun i => ?_⟩
  rw [hK]
  exact IntermediateField.subset_adjoin E _ ⟨i, rfl⟩

section Transport

variable {M U : Type*} [Field M] [Field U]
  (S : Subfield M) {E : Subfield M} (hSE : S ≤ E) (K : IntermediateField E M) (ψ : K →+* U)
  (j : S →+* U) (hj : ∀ c : S, ψ (algebraMap E K (Subfield.inclusion hSE c)) = j c) {m : ℕ}
  (ξ : Fin m → M) (hξ : ∀ i, ξ i ∈ K)

/-- The ring hom `S → K` through `E`. -/
private def incl : S →+* K := (algebraMap E K).comp (Subfield.inclusion hSE)

include hj in
/-- Evaluating at `ξ` in `K` and applying `ψ` is evaluating at the image of `ξ` over `j`. -/
private theorem eval₂_incl (p : MvPolynomial (Fin m) S) :
    ((eval₂ (incl S hSE K) (fun i => ⟨ξ i, hξ i⟩) p : K) : M) = aeval ξ p ∧
      ψ (eval₂ (incl S hSE K) (fun i => ⟨ξ i, hξ i⟩) p) = eval₂ j (fun i => ψ ⟨ξ i, hξ i⟩) p := by
  have hψj : ψ.comp (incl S hSE K) = j := RingHom.ext hj
  constructor
  · rw [aeval_def]
    change algebraMap K M (eval₂ (incl S hSE K) (fun i => ⟨ξ i, hξ i⟩) p) = _
    rw [eval₂_comp_left]
    rfl
  · rw [eval₂_comp_left, hψj]
    rfl

include hj in
/-- A strictly monotone `ψ` transports inequalities `aeval ξ p ≥ 0`. -/
private theorem eval₂_nonneg_of_aeval_nonneg [LinearOrder M] [LinearOrder U]
    (hψ : StrictMono ψ)
    {P : Finset (MvPolynomial (Fin m) S)} (hP : ∀ p ∈ P, 0 ≤ aeval ξ p) :
    ∀ p ∈ P, 0 ≤ eval₂ j (fun i => ψ ⟨ξ i, hξ i⟩) p := by
  intro p hp
  obtain ⟨h₁, h₂⟩ := eval₂_incl S hSE K ψ j hj ξ hξ p
  rw [← h₂, ← map_zero ψ]
  refine hψ.monotone ?_
  have := hP p hp
  rw [← h₁] at this
  exact_mod_cast this

include hj in
/-- A ring hom `ψ` transports equations `aeval ξ q = 0`. -/
private theorem eval₂_eq_zero_of_aeval_eq_zero {Q : Finset (MvPolynomial (Fin m) S)}
    (hQ : ∀ q ∈ Q, aeval ξ q = 0) : ∀ q ∈ Q, eval₂ j (fun i => ψ ⟨ξ i, hξ i⟩) q = 0 := by
  intro q hq
  obtain ⟨h₁, h₂⟩ := eval₂_incl S hSE K ψ j hj ξ hξ q
  have h₀ : eval₂ (incl S hSE K) (fun i => ⟨ξ i, hξ i⟩) q = 0 :=
    Subtype.ext ((h₁.trans (hQ q hq)).trans rfl)
  rw [← h₂, h₀, map_zero]

end Transport

end OneTranscendental

open OneTranscendental

/-- A finite system over a real closed subfield `S`, with a solution in the real closed field `M`
whose coordinates are algebraic over `S⟮t⟯` for a transcendental `t`, has a solution in `S`. -/
theorem exists_eval_of_isAlgebraic_adjoin {M : Type*} [Field M] [LinearOrder M]
    [IsStrictOrderedRing M] [IsRealClosed M] (S : Subfield M) [IsRealClosed S] {t : M}
    (ht : Transcendental S t) {m : ℕ} {P Q : Finset (MvPolynomial (Fin m) S)} (ξ : Fin m → M)
    (hξ : ∀ i, IsAlgebraic (IntermediateField.adjoin S {t}).toSubfield (ξ i))
    (hP : ∀ p ∈ P, 0 ≤ aeval ξ p) (hQ : ∀ q ∈ Q, aeval ξ q = 0) :
    ∃ y : Fin m → S, (∀ p ∈ P, 0 ≤ eval y p) ∧ ∀ q ∈ Q, eval y q = 0 := by
  obtain ⟨φ, s, hs⟩ := Filter.Germ.exists_ultrafilter_cut {a : S | (a : M) < t}
    (fun a b hb hab => lt_trans (by exact_mod_cast hab) hb)
  have := Filter.Germ.isRealClosed (F := S) φ
  let j := Filter.Germ.constRingHom (F := S) (φ : Filter (Finset S))
  have hcut : ∀ a : S, (a : M) < t ↔ j a < (s : Filter.Germ (φ : Filter (Finset S)) S) :=
    fun a => ⟨(hs a).1, fun h => by_contra fun ha => lt_asymm h ((hs a).2 ha)⟩
  have hne : ∀ a : S, j a ≠ (s : Filter.Germ (φ : Filter (Finset S)) S) := fun a => by
    by_cases ha : (a : M) < t
    · exact ((hs a).1 ha).ne
    · exact ((hs a).2 ha).ne'
  obtain ⟨φ₀, hφ₀, hφ₀j⟩ := IsRealClosed.exists_strictMono_adjoin_of_cut S ht j hcut hne
  obtain ⟨α, hα, hξα⟩ := exists_adjoin_simple ξ hξ
  obtain ⟨ψ, hψ, hψφ₀⟩ := IsRealClosed.exists_strictMono_extend_adjoin _ φ₀ hφ₀ hα
  have hSE : S ≤ (IntermediateField.adjoin S {t}).toSubfield := fun x hx =>
    (IntermediateField.adjoin S {t}).algebraMap_mem ⟨x, hx⟩
  have hj : ∀ c : S, ψ (algebraMap _ _ (Subfield.inclusion hSE c)) = j c := fun c =>
    (hψφ₀ _).trans (hφ₀j c)
  exact Filter.Germ.exists_eval_of_eval_germ φ _
    (eval₂_nonneg_of_aeval_nonneg S hSE _ ψ j hj ξ hξα hψ hP)
    (eval₂_eq_zero_of_aeval_eq_zero S hSE _ ψ j hj ξ hξα hQ)

end Subfield
