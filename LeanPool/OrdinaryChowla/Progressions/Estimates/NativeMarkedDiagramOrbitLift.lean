/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.StrongRefiltrationReconstruction
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.LocalNiltestFixedNativePartners
public import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike

/-! # Top Quotient Orbits and Marked Maps -/

@[expose] public section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s d n : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d)
  (Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s + 1)) s n)
  (hQ : Q.filtration = D.filtration.quotientTop) {w : σ → ℕ}

/-- Project a polynomial orbit to the model obtained by removing the top layer. -/
noncomputable def topQuotientOrbit (g : D.filtration.realification.PolynomialOrbit w) :
    Q.filtration.realification.PolynomialOrbit w :=
  let q := D.filtration.realQuotientPolynomialOrbit
    (D.filtration.layerIdeal (s + 1)) (t := s) le_rfl g
  NilpotentLieFiltration.polynomialOrbitOfLog q.log (by rw [hQ]; exact q.adapted)

theorem topQuotientOrbit_eval (g : D.filtration.realification.PolynomialOrbit w) (x : σ → ℤ) :
    Q.filtration.realification.polynomialOrbitEval w x (D.topQuotientOrbit Q hQ g) =
      realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot)
        (lieQuotientMap (D.filtration.layerIdeal (s + 1)))
        (D.filtration.realification.polynomialOrbitEval w x g) := by
  exact D.filtration.realQuotientPolynomialOrbit_eval
    (D.filtration.layerIdeal (s + 1)) (t := s) le_rfl g x

theorem topQuotientOrbit_cyclicOrbitPoint
    (g : D.filtration.realification.PolynomialOrbit w) (N : ℕ) (x : σ → ZMod N) :
    Q.cyclicOrbitPoint (D.topQuotientOrbit Q hQ g) N x =
      (QuotientGroup.mk (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot)
        (lieQuotientMap (D.filtration.layerIdeal (s + 1)))
        (D.filtration.realification.polynomialOrbitEval w (fun i => ((x i).val : ℤ)) g)) :
          Q.Space) := by
  exact congrArg (QuotientGroup.mk : Q.RealGroup → Q.Space)
    (D.topQuotientOrbit_eval Q hQ g (fun i => ((x i).val : ℤ)))

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup NilpotentLieFiltration VectorPolynomial
open scoped TensorProduct

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s d n : ℕ}
    (D : RationalFilteredNilmanifold L (s + 1) d)
    (Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s + 1)) s n)
    (hQ : Q.filtration = D.filtration.quotientTop) {w : σ → ℕ}

theorem topQuotientOrbit_surjective :
    Function.Surjective (D.topQuotientOrbit Q hQ (w := w)) := by
  intro q
  let φ := realLieHomToRat
    (realificationLieHom (lieQuotientMap (D.filtration.layerIdeal (s + 1))))
  have hf : ∀ j, ∀ x ∈ D.filtration.realification.layer j,
      φ x ∈ Q.filtration.realification.layer j := by
    intro j x hx
    rw [hQ]
    exact D.filtration.realQuotientStep_mem_layer
      (D.filtration.layerIdeal (s + 1)) (t := s) le_rfl hx
  have hsurj : ∀ j, ∀ y ∈ Q.filtration.realification.layer j,
      ∃ x ∈ D.filtration.realification.layer j, φ x = y := by
    intro j y hy
    rw [hQ] at hy
    change y ∈ ((D.filtration.layer j).map
      (lieQuotientMap (D.filtration.layerIdeal (s + 1))).toLinearMap).baseChange ℝ at hy
    rw [realification_map] at hy
    exact hy
  obtain ⟨p, hp⟩ := D.filtration.realification.filteredPolynomialMap_surjective
    Q.filtration.realification φ hf w hsurj
    ⟨q.log, (Q.filtration.realification.mem_adaptedSubmodule w q.log).mpr q.adapted⟩
  let g : D.filtration.realification.PolynomialOrbit w :=
    polynomialOrbitOfLog p.val
      ((D.filtration.realification.mem_adaptedSubmodule w p.val).mp p.property)
  refine ⟨g, ?_⟩
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change VectorPolynomial.map φ.toLinearMap p.val = q.log
  exact congrArg Subtype.val hp

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

variable {L M ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s d f nE nF : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d)
  (Fmark : RationalFilteredNilmanifold M (s + 1) f)
  (φ : L →ₗ⁅ℚ⁆ M)
  (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
  (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
  (E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nE)
  (hE : E.filtration = D.filtration.gradedRefiltration W)
  (EF : RationalFilteredNilmanifold
    (Fmark.filtration.gradedRefiltrationSubalgebra
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
  (hEF : EF.filtration = Fmark.filtration.gradedRefiltration
    (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))

include hE hEF

theorem refilteredMarkedMap_mem_layer (j : ℕ)
    (x : D.filtration.gradedRefiltrationSubalgebra W) (hx : x ∈ E.filtration.layer j) :
    D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W x ∈ EF.filtration.layer j := by
  rw [hE] at hx
  rw [hEF]
  exact D.filtration.gradedRefiltrationMap_mem_layer Fmark.filtration φ hφ W j x hx

theorem refilteredMarkedMap_layer_surjective
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.filtration.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis b ω hD) ω W.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (j : ℕ) (y : Fmark.filtration.gradedRefiltrationSubalgebra
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))
    (hy : y ∈ EF.filtration.layer j) :
    ∃ x ∈ E.filtration.layer j,
      D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W x = y := by
  rw [hEF] at hy
  obtain ⟨x, hx, heq⟩ := D.filtration.gradedRefiltrationMap_layer_surjective
    Fmark.filtration b ω hD c ν hF φ hφ W hW hsurj j y hy
  exact ⟨x, by rwa [hE], heq⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s d e n : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d)
  (E : RationalFilteredNilmanifold M (s + 1) e)
  (φ : L →ₗ⁅ℚ⁆ M)
  (Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s + 1)) s n)

/-- Pair of cosets determined by top projection and the chosen marking map. -/
noncomputable def markedTopQuotientDiagram (x : D.RealGroup) : Q.Space × E.Space :=
  (QuotientGroup.mk (realificationMap
    (hnil := D.filtration.lowerCentralSeries_eq_bot)
    (hM := Q.filtration.lowerCentralSeries_eq_bot)
    (lieQuotientMap (D.filtration.layerIdeal (s + 1))) x),
   QuotientGroup.mk (realificationMap
    (hnil := D.filtration.lowerCentralSeries_eq_bot)
    (hM := E.filtration.lowerCentralSeries_eq_bot) φ x))

end Erdos3.RationalFilteredNilmanifold

end

end OAI
