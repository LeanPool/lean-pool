/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CMHodgeStructures.ExteriorSignReduction
public import LeanPool.CMHodgeStructures.GaloisCMType
public import LeanPool.CMHodgeStructures.Pohlmann
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open LeanPool.CMHodgeStructures
open scoped TensorProduct

/-- **Pohlmann's criterion**: for a Hodge structure of weight one that is a direct sum of rank-one
CM Hodge structures, the complex span of the rational vectors of type `(p, p)` in the `2p`-th
exterior power is the span of the monomials balanced at every Galois conjugate. -/
public theorem problem_span_rational_exteriorPureSubspace :
    ∀ {U : Type*} [AddCommGroup U] [Module ℚ U] {H : WeightOneHodgeStructure U}
      (D : CMDecomposition H) (p : ℕ),
      Submodule.span ℂ {x | ∃ u : ⋀[ℚ]^(p + p) U,
          x = (1 : ℂ) ⊗ₜ[ℚ] u ∧ x ∈ H.exteriorPureSubspace p p} =
        D.orbitBalancedExteriorSubspace (p + p) :=
  CMDecomposition.span_rational_exteriorPureSubspace

/-- A rational vector is of type `(p, p)` if and only if it is supported on the monomials balanced
at every Galois conjugate. -/
public theorem problem_rational_mem_exteriorPureSubspace_iff :
    ∀ {U : Type*} [AddCommGroup U] [Module ℚ U] {H : WeightOneHodgeStructure U}
      (D : CMDecomposition H) (p : ℕ) (u : ⋀[ℚ]^(p + p) U),
      (1 : ℂ) ⊗ₜ[ℚ] u ∈ H.exteriorPureSubspace p p ↔
        (1 : ℂ) ⊗ₜ[ℚ] u ∈ D.orbitBalancedExteriorSubspace (p + p) :=
  CMDecomposition.rational_mem_exteriorPureSubspace_iff

/-- A monomial with a nonzero coefficient in a rational vector of type `(p, p)` is reduced by a
finite chain of four-factor relations between odd sign functions. -/
public theorem problem_rational_exterior_hodge_oddSwitchChain :
    ∀ {U : Type*} [AddCommGroup U] [Module ℚ U] {H : WeightOneHodgeStructure U}
      (D : CMDecomposition H) (p : ℕ) (u : ⋀[ℚ]^(p + p) U),
      (1 : ℂ) ⊗ₜ[ℚ] u ∈ H.exteriorPureSubspace p p → ∀ s : D.ExteriorIndex (p + p),
      (D.exteriorEmbeddingBasis (p + p)).repr
        ((1 : D.commonCoefficientField) ⊗ₜ[ℚ] u) s ≠ 0 →
      OddSwitchChain
        (fun i : Fin p => D.galoisOddSign (D.exteriorEmbeddingTuple (p + p) s (Fin.castAdd p i)))
        (fun i : Fin p =>
          (D.galoisOddSign (D.exteriorEmbeddingTuple (p + p) s (Fin.natAdd p i))).neg) :=
  CMDecomposition.rational_exterior_hodge_oddSwitchChain

/-- Every odd sign function on the Galois group of a Galois CM field is the CM type of a
polarized Hodge structure of weight one on the field. -/
public theorem problem_exists_polarized_hodgeStructure :
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K] [NumberField.IsCMField K]
      (v : OddSignPattern (fun g : Gal(K/ℚ) => CMCoefficientField.conjugation K * g)),
      ∃ (H : WeightOneHodgeStructure K) (h : RankOneCMAction K H),
        (∀ g, h.embeddingSign (CMCoefficientField.galoisEmbeddingEquiv K g) = v.val g) ∧
          Nonempty (WeightOnePolarization H) :=
  CMCoefficientField.exists_polarized_hodgeStructure
