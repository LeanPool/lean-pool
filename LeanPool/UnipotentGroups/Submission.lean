/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.UnipotentGroups.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open Polynomial TauCeti TensorProduct LeanPool.UnipotentGroups

public theorem problem_isIteratedGaExtension_of_unipotent.{u} :
    ∀ {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A] [IsAlgClosed k]
      [Algebra.FiniteType k A] [Algebra.Smooth k A] [ConnectedSpace (PrimeSpectrum A)],
      geometricallyUnipotentPointsCommHopfAlgProperty k (CommHopfAlgCat.of k A) →
      IsIteratedGaExtension k A :=
  isIteratedGaExtension_of_unipotent

public theorem problem_isIteratedGaExtension_of_isDomain.{u} :
    ∀ {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A] [IsAlgClosed k]
      [Algebra.FiniteType k A] [IsDomain A],
      geometricallyUnipotentPointsCommHopfAlgProperty k (CommHopfAlgCat.of k A) →
      IsIteratedGaExtension k A :=
  isIteratedGaExtension_of_isDomain

public theorem problem_isDomain_of_connectedSpace.{u} :
    ∀ (k : Type u) [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A] [IsAlgClosed k]
      [Algebra.FiniteType k A] [IsReduced A] [ConnectedSpace (PrimeSpectrum A)], IsDomain A :=
  isDomain_of_connectedSpace

public theorem problem_exists_addMod_of_unipotent.{u} :
    ∀ {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A] [IsAlgClosed k]
      [Algebra.FiniteType k A] [IsReduced A],
      geometricallyUnipotentPointsCommHopfAlgProperty k (CommHopfAlgCat.of k A) →
      ∀ {B : Type u} [CommRing B] [HopfAlgebra k B] (j : B →ₐc[k] A), ¬ Function.Surjective j →
      ∃ a ∈ addMod j, ∀ b, j b ≠ a :=
  exists_addMod_of_unipotent

public theorem problem_exists_saturated_step.{u} :
    ∀ {k : Type u} [Field k] {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B]
      [HopfAlgebra k B] {j : B →ₐc[k] A} [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A]
      [Algebra.FiniteType k B] [IsDomain (B ⊗[k] B)], Function.Injective j → Saturated j →
      ∀ {a₀ : A}, a₀ ∈ addMod j → (∀ b, j b ≠ a₀) →
      ∃ (a : A) (s : B ⊗[k] B) (has : defect (Bialgebra.comulAlgHom k A) a = sq j s)
        (hinj : Function.Injective (evX j a)),
          letI := polyHopf has hinj; Saturated (polyHom has hinj) :=
  exists_saturated_step

public theorem problem_exists_additive_relation.{u} :
    ∀ {k : Type u} [Field k] {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B]
      [HopfAlgebra k B] (j : B →ₐc[k] A), Function.Injective j → ∀ [IsAlgClosed k] [IsDomain A]
      [Algebra.FiniteType k A] [Algebra.FiniteType k B] (p : ℕ) [Fact p.Prime] [CharP k p] {c : A}
      {φ : B ⊗[k] B}, defect (Bialgebra.comulAlgHom k A) c = sq j φ → ∀ {P : B[X]}, P ≠ 0 →
      P.eval₂ (j : B →+* A) c = 0 →
      ∃ (m : ℕ) (γ : ℕ → k) (b : B), c ^ p ^ m + ∑ i ∈ Finset.range m, γ i • c ^ p ^ i = j b :=
  exists_additive_relation

public theorem problem_mem_range_of_isAlgebraic.{u} :
    ∀ {k : Type u} [Field k] {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B]
      [HopfAlgebra k B] (j : B →ₐc[k] A), Function.Injective j → ∀ [IsAlgClosed k] [IsDomain A]
      [Algebra.FiniteType k A] [Algebra.FiniteType k B] [CharZero k] {c : A} {φ : B ⊗[k] B},
      defect (Bialgebra.comulAlgHom k A) c = sq j φ → ∀ {P : B[X]}, P ≠ 0 →
      P.eval₂ (j : B →+* A) c = 0 → ∃ b, j b = c :=
  mem_range_of_isAlgebraic
