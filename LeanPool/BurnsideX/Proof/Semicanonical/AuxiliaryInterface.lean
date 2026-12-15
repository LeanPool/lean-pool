/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.Equivalence
public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationInterface
public import Mathlib.Data.Quot

/-! # Auxiliary bounded-turn classes, operations and gated instance assembly

The carrier is the quotient of the paper's κ-band by bounded-turn equivalence,
κ=n/2+46. Its multiplication selects the independently proved simultaneous
realization of preparation/refinement. No Group instance is registered globally;
the assembler receives the independently proved laws of its explicit operations.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Canonical words of the prescribed rank and size modulo semicanonical turns. -/
def RankAuxiliaryClass (m n s : ℕ) : Type :=
  Quot (fun A B : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
    ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X} =>
      IsSemicanonicalTurnEquivalent n s A.val B.val)

/-- Send a bounded canonical representative to its auxiliary class. -/
def rankAuxiliaryClassOf {m : ℕ} (n s : ℕ)
    (A : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X}) : RankAuxiliaryClass m n s :=
  Quot.mk _ A

/-- Compatibility of multiplication on auxiliary classes with prepared products. -/
structure RankAuxiliaryMulRealizationHypotheses (m n s : ℕ)
    (mul : RankAuxiliaryClass m n s → RankAuxiliaryClass m n s →
      RankAuxiliaryClass m n s) : Prop where
  prepared_product : ∀ A B D : {X : FreeGroup (Fin m) //
      X ∈ canonicalWords n (s - 1) ∧ ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X},
    ∀ p₀ q₀ X C L Q R U V : FreeGroup (Fin m),
    RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 77)
      A.val B.val p₀ q₀ X C L Q R U V →
    Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15)) C D.val →
    mul (rankAuxiliaryClassOf n s A) (rankAuxiliaryClassOf n s B) =
      rankAuxiliaryClassOf n s D
  /-- The empty preparation/refinement case uses its actual normalized product. -/
  bounded_product : ∀ A B D : {X : FreeGroup (Fin m) //
      X ∈ canonicalWords n (s - 1) ∧ ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X},
    D.val = rankCanonicalForm n (s - 1) (A.val * B.val) →
    mul (rankAuxiliaryClassOf n s A) (rankAuxiliaryClassOf n s B) =
      rankAuxiliaryClassOf n s D

/-- The paper's prepared seam followed by high-turn refinement, on classes.
The left projection only totalizes parameters outside the independently proved
realization domain. On the ART domain the realization specification applies. -/
noncomputable def rankAuxiliaryMul {m : ℕ} (n s : ℕ)
    (A B : RankAuxiliaryClass m n s) : RankAuxiliaryClass m n s := by
  classical
  exact (if hex : ∃ mul : RankAuxiliaryClass m n s → RankAuxiliaryClass m n s →
      RankAuxiliaryClass m n s, RankAuxiliaryMulRealizationHypotheses m n s mul then
    Classical.choose hex else fun a _ => a) A B

/-- Invert a representative. Closure and respect for bounded equivalence prove
the expected class formula on the ART domain. Outside the inverse-closed domain
the same input class supplies a total extension. -/
noncomputable def rankAuxiliaryInv {m : ℕ} (n s : ℕ)
    (A : RankAuxiliaryClass m n s) : RankAuxiliaryClass m n s := by
  classical
  let representative := Quot.out A
  exact if h : representative.val⁻¹ ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) representative.val⁻¹ then
    rankAuxiliaryClassOf n s ⟨representative.val⁻¹, h⟩ else A

/-- The identity class is available after its representative is in the band.
This does not postulate a point of a possibly empty carrier. -/
def rankAuxiliaryOne {m : ℕ} (n s : ℕ)
    (hOne : (1 : FreeGroup (Fin m)) ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower (m := m) n s ((n : ℚ) / 2 + 46) 1) : RankAuxiliaryClass m n s :=
  rankAuxiliaryClassOf n s ⟨1, hOne⟩

/-- Explicit independently proved group laws; no sorried instance supplies
any of these fields. Product well-definedness is part of their source proof. -/
structure RankAuxiliaryOperationLaws (m n s : ℕ)
    (hOne : (1 : FreeGroup (Fin m)) ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower (m := m) n s ((n : ℚ) / 2 + 46) 1) : Prop where
  assoc : ∀ a b c : RankAuxiliaryClass m n s,
    rankAuxiliaryMul n s (rankAuxiliaryMul n s a b) c =
      rankAuxiliaryMul n s a (rankAuxiliaryMul n s b c)
  one_mul : ∀ a : RankAuxiliaryClass m n s,
    rankAuxiliaryMul n s (rankAuxiliaryOne n s hOne) a = a
  mul_one : ∀ a : RankAuxiliaryClass m n s,
    rankAuxiliaryMul n s a (rankAuxiliaryOne n s hOne) = a
  inv_mul_cancel : ∀ a : RankAuxiliaryClass m n s,
    rankAuxiliaryMul n s (rankAuxiliaryInv n s a) a = rankAuxiliaryOne n s hOne

/-- Assemble only after all explicit laws are proved; never registered globally. -/
@[instance_reducible]
noncomputable def rankAuxiliaryGroup {m : ℕ} (n s : ℕ)
    (hOne : (1 : FreeGroup (Fin m)) ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower (m := m) n s ((n : ℚ) / 2 + 46) 1)
    (laws : RankAuxiliaryOperationLaws m n s hOne) : Group (RankAuxiliaryClass m n s) where
  mul := rankAuxiliaryMul n s
  mul_assoc := laws.assoc
  one := rankAuxiliaryOne n s hOne
  one_mul := laws.one_mul
  mul_one := laws.mul_one
  inv := rankAuxiliaryInv n s
  inv_mul_cancel := laws.inv_mul_cancel

/-- Basic: the exact quotient equality criterion, conditional on the
independently proved equivalence laws. It does not prove those laws. -/
theorem rankAuxiliaryClassOf_eq_iff {m : ℕ} (n s : ℕ)
    (heq : Equivalence (fun A B : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X} =>
        IsSemicanonicalTurnEquivalent n s A.val B.val))
    (A B : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X}) :
    rankAuxiliaryClassOf n s A = rankAuxiliaryClassOf n s B ↔
      IsSemicanonicalTurnEquivalent n s A.val B.val := by
  exact @Quotient.eq _ ⟨_, heq⟩ A B

/-- Basic: every class has a representative. -/
theorem rankAuxiliaryClassOf_surjective {m : ℕ} (n s : ℕ) :
    Function.Surjective (rankAuxiliaryClassOf (m := m) n s) :=
  Quot.mk_surjective

/-- Basic defining identity-class equation. -/
theorem rankAuxiliaryOne_eq_class {m : ℕ} (n s : ℕ)
    (hOne : (1 : FreeGroup (Fin m)) ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower (m := m) n s ((n : ℚ) / 2 + 46) 1) :
    rankAuxiliaryOne n s hOne = rankAuxiliaryClassOf n s ⟨1, hOne⟩ := rfl

end BurnsideX.Proof
