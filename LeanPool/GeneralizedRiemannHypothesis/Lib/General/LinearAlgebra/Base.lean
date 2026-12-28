/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.AffineMonoid.Basic
public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.Algebra.LieRinehartAlgebra.Defs
public import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
public import Mathlib.Algebra.Order.Group.Cone
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Algebra.Ring.CentroidHom
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
public import Mathlib.Data.FinEnum
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.LittleWedderburn
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
public import Mathlib.Topology.Connected.Separation

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).
-- `adjugate_fin_succ_eq_det_submatrix'` adapts `Matrix.adjugate_fin_succ_eq_det_submatrix` from
-- `Mathlib/LinearAlgebra/Matrix/Adjugate.lean`.
-- `charpoly_fromBlocks_zero₂₁'` adapts `Matrix.charpoly_fromBlocks_zero₂₁` from
-- `Mathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean`.
-- `det_fromBlocks_one₁₁'` adapts `Matrix.det_fromBlocks_one₁₁` from
-- `Mathlib/LinearAlgebra/Matrix/SchurComplement.lean`.
-- `det_fromBlocks_one₂₂'` adapts `Matrix.det_fromBlocks_one₂₂` from
-- `Mathlib/LinearAlgebra/Matrix/SchurComplement.lean`.
-- `det_fromBlocks_zero₁₂'` adapts `Matrix.det_fromBlocks_zero₁₂` from
-- `Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean`.
-- `det_fromBlocks_zero₂₁'` adapts `Matrix.det_fromBlocks_zero₂₁` from
-- `Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean`.
-- `det_kronecker'` adapts `Matrix.det_kronecker` from
-- `Mathlib/LinearAlgebra/Matrix/Kronecker.lean`.
-- `det_succ_column'` adapts `Matrix.det_succ_column` from
-- `Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean`.
-- `det_succ_column_zero'` adapts `Matrix.det_succ_column_zero` from
-- `Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean`.
-- `det_succ_row'` adapts `Matrix.det_succ_row` from
-- `Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean`.
-- `det_succ_row_zero'` adapts `Matrix.det_succ_row_zero` from
-- `Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean`.
-- `det_vandermonde_ne_zero_iff'` adapts `Matrix.det_vandermonde_ne_zero_iff` from
-- `Mathlib/LinearAlgebra/Vandermonde.lean`.
-- `fromBlocks_one'` adapts `Matrix.fromBlocks_one` from `Mathlib/Data/Matrix/Block.lean`.
-- `inv_fromBlocks_zero₂₁_of_isUnit_iff'` adapts `Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff` from
-- `Mathlib/LinearAlgebra/Matrix/SchurComplement.lean`.
-- `isUnit_fromBlocks_zero₁₂'` adapts `Matrix.isUnit_fromBlocks_zero₁₂` from
-- `Mathlib/LinearAlgebra/Matrix/SchurComplement.lean`.
-- `isUnit_fromBlocks_zero₂₁'` adapts `Matrix.isUnit_fromBlocks_zero₂₁` from
-- `Mathlib/LinearAlgebra/Matrix/SchurComplement.lean`.
-- `twoBlockTriangular_det₀` adapts `Matrix.twoBlockTriangular_det` from
-- `Mathlib/LinearAlgebra/Matrix/Block.lean`.

/-! General lemmas of linear algebra and matrices (textbook or folklore).

This file: Instance priorities, shortcut instances, simp set-up; Mathlib matrix lemmas restated with
classical decidability. -/

@[expose] public section

namespace GRH

/-- The proposition that α is empty, that is, has no elements; a synonym for `IsEmpty α`. -/
def IsVoid := IsEmpty
lemma isEmpty_iff_isVoid α : IsEmpty α ↔ IsVoid α := .rfl
attribute [scoped simp 1001] isEmpty_iff_isVoid
attribute [scoped instance 20] MonTypeEquivalenceMon.monMonoid
  CommMonTypeEquivalenceCommMon.commMonCommMonoid GrpTypeEquivalenceGrp.grpGroup
  IsPurelyInseparable.isIntegral NonUnitalNonAssocSemiring.toAddCommMonoid
  IsDedekindDomain.toIsDomain SetLike.GradeZero.instCommSemiring SetLike.GradeZero.instMonoid
  SetLike.GradeZero.instSemiring SetLike.GradeZero.instRing SetLike.GradeZero.instCommRing
  SetLike.GradeZero.instCommMonoid MulSemiringAction.toDistribMulAction AddQuantale.instAddLeftMono
  AddQuantale.instAddRightMono LieAdmissibleAlgebra.toModule RightPreLieAlgebra.toModule
  LeftPreLieAlgebra.toModule LieAlgebra.toModule LieRing.toAddCommGroup
  Action.FintypeCat.instMulActionObjFiniteOf NonarchimedeanRing.toIsTopologicalRing
  NonarchimedeanAddGroup.toIsTopologicalAddGroup LieRinehartAlgebra.toIsScalarTower
  GroupConeClass.toSubmonoidClass IsAffineAddMonoid.toHasUniqueDiv IsAffineAddMonoid.toIsAddFG
  instNontrivialOfCharZero MeasureTheory.instSFiniteOfCountable
  CategoryTheory.Limits.instHasProductsOfShapeOfHasCountableProductsOfCountable
  CategoryTheory.Limits.instHasCoproductsOfShapeOfHasCountableCoproductsOfCountable
  Torsor.toMulAction GradedMonoid.GradeZero.smul Prod.distribMulAction Prod.instStarModule
  PerfectField.ofFinite littleWedderburn BooleanRing.toRing BooleanRing.toCommRing
  FunLike.toDecidableEq
  Module.free_of_finite_type_torsion_free' IsOrderedCancelAddMonoid.toIsCancelAdd
  instIsLeftCancelAddOfAddLeftReflectLE instSMulZeroClass NonUnitalAlgSemiHomClass.toMulHomClass
  NonUnitalAlgSemiHomClass.toDistribMulActionSemiHomClass CoalgHomClass.toSemilinearMapClass
  RingHomClass.toLinearMapClassNNRat RingHomClass.toLinearMapClassRat
  SemilinearMapClass.toAddHomClass CentroidHomClass.toAddMonoidHomClass BialgHomClass.toAlgHomClass
  MonoidWithZeroHomClass.toZeroHomClass Function.locallyCompactSpace IsAlgClosure.isAlgebraic
  IsPurelyInseparable.normal Quantale.instMulRightMono Quantale.instMulLeftMono
  NonUnitalNonAssocRing.toAddCommGroup CategoryTheory.CountableCategory.countableObj
  CStarAlgebra.instPosPart AddCommMonoidWithOne.toAddCommMonoid BialgHomClass.toMonoidHomClass
  ProperSMul.toContinuousSMul LieAdmissibleRing.toNonUnitalNonAssocRing
  IsValuativeTopology.instIsTopologicalAddGroup SemilinearIsometryClass.toSemilinearMapClass
  AlexandrovDiscrete.toLocallyCompactSpace Valuation.HasExtension.instIsScalarTower_valuationSubring
  OreLocalization.instDistribMulActionOfIsScalarTower Pi.starRing'
  CompletePartialOrder.toPartialOrder Valued.toUniformSpace TotallySeparatedSpace.t2Space
  Lean.Grind.OrderedRing.instIsCharPOfNatNatOfLawfulOrderLT Prod.continuousSMul Prod.isCentralScalar
  Prod.distribSMul Prod.smulZeroClass Prod.continuousConstSMul
  IsSemitopologicalSemiring.toContinuousAdd IsSemitopologicalSemiring.toSeparatelyContinuousMul
  CategoryTheory.Limits.hasColimitsOfShape_discrete Algebra.IsAlgebraic.isIntegral
attribute [scoped instance 1100] MonoidHomClass.toMulHomClass RingHomClass.toAddMonoidHomClass
attribute [scoped instance 900] DivisionRing.toRing AddMonoidWithOne.toAddMonoid
  AddGroupWithOne.toAddGroup
attribute [scoped instance high] Pi.locallyCompactSpace_of_finite Pi.borelSpace
  AddEquivClass.instAddMonoidHomClass secondCountableTopologyEither_of_left
scoped instance : SecondCountableTopology ℂ := inferInstance
scoped instance {n} [Finite n] : BorelSpace (n → ℂ) := by
  let _ := Fintype.ofFinite n
  infer_instance
scoped instance {n} [Finite n] : SecondCountableTopology (n → ℂ) := by
  let _ := Fintype.ofFinite n
  infer_instance
scoped instance {n R} [Ring R] [Fintype n] [DecidableEq n] :
  Lean.Grind.IsCharP (Matrix n n R) (ringChar (Matrix n n R)) := inferInstance
variable {G A M} [Group G] (H : Subgroup G) [Semiring A] [AddCommMonoid M] [Module A M]
/-- The type of elements of a submodule S of a module M over a semiring A. -/
abbrev SubmoduleElem (S : Submodule A M) := ↥S
/-- Interpret a submodule as the type of its elements in the project scope. -/
scoped instance submoduleCoeSort : CoeSort (Submodule A M) (Type _) := ⟨SubmoduleElem⟩

/-- The inherited unit and multiplication on a subgroup, available in the project scope. -/
@[to_additive /-- The inherited addition and zero on an additive subgroup in the project scope. -/]
scoped instance subgroupMulOneClass : MulOneClass H := inferInstance

/-- The inherited monoid on a subgroup, available in the project scope. -/
@[to_additive /-- The inherited additive monoid on an additive subgroup in the project scope. -/]
scoped instance subgroupMonoid : Monoid H := inferInstance

/-- The inherited division monoid on a subgroup, available in the project scope. -/
@[to_additive /-- The inherited subtraction monoid on an additive subgroup in the project scope. -/]
scoped instance subgroupDivisionMonoid : DivisionMonoid H := inferInstance
-- Equality is classical: every proposition is decidable (by choice), and the instances that compute
-- equality on the types used as index sets rank below, so that each index set has one instance.
-- `open Calc` brings eight of these computing instances back.
attribute [scoped instance low] Classical.propDecidable
attribute [scoped instance 101] Classical.decEq
attribute [scoped instance 20] instDecidableEqSum instDecidableEqProd instDecidableEqPUnit
  FinEnum.decEq
  instDecidableEqFin instDecidableEqSigma Sigma.instDecidableEqSigma Subtype.instDecidableEq
  instDecidableEqEmpty Fintype.decidablePiFintype LinearOrder.toDecidableEq ZMod.decidableEq
  Matrix.decidableEq
scoped[GRH.Calc] attribute [instance] instDecidableEqSum instDecidableEqProd instDecidableEqPUnit
  instDecidableEqFin Sigma.instDecidableEqSigma Subtype.instDecidableEq Fintype.decidablePiFintype
  ZMod.decidableEq
scoped[GRH.Fint] attribute [instance low] Fintype.ofFinite
attribute [scoped simp] ZMod.natCast_self Finset.prod_mul_distrib Finset.sum_add_distrib
  MeasureTheory.integral_const_mul Matrix.mulVec_diagonal Matrix.mul_inv_rev
  MeasureTheory.integral_mul_const Ideal.map_span Complex.norm_exp Set.range_subset_iff
  Nat.factorial_ne_zero finrank_real_of_complex Subgroup.mem_subgroupOf Matrix.sub_mulVec
  Matrix.add_mulVec Matrix.blockTriangular_diagonal Matrix.mulVec_smul Matrix.smul_mulVec
  Module.finrank_pi_fintype Matrix.mulVec_add Pi.single_apply sub_eq_zero
  Subgroup.index_ne_zero_of_finite
-- directions of library equivalences, for dot notation; the adjoint of a matrix
alias ⟨_, _root_.Function.Injective.of_ker⟩ := injective_iff_map_eq_zero
alias ⟨_, _root_.Function.Bijective.of_existsUnique⟩ := Function.bijective_iff_existsUnique
alias ⟨_root_.IsCompact.compactSpace, _⟩ := isCompact_iff_compactSpace
alias ⟨_, _root_.Continuous.of_at⟩ := continuous_iff_continuousAt
alias ⟨_, _root_.Filter.Eventually.all⟩ := Filter.eventually_all
alias ⟨_, _root_.CharP.of_eq_zero⟩ := CharP.charP_iff_prime_eq_zero
open Matrix in lemma star_mulVec_dotProduct {m n} [Fintype m] [Fintype n] [StarRing A] (B : Matrix m
  n A) x y : star (B *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ Bᴴ *ᵥ y := by rw [star_mulVec, dotProduct_mulVec]
-- Mathlib states these lemmas with the computing instance; here they are for the classical one.
open Matrix Kronecker
variable {m n R : Type*}
@[simp] lemma diagonal_classical {i} [Zero R] d : @diagonal n R i _ d = diagonal d := by congr!
@[simp] lemma one_classical {i} [Zero R] [One R] :
  @OfNat.ofNat _ 1 (@One.toOfNat1 _ (@one n R i _ _)) = 1 := by congr!
lemma fromBlocks_one' [Zero R] [One R] :
  fromBlocks 1 0 0 1 = (1 : Matrix (m ⊕ n) (m ⊕ n) R) := by
  convert Matrix.fromBlocks_one (l := m) (m := n) (α := R)
variable [CommRing R] [Fintype m] [Fintype n] (A : Matrix m m R) (D : Matrix n n R)
@[simp] lemma det_classical {i} : @det m i _ R _ A = A.det := by congr
@[simp] lemma det_fromBlocks_zero₁₂' C : (fromBlocks A 0 C D).det = A.det * D.det := by
  convert A.det_fromBlocks_zero₁₂ ..
@[simp] lemma det_fromBlocks_zero₂₁' B : (fromBlocks A B 0 D).det = A.det * D.det := by
  convert A.det_fromBlocks_zero₂₁ ..
@[simp] lemma det_fromBlocks_one₁₁' (B : Matrix m n R) C : (fromBlocks 1 B C D).det =
  (D - C * B).det := by convert B.det_fromBlocks_one₁₁ ..
@[simp] lemma det_fromBlocks_one₂₂' (B : Matrix m n R) C : (fromBlocks A B C 1).det =
  (A - B * C).det := by convert A.det_fromBlocks_one₂₂ ..
@[simp] lemma charpoly_fromBlocks_zero₂₁' B : (fromBlocks A B 0 D).charpoly =
  A.charpoly * D.charpoly := by convert A.charpoly_fromBlocks_zero₂₁ ..
lemma inv_fromBlocks_zero₂₁_of_isUnit_iff' B (h : IsUnit A ↔ IsUnit D) : (fromBlocks A B 0 D)⁻¹ =
  fromBlocks A⁻¹ (-(A⁻¹ * B * D⁻¹)) 0 D⁻¹ := by convert A.inv_fromBlocks_zero₂₁_of_isUnit_iff B D h
lemma det_kronecker' : (A ⊗ₖ D).det = A.det ^ Fintype.card n * D.det ^ Fintype.card m := by
  convert A.det_kronecker D
lemma twoBlockTriangular_det₀ p [DecidablePred p] (h : ∀ i, ¬p i → ∀ j, p j → A i j = 0) :
    A.det = (A.toBlock p p).det * (A.toBlock (¬p ·) (¬p ·)).det := by
  convert A.twoBlockTriangular_det p h
variable {A D}
@[simp] lemma isUnit_fromBlocks_zero₂₁' {B} : IsUnit (fromBlocks A B 0 D) ↔ IsUnit A ∧ IsUnit D :=
  by convert Matrix.isUnit_fromBlocks_zero₂₁
@[simp] lemma isUnit_fromBlocks_zero₁₂' {C} : IsUnit (fromBlocks A 0 C D) ↔ IsUnit A ∧ IsUnit D :=
  by convert Matrix.isUnit_fromBlocks_zero₁₂
variable {k : ℕ} (A : Matrix (Fin k.succ) (Fin k.succ) R)
lemma det_succ_row' i : A.det = ∑ j, (-1) ^ (i.val + j.val) * A i j *
  (A.submatrix i.succAbove j.succAbove).det := by convert A.det_succ_row i
lemma det_succ_column' j : A.det = ∑ i, (-1) ^ (i.val + j.val) * A i j *
  (A.submatrix i.succAbove j.succAbove).det := by convert A.det_succ_column j
lemma det_succ_row_zero' : A.det = ∑ j, (-1) ^ j.val * A 0 j *
  (A.submatrix .succ j.succAbove).det := by convert A.det_succ_row_zero
lemma det_succ_column_zero' : A.det = ∑ i, (-1) ^ i.val * A i 0 *
  (A.submatrix i.succAbove .succ).det := by convert A.det_succ_column_zero
lemma adjugate_fin_succ_eq_det_submatrix' i j : A.adjugate i j = (-1) ^ (j.val + i) * (A.submatrix
  j.succAbove i.succAbove).det := by convert A.adjugate_fin_succ_eq_det_submatrix ..
lemma det_vandermonde_ne_zero_iff' [IsDomain R] {v : Fin k → R} : (vandermonde v).det ≠ 0 ↔
  v.Injective := by convert Matrix.det_vandermonde_ne_zero_iff (v := v)

end GRH
