/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualRootAlgebra
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra

/-!
# C143 actual generated-Lie accessibility of finite interior recipes

The only scientific representation imported is the accepted actual polynomial
core. `generated` is precisely the complex Lie span of H, a and c in that
endomorphism algebra. Its closure operations used below are zero, addition,
subtraction, complex scalar multiplication and the commutator. In particular,
no associative multiplication closure of `generated` is assumed or invoked.

Both cubic orientations are extracted directly from H minus the extracted
root hopping. No star operation, adjoint closure, desired accessibility premise,
site-addressed ladder accessibility or occupation truncation is used.

`Recipe` has exactly the graph-independent seeds 1,b,bReverse and the operations
addition, complex scalar multiplication, ordered multiplication and [B,-].
It has no individual-vertex constructors. Its structural theorem supplies all
three input tags needed by the already accepted ordered multiplication identity.
The factorial adjoint interpretation, paired physical reversal, collective
support propagation, occupation shells and physical response jets remain
separate scientific joins.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualGeneratedLie

open AbPhLean.C143ActualRootAlgebra

universe u

variable {V : Type u}

/-- The commutator Lie ring on polynomial endomorphisms. -/
local instance associativeLieRing : LieRing (Op V) :=
  LieRing.ofAssociativeRing

/-- The compatible complex Lie algebra on polynomial endomorphisms. -/
local instance associativeLieAlgebra : LieAlgebra ℂ (Op V) :=
  LieAlgebra.ofAssociativeAlgebra

theorem comm_eq_lie (X Y : Op V) : comm X Y = ⁅X, Y⁆ := rfl

/-! Small linear and root-centralizer interfaces. -/

theorem comm_sub_right_local (A X Y : Op V) :
    comm A (X - Y) = comm A X - comm A Y := by
  unfold AbPhLean.C143ActualRootAlgebra.comm
  simp only [mul_sub, sub_mul]
  abel

theorem comm_skew_local (X Y : Op V) : comm X Y = -comm Y X := by
  unfold AbPhLean.C143ActualRootAlgebra.comm
  abel

theorem rootCommutes_sub_local {X Y : Op V}
    (hX : RootCommutes X) (hY : RootCommutes Y) : RootCommutes (X - Y) := by
  constructor <;>
    simp only [comm_sub_right_local, hX.1, hX.2, hY.1, hY.2, sub_zero]

theorem rootCommutes_comm_local {X Y : Op V}
    (hX : RootCommutes X) (hY : RootCommutes Y) : RootCommutes (comm X Y) := by
  exact rootCommutes_sub_local (rootCommutes_mul hX hY) (rootCommutes_mul hY hX)

theorem root_c_a : comm (c : Op V) a = -1 := by
  rw [comm_skew_local, root_ccr]

theorem root_a_cubic : comm (a : Op V) cubic = a ^ 2 := by
  simp only [AbPhLean.C143ActualRootAlgebra.comm, cubic]
  noncomm_ring [root_normal_order_right, root_normal_order]

theorem root_c_cubicReverse : comm (c : Op V) cubicReverse = -(c ^ 2) := by
  simp only [AbPhLean.C143ActualRootAlgebra.comm, cubicReverse]
  noncomm_ring [root_normal_order_right, root_normal_order]

theorem root_c_kerr : comm (c : Op V) rootKerr = -cubicReverse := by
  have hk : comm (c : Op V) kerrTwice = -(2 • cubicReverse) := by
    simp only [AbPhLean.C143ActualRootAlgebra.comm, kerrTwice, cubicReverse]
    noncomm_ring [root_normal_order_right, root_normal_order]
  rw [rootKerr, comm_smul_right, hk]
  simp only [two_smul, smul_neg, smul_add]
  module

theorem root_aSq_c : comm ((a : Op V) ^ 2) c = (2 : ℂ) • a := by
  simp only [pow_two, comm_mul_left, root_ccr, mul_one, one_mul, two_smul]

theorem root_cSq_a : comm ((c : Op V) ^ 2) a = (-2 : ℂ) • c := by
  have hright : (c : Op V) * (-1) = -c := by
    apply LinearMap.ext
    intro p
    change c (-p) = -(c p)
    exact map_neg (c : Op V) p
  have hleft : (-1 : Op V) * c = -c := by
    apply LinearMap.ext
    intro p
    rfl
  simp only [pow_two, comm_mul_left, root_c_a]
  rw [hright, hleft]
  module

theorem root_cubic_a : comm (cubic : Op V) a = -(a ^ 2) := by
  rw [comm_skew_local, root_a_cubic]

theorem root_cubicReverse_a :
    comm (cubicReverse : Op V) a = (-2 : ℂ) • number := by
  rw [cubicReverse, comm_mul_left, comm_self, root_cSq_a]
  simp only [mul_zero, zero_add, smul_mul_assoc, number]

theorem aSq_commutes_of_rootCommutes {X : Op V} (hX : RootCommutes X) :
    comm (a ^ 2) X = 0 := by
  simp only [pow_two, comm_mul_left, hX.1, mul_zero, zero_mul, add_zero]

theorem cSq_commutes_of_rootCommutes {X : Op V} (hX : RootCommutes X) :
    comm (c ^ 2) X = 0 := by
  simp only [pow_two, comm_mul_left, hX.2, mul_zero, zero_mul, add_zero]

theorem cubic_commutes_of_rootCommutes {X : Op V} (hX : RootCommutes X) :
    comm cubic X = 0 := by
  simp only [cubic, comm_mul_left, aSq_commutes_of_rootCommutes hX,
    hX.2, mul_zero, zero_mul, add_zero]

theorem cubicReverse_commutes_of_rootCommutes {X : Op V} (hX : RootCommutes X) :
    comm cubicReverse X = 0 := by
  simp only [cubicReverse, comm_mul_left, cSq_commutes_of_rootCommutes hX,
    hX.1, mul_zero, zero_mul, add_zero]

/-! The three derived tag identities: their accessibility is proved below. -/

theorem cubic_a_tag_identity {X : Op V} (hX : RootCommutes X) :
    comm cubic (a * X) = (-1 : ℂ) • (a ^ 2 * X) := by
  rw [comm_mul_right, root_cubic_a, cubic_commutes_of_rootCommutes hX]
  simp only [mul_zero, add_zero, neg_one_smul]
  exact neg_mul (a ^ 2) X

theorem cSq_a_tag_identity {X : Op V} (hX : RootCommutes X) :
    comm (c ^ 2) (a * X) = (-2 : ℂ) • (c * X) := by
  rw [comm_mul_right, root_cSq_a, cSq_commutes_of_rootCommutes hX]
  simp only [mul_zero, add_zero, smul_mul_assoc]

theorem cubicReverse_a_tag_identity {X : Op V} (hX : RootCommutes X) :
    comm cubicReverse (a * X) = (-2 : ℂ) • (number * X) := by
  rw [comm_mul_right, root_cubicReverse_a,
    cubicReverse_commutes_of_rootCommutes hX]
  simp only [mul_zero, add_zero, smul_mul_assoc]

theorem aSq_c_tag_identity {X : Op V} (hX : RootCommutes X) :
    comm (a ^ 2) (c * X) = (2 : ℂ) • (a * X) := by
  rw [comm_mul_right, root_aSq_c, aSq_commutes_of_rootCommutes hX]
  simp only [mul_zero, add_zero, smul_mul_assoc]

theorem drift_a_tag_identity {B X : Op V} (hB : RootCommutes B) :
    comm B (a * X) = a * comm B X := by
  have hBa : comm B a = 0 := by
    rw [comm_skew_local, hB.1, neg_zero]
  rw [comm_mul_right, hBa, zero_mul, zero_add]

section Graph

variable [Fintype V]

/-- Exactly the complex Lie algebra generated by the actual H,a,c. -/
def generated (G : SimpleGraph (Option V)) (J U : ℂ) : LieSubalgebra ℂ (Op V) :=
  LieSubalgebra.lieSpan ℂ (Op V) {hamiltonian G J U, a, c}

theorem hamiltonian_mem (G : SimpleGraph (Option V)) (J U : ℂ) :
    hamiltonian G J U ∈ generated G J U := by
  exact LieSubalgebra.subset_lieSpan (by simp)

theorem a_mem (G : SimpleGraph (Option V)) (J U : ℂ) :
    (a : Op V) ∈ generated G J U := by
  exact LieSubalgebra.subset_lieSpan (by simp)

theorem c_mem (G : SimpleGraph (Option V)) (J U : ℂ) :
    (c : Op V) ∈ generated G J U := by
  exact LieSubalgebra.subset_lieSpan (by simp)

theorem comm_mem (G : SimpleGraph (Option V)) (J U : ℂ)
    {X Y : Op V} (hX : X ∈ generated G J U) (hY : Y ∈ generated G J U) :
    comm X Y ∈ generated G J U := by
  rw [comm_eq_lie]
  exact (generated G J U).lie_mem hX hY

theorem mem_of_nonzero_smul (G : SimpleGraph (Option V)) (J U : ℂ)
    {z : ℂ} {X : Op V} (hz : z ≠ 0) (h : z • X ∈ generated G J U) :
    X ∈ generated G J U := by
  have hi := (generated G J U).smul_mem z⁻¹ h
  rwa [inv_smul_smul₀ hz] at hi

/-! Acyclic finite extraction: number, V, both cubics from H-V, then Kerr/B. -/

theorem number_mem (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0) :
    (number : Op V) ∈ generated G J U := by
  rw [← extract_number G J U hU]
  exact (generated G J U).smul_mem _
    (comm_mem G J U (c_mem G J U)
      (comm_mem G J U (a_mem G J U) (hamiltonian_mem G J U)))

theorem extractedV_mem (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0) :
    extractedV G J U ∈ generated G J U := by
  exact comm_mem G J U (number_mem G J U hU)
    (comm_mem G J U (number_mem G J U hU) (hamiltonian_mem G J U))

theorem hamiltonian_sub_extractedV (G : SimpleGraph (Option V)) (J U : ℂ) :
    hamiltonian G J U - extractedV G J U =
      U • rootKerr + interiorDrift G J U := by
  rw [hamiltonian_split, extractedV_identity]
  abel

theorem a_root_remainder (G : SimpleGraph (Option V)) (J U : ℂ) :
    comm a (hamiltonian G J U - extractedV G J U) = U • cubic := by
  rw [hamiltonian_sub_extractedV, comm_add_right, comm_smul_right,
    a_rootKerr, (interiorDrift_rootCommutes G J U).1, add_zero]

theorem c_root_remainder (G : SimpleGraph (Option V)) (J U : ℂ) :
    comm c (hamiltonian G J U - extractedV G J U) = (-U) • cubicReverse := by
  rw [hamiltonian_sub_extractedV, comm_add_right, comm_smul_right,
    root_c_kerr, (interiorDrift_rootCommutes G J U).2, add_zero]
  module

theorem cubic_mem (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0) :
    (cubic : Op V) ∈ generated G J U := by
  apply mem_of_nonzero_smul G J U hU
  rw [← a_root_remainder G J U]
  exact comm_mem G J U (a_mem G J U)
    ((generated G J U).sub_mem (hamiltonian_mem G J U) (extractedV_mem G J U hU))

theorem cubicReverse_mem (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0) :
    (cubicReverse : Op V) ∈ generated G J U := by
  apply mem_of_nonzero_smul G J U (neg_ne_zero.mpr hU)
  rw [← c_root_remainder G J U]
  exact comm_mem G J U (c_mem G J U)
    ((generated G J U).sub_mem (hamiltonian_mem G J U) (extractedV_mem G J U hU))

theorem aSq_mem (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0) :
    (a : Op V) ^ 2 ∈ generated G J U := by
  rw [← root_a_cubic]
  exact comm_mem G J U (a_mem G J U) (cubic_mem G J U hU)

theorem cSq_mem (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0) :
    (c : Op V) ^ 2 ∈ generated G J U := by
  apply mem_of_nonzero_smul G J U (by norm_num : (-1 : ℂ) ≠ 0)
  rw [neg_one_smul, ← root_c_cubicReverse]
  exact comm_mem G J U (c_mem G J U) (cubicReverse_mem G J U hU)

theorem rootKerr_mem (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0) :
    (rootKerr : Op V) ∈ generated G J U := by
  rw [← extract_rootKerr]
  exact (generated G J U).smul_mem _
    ((generated G J U).sub_mem
      (comm_mem G J U (cubic_mem G J U hU) (cubicReverse_mem G J U hU))
      ((generated G J U).smul_mem _ (number_mem G J U hU)))

theorem interiorDrift_mem (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0) :
    interiorDrift G J U ∈ generated G J U := by
  rw [← extract_interiorDrift G J U]
  exact (generated G J U).sub_mem
    ((generated G J U).sub_mem (hamiltonian_mem G J U)
      ((generated G J U).smul_mem U (rootKerr_mem G J U hU)))
    (extractedV_mem G J U hU)

/-! Direct reversed root-hop extraction and legal separation of the edge tags. -/

theorem c_extractedV (G : SimpleGraph (Option V)) (J U : ℂ) :
    comm c (extractedV G J U) = (-J) • bReverse G := by
  have hneg : (-1 : Op V) * bReverse G = -(bReverse G) := by
    apply LinearMap.ext
    intro p
    rfl
  rw [extractedV_identity, comm_smul_right]
  simp only [comm_add_right, comm_mul_right, comm_self, root_c_a,
    (b_rootCommutes G).2, (bReverse_rootCommutes G).2,
    mul_zero, zero_mul, add_zero, zero_add, hneg]
  module

theorem b_mem (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) : b G ∈ generated G J U := by
  apply mem_of_nonzero_smul G J U hJ
  rw [← a_extractedV G J U]
  exact comm_mem G J U (a_mem G J U) (extractedV_mem G J U hU)

theorem bReverse_mem (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) : bReverse G ∈ generated G J U := by
  apply mem_of_nonzero_smul G J U (neg_ne_zero.mpr hJ)
  rw [← c_extractedV G J U]
  exact comm_mem G J U (c_mem G J U) (extractedV_mem G J U hU)

theorem number_extractedV (G : SimpleGraph (Option V)) (J U : ℂ) :
    comm number (extractedV G J U) = J • (c * b G - a * bReverse G) := by
  rw [extractedV_identity, comm_smul_right]
  simp only [comm_add_right, comm_mul_right,
    root_local_calculus.2.2.2.1, root_local_calculus.2.2.2.2.1,
    number_commutes_of_rootCommutes (b_rootCommutes G),
    number_commutes_of_rootCommutes (bReverse_rootCommutes G),
    mul_zero, add_zero, sub_eq_add_neg]
  exact congrArg (fun Z : Op V => J • (c * b G + Z)) (neg_mul a (bReverse G))

theorem cb_extraction_identity (G : SimpleGraph (Option V)) (J U : ℂ) :
    extractedV G J U + comm number (extractedV G J U) =
      (2 * J) • (c * b G) := by
  rw [number_extractedV, extractedV_identity]
  module

theorem abReverse_extraction_identity (G : SimpleGraph (Option V)) (J U : ℂ) :
    extractedV G J U - comm number (extractedV G J U) =
      (2 * J) • (a * bReverse G) := by
  rw [number_extractedV, extractedV_identity]
  module

theorem cb_mem (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) : c * b G ∈ generated G J U := by
  apply mem_of_nonzero_smul G J U (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hJ)
  rw [← cb_extraction_identity G J U]
  exact (generated G J U).add_mem (extractedV_mem G J U hU)
    (comm_mem G J U (number_mem G J U hU) (extractedV_mem G J U hU))

theorem abReverse_mem (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) : a * bReverse G ∈ generated G J U := by
  apply mem_of_nonzero_smul G J U (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hJ)
  rw [← abReverse_extraction_identity G J U]
  exact (generated G J U).sub_mem (extractedV_mem G J U hU)
    (comm_mem G J U (number_mem G J U hU) (extractedV_mem G J U hU))

theorem ab_mem (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) : a * b G ∈ generated G J U := by
  apply mem_of_nonzero_smul G J U (by norm_num : (2 : ℂ) ≠ 0)
  rw [← aSq_c_tag_identity (b_rootCommutes G)]
  exact comm_mem G J U (aSq_mem G J U hU) (cb_mem G J U hJ hU)

/-- Root commutation plus the actually generated a-tag, with no desired tags supplied. -/
def Tag (G : SimpleGraph (Option V)) (J U : ℂ) (X : Op V) : Prop :=
  RootCommutes X ∧ a * X ∈ generated G J U

theorem tag_aSq_mem (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0)
    {X : Op V} (hX : Tag G J U X) : a ^ 2 * X ∈ generated G J U := by
  apply mem_of_nonzero_smul G J U (by norm_num : (-1 : ℂ) ≠ 0)
  rw [← cubic_a_tag_identity hX.1]
  exact comm_mem G J U (cubic_mem G J U hU) hX.2

theorem tag_c_mem (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0)
    {X : Op V} (hX : Tag G J U X) : c * X ∈ generated G J U := by
  apply mem_of_nonzero_smul G J U (by norm_num : (-2 : ℂ) ≠ 0)
  rw [← cSq_a_tag_identity hX.1]
  exact comm_mem G J U (cSq_mem G J U hU) hX.2

theorem tag_number_mem (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0)
    {X : Op V} (hX : Tag G J U X) : number * X ∈ generated G J U := by
  apply mem_of_nonzero_smul G J U (by norm_num : (-2 : ℂ) ≠ 0)
  rw [← cubicReverse_a_tag_identity hX.1]
  exact comm_mem G J U (cubicReverse_mem G J U hU) hX.2

theorem tag_zero (G : SimpleGraph (Option V)) (J U : ℂ) : Tag G J U 0 := by
  refine ⟨rootCommutes_zero, ?_⟩
  simpa only [mul_zero] using (generated G J U).zero_mem

theorem tag_one (G : SimpleGraph (Option V)) (J U : ℂ) : Tag G J U 1 := by
  refine ⟨rootCommutes_one, ?_⟩
  simpa only [mul_one] using a_mem G J U

theorem tag_add (G : SimpleGraph (Option V)) (J U : ℂ)
    {X Y : Op V} (hX : Tag G J U X) (hY : Tag G J U Y) : Tag G J U (X + Y) := by
  refine ⟨rootCommutes_add hX.1 hY.1, ?_⟩
  simpa only [mul_add] using (generated G J U).add_mem hX.2 hY.2

theorem tag_smul (G : SimpleGraph (Option V)) (J U : ℂ) (z : ℂ)
    {X : Op V} (hX : Tag G J U X) : Tag G J U (z • X) := by
  refine ⟨rootCommutes_smul z hX.1, ?_⟩
  simpa only [mul_smul_comm] using (generated G J U).smul_mem z hX.2

theorem tag_mul (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0)
    {X Y : Op V} (hX : Tag G J U X) (hY : Tag G J U Y) : Tag G J U (X * Y) := by
  refine ⟨rootCommutes_mul hX.1 hY.1, ?_⟩
  rw [← tagged_multiplication hX.1 hY.1]
  apply (generated G J U).sub_mem
  · exact comm_mem G J U (tag_aSq_mem G J U hU hX) (tag_c_mem G J U hU hY)
  · exact comm_mem G J U hX.2 (tag_number_mem G J U hU hY)

theorem tag_drift (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0)
    {X : Op V} (hX : Tag G J U X) : Tag G J U (comm (interiorDrift G J U) X) := by
  refine ⟨rootCommutes_comm_local (interiorDrift_rootCommutes G J U) hX.1, ?_⟩
  rw [← drift_a_tag_identity (interiorDrift_rootCommutes G J U)]
  exact comm_mem G J U (interiorDrift_mem G J U hU) hX.2

theorem tag_b (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) : Tag G J U (b G) :=
  ⟨b_rootCommutes G, ab_mem G J U hJ hU⟩

theorem tag_bReverse (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) : Tag G J U (bReverse G) :=
  ⟨bReverse_rootCommutes G, abReverse_mem G J U hJ hU⟩

theorem tag_exposure (G : SimpleGraph (Option V)) (J U : ℂ) (hU : U ≠ 0)
    {X : Op V} (hX : Tag G J U X) :
    c * X ∈ generated G J U ∧ comm (c * X) a = -X ∧ X ∈ generated G J U := by
  have hc := tag_c_mem G J U hU hX
  refine ⟨hc, expose_interior hX.1, ?_⟩
  have hn := comm_mem G J U hc (a_mem G J U)
  rw [expose_interior hX.1] at hn
  apply mem_of_nonzero_smul G J U (by norm_num : (-1 : ℂ) ≠ 0)
  simpa only [neg_one_smul] using hn

end Graph

/-- Finite interior recipes built from collective graph seeds without site labels. -/
inductive Recipe where
  | one
  | neighbor
  | neighborReverse
  | add (X Y : Recipe)
  | smul (z : ℂ) (X : Recipe)
  | mul (X Y : Recipe)
  | drift (X : Recipe)

section RecipeEvaluation

variable [Fintype V]

/-- Interpret collective seeds, ordered products, and drift commutators on a graph. -/
def Recipe.eval (G : SimpleGraph (Option V)) (J U : ℂ) : Recipe → Op V
  | .one => 1
  | .neighbor => b G
  | .neighborReverse => bReverse G
  | .add X Y => Recipe.eval G J U X + Recipe.eval G J U Y
  | .smul z X => z • Recipe.eval G J U X
  | .mul X Y => Recipe.eval G J U X * Recipe.eval G J U Y
  | .drift X => comm (interiorDrift G J U) (Recipe.eval G J U X)

/-- Structural accessibility, derived from the three actual generators only. -/
theorem recipe_tag (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe) : Tag G J U (Recipe.eval G J U R) := by
  induction R with
  | one => exact tag_one G J U
  | neighbor => exact tag_b G J U hJ hU
  | neighborReverse => exact tag_bReverse G J U hJ hU
  | add X Y hX hY => exact tag_add G J U hX hY
  | smul z X hX => exact tag_smul G J U z hX
  | mul X Y hX hY => exact tag_mul G J U hU hX hY
  | drift X hX => exact tag_drift G J U hU hX

/-- Every required tag and the algebraic exposure, for every finite recipe. -/
theorem recipe_accessibility (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe) :
    RootCommutes (Recipe.eval G J U R) ∧
    a * Recipe.eval G J U R ∈ generated G J U ∧
    a ^ 2 * Recipe.eval G J U R ∈ generated G J U ∧
    c * Recipe.eval G J U R ∈ generated G J U ∧
    number * Recipe.eval G J U R ∈ generated G J U ∧
    comm (c * Recipe.eval G J U R) a = -Recipe.eval G J U R ∧
    Recipe.eval G J U R ∈ generated G J U := by
  have ht := recipe_tag G J U hJ hU R
  have he := tag_exposure G J U hU ht
  exact ⟨ht.1, ht.2, tag_aSq_mem G J U hU ht, he.1,
    tag_number_mem G J U hU ht, he.2.1, he.2.2⟩

/-- The recipe for the ordered product of neighbor annihilation and creation sums. -/
def neighborProduct : Recipe := .mul .neighbor .neighborReverse

/-- The recipe for the ordered product of neighbor creation and annihilation sums. -/
def reverseNeighborProduct : Recipe := .mul .neighborReverse .neighbor

/-- The drift commutator of the neighbor annihilation sum, followed by the creation sum. -/
def driftProduct : Recipe := .mul (.drift .neighbor) .neighborReverse

/-- Both orders are retained; no commutativity of the interior factors is used. -/
theorem actual_neighbor_both_orders (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) :
    a * (b G * bReverse G) ∈ generated G J U ∧
    a * (bReverse G * b G) ∈ generated G J U := by
  constructor
  · simpa only [neighborProduct, Recipe.eval] using
      (recipe_tag G J U hJ hU neighborProduct).2
  · simpa only [reverseNeighborProduct, Recipe.eval] using
      (recipe_tag G J U hJ hU reverseNeighborProduct).2

theorem actual_drift_product_tag (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) :
    a * (comm (interiorDrift G J U) (b G) * bReverse G) ∈ generated G J U := by
  simpa only [driftProduct, Recipe.eval] using
    (recipe_tag G J U hJ hU driftProduct).2

/-- Actual c-tag and its exposure for the same nontrivial drift/product recipe. -/
theorem actual_drift_product_c_exposure (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) :
    c * (comm (interiorDrift G J U) (b G) * bReverse G) ∈ generated G J U ∧
    comm (c * (comm (interiorDrift G J U) (b G) * bReverse G)) a =
      -(comm (interiorDrift G J U) (b G) * bReverse G) ∧
    comm (interiorDrift G J U) (b G) * bReverse G ∈ generated G J U := by
  simpa only [driftProduct, Recipe.eval] using
    tag_exposure G J U hU (recipe_tag G J U hJ hU driftProduct)

end RecipeEvaluation

end AbPhLean.C143ActualGeneratedLie

/- Ordinary #print axioms requests. No output has been produced or checked yet. -/
