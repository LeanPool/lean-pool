/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126TypedCyclicPhysicalRealization

/-!
Focused-validation source. Kernel credit depends on retained compile/audit evidence.
Actual recursive tensor representations and the SAME actualCyclicMap.
The only covariance premise is true all-input covariance of the upstream F.
No state, Kraus-intertwiner, local-branch-covariance, or full-covariance premise.
-/

@[expose] public section

noncomputable section
namespace C126TypedCyclicActualCovariance
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open scoped BigOperators Matrix Kronecker
attribute [local instance] Classical.propDecidable

/-- Matrix multiplication expressed in the function-valued matrix representation. -/
def rawMul {A : Type} [Fintype A] (U V : Mat A) : Mat A :=
  Matrix.of.symm (Matrix.of U * Matrix.of V)

/-- Conjugate transpose expressed in the function-valued matrix representation. -/
def rawAdj {A : Type} (U : Mat A) : Mat A :=
  Matrix.of.symm (Matrix.of U)ᴴ

/-- The identity in the function-valued matrix representation. -/
def rawOne (A : Type) [DecidableEq A] : Mat A := Matrix.of.symm 1

/-- Conjugation by the given matrix and its adjoint in the function-valued matrix representation. -/
def ad {A : Type} [Fintype A] (U X : Mat A) : Mat A :=
  Matrix.of.symm (Matrix.of U * Matrix.of X * (Matrix.of U)ᴴ)

/-- The condition that the given matrix has its adjoint as a two-sided inverse. -/
def UnitaryAt {A : Type} [Fintype A] [DecidableEq A] (U : Mat A) : Prop :=
  (Matrix.of U)ᴴ * Matrix.of U = 1 ∧ Matrix.of U * (Matrix.of U)ᴴ = 1

@[simp] theorem matrix_rawMul {A : Type} [Fintype A] (U V : Mat A) :
    Matrix.of (rawMul U V) = Matrix.of U * Matrix.of V := by
  exact Matrix.of.apply_symm_apply _

@[simp] theorem matrix_rawAdj {A : Type} (U : Mat A) :
    Matrix.of (rawAdj U) = (Matrix.of U)ᴴ := by
  exact Matrix.of.apply_symm_apply _

@[simp] theorem matrix_rawOne (A : Type) [DecidableEq A] :
    Matrix.of (rawOne A) = 1 := by exact Matrix.of.apply_symm_apply _

@[simp] theorem matrix_ad {A : Type} [Fintype A] (U X : Mat A) :
    Matrix.of (ad U X) = Matrix.of U * Matrix.of X * (Matrix.of U)ᴴ := by
  exact Matrix.of.apply_symm_apply _

theorem tensor_matrix {A B : Type} (U : Mat A) (V : Mat B) :
    Matrix.of (tensor U V) = (Matrix.of U) ⊗ₖ (Matrix.of V) := rfl

theorem tensor_rawMul {A B : Type} [Fintype A] [Fintype B]
    (U V : Mat A) (W Z : Mat B) :
    tensor (rawMul U V) (rawMul W Z) =
      rawMul (tensor U W) (tensor V Z) := by
  apply Matrix.of.injective
  simp only [matrix_rawMul, tensor_matrix]
  exact Matrix.mul_kronecker_mul _ _ _ _

theorem tensor_rawOne {A B : Type} [DecidableEq A] [DecidableEq B] :
    tensor (rawOne A) (rawOne B) = rawOne (A × B) := by
  apply Matrix.of.injective
  simp only [tensor_matrix, matrix_rawOne, Matrix.one_kronecker_one]

theorem tensor_unitary {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (U : Mat A) (V : Mat B)
    (hU : UnitaryAt U) (hV : UnitaryAt V) : UnitaryAt (tensor U V) := by
  constructor
  · rw [tensor_matrix, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, hU.1, hV.1, Matrix.one_kronecker_one]
  · rw [tensor_matrix, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, hU.2, hV.2, Matrix.one_kronecker_one]

/- This is the existing recursive Basis/power, including the tensor unit PUnit. -/
theorem power_unitary {A : Type} [Fintype A] [DecidableEq A]
    (U : Mat A) (hU : UnitaryAt U) (k : ℕ) : UnitaryAt (power U k) := by
  classical
  induction k with
  | zero =>
      constructor
      · ext x y
        cases x; cases y
        change (∑ _ : PUnit, star (1 : ℂ) * 1) = _
        simp only [Finset.univ_unique, Finset.sum_singleton, star_one, one_mul]
        let _ : DecidableEq PUnit := fun a b => Classical.propDecidable (a = b)
        exact (Matrix.one_apply_eq _).symm
      · ext x y
        cases x; cases y
        change (∑ _ : PUnit, (1 : ℂ) * star 1) = _
        simp only [Finset.univ_unique, Finset.sum_singleton, star_one, one_mul]
        let _ : DecidableEq PUnit := fun a b => Classical.propDecidable (a = b)
        exact (Matrix.one_apply_eq _).symm
  | succ k ih =>
      convert tensor_unitary U (power U k) hU ih using 1 <;> rfl

theorem power_rawMul {A : Type} [Fintype A] (U V : Mat A) (k : ℕ) :
    power (rawMul U V) k = rawMul (power U k) (power V k) := by
  induction k with
  | zero =>
      funext x y
      cases x; cases y
      change (1 : ℂ) = (∑ _ : PUnit, (1 : ℂ) * 1)
      simp
  | succ k ih =>
      change tensor (rawMul U V) (power (rawMul U V) k) = _
      rw [ih]
      exact tensor_rawMul U V (power U k) (power V k)

private theorem power_rawOne_ofDecidableEq {A : Type} [DecidableEq A] (k : ℕ) :
    power (rawOne A) k = rawOne (Basis A k) := by
  classical
  induction k with
  | zero =>
      funext x y
      cases x; cases y
      change (1 : ℂ) = (Matrix.of.symm (1 : Matrix (Basis A 0) (Basis A 0) ℂ))
        PUnit.unit PUnit.unit
      exact (Matrix.of_symm_apply _ _ _).trans (Matrix.one_apply_eq _ ) |>.symm
  | succ k ih =>
      change tensor (rawOne A) (power (rawOne A) k) = _
      rw [ih]
      have hone : @rawOne (Basis A (k + 1)) _ =
          @rawOne (A × Basis A k) _ := by
        apply congrArg (fun d : DecidableEq (Basis A (k + 1)) =>
          @rawOne (Basis A (k + 1)) d)
        exact Subsingleton.elim _ _
      rw [hone]
      exact tensor_rawOne

theorem power_rawOne {A : Type} [DecidableEq A] (k : ℕ) :
    power (rawOne A) k = rawOne (Basis A k) :=
  power_rawOne_ofDecidableEq k

/- Actual source/target product action on each existing catalyst sector. -/
/-- The collective source and target action on one catalyst sector. -/
def sectorAction {S T : Type} (US : Mat S) (UT : Mat T) (m : ℕ)
    (j : Fin (m + 1)) : Mat (Sector S T m j) := atom US UT m j

/-- The full catalyst action assembled diagonally over the cyclic flag sectors. -/
def catalystAction {S T : Type} (US : Mat S) (UT : Mat T) (m : ℕ) :
    Mat (Cat S T m) := diagonal (sectorAction US UT m)

/-- The tensor action on the source input and one catalyst sector. -/
def sourceLocal {S T : Type} (US : Mat S) (UT : Mat T) (m : ℕ)
    (j : Fin (m + 1)) : Mat (S × Sector S T m j) :=
  tensor US (sectorAction US UT m j)

/-- The tensor action on the target output and one catalyst sector. -/
def targetLocal {S T : Type} (US : Mat S) (UT : Mat T) (m : ℕ)
    (j : Fin (m + 1)) : Mat (T × Sector S T m j) :=
  tensor UT (sectorAction US UT m j)

/-- The joint action on the source and the full catalyst. -/
def sourceAction {S T : Type} (US : Mat S) (UT : Mat T) (m : ℕ) :
    Mat (S × Cat S T m) := tensor US (catalystAction US UT m)

/-- The joint action on the target and the full catalyst. -/
def targetAction {S T : Type} (US : Mat S) (UT : Mat T) (m : ℕ) :
    Mat (T × Cat S T m) := tensor UT (catalystAction US UT m)

theorem diagonal_matrix {J : Type} {B : J → Type}
    (U : ∀ j, Mat (B j)) :
    Matrix.of (diagonal U) = Matrix.blockDiagonal' (fun j => Matrix.of (U j)) := by
  classical
  ext x y
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  by_cases h : i = j
  · subst j; simp [diagonal]
  · simp [diagonal, Matrix.blockDiagonal'_apply, h]

theorem diagonal_unitary {J : Type} [Fintype J] {B : J → Type}
    [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
    (U : ∀ j, Mat (B j)) (hU : ∀ j, UnitaryAt (U j)) :
    UnitaryAt (diagonal U) := by
  classical
  constructor
  · rw [diagonal_matrix, Matrix.blockDiagonal'_conjTranspose,
      ← Matrix.blockDiagonal'_mul]
    have h : (fun j => (Matrix.of (U j))ᴴ * Matrix.of (U j)) =
        (fun j => (1 : Matrix (B j) (B j) ℂ)) := funext fun j => (hU j).1
    rw [h]
    convert (Matrix.blockDiagonal'_one (m' := B) (α := ℂ)) using 1
  · rw [diagonal_matrix, Matrix.blockDiagonal'_conjTranspose,
      ← Matrix.blockDiagonal'_mul]
    have h : (fun j => Matrix.of (U j) * (Matrix.of (U j))ᴴ) =
        (fun j => (1 : Matrix (B j) (B j) ℂ)) := funext fun j => (hU j).2
    rw [h]
    convert (Matrix.blockDiagonal'_one (m' := B) (α := ℂ)) using 1

theorem actual_actions_unitary {S T : Type} [Fintype S] [Fintype T]
    [DecidableEq S] [DecidableEq T] (US : Mat S) (UT : Mat T)
    (hS : UnitaryAt US) (hT : UnitaryAt UT) (m : ℕ) :
    (∀ j, UnitaryAt (sectorAction US UT m j)) ∧
      UnitaryAt (catalystAction US UT m) ∧
      UnitaryAt (sourceAction US UT m) ∧ UnitaryAt (targetAction US UT m) := by
  classical
  have hs (j : Fin (m + 1)) : UnitaryAt (sectorAction US UT m j) :=
    tensor_unitary _ _ (power_unitary US hS j.val)
      (power_unitary UT hT (m - j.val))
  have hc : UnitaryAt (catalystAction US UT m) := by
    convert diagonal_unitary (sectorAction US UT m) hs using 1
    rfl
  exact ⟨hs, hc, tensor_unitary _ _ hS hc, tensor_unitary _ _ hT hc⟩

theorem tensor_diagonal {J A : Type} {B : J → Type}
    (U : Mat A) (W : ∀ j, Mat (B j)) :
    tensor U (diagonal W) = jointDiagonal (fun j => tensor U (W j)) := by
  classical
  funext x y
  rcases x with ⟨a,i,x⟩
  rcases y with ⟨b,j,y⟩
  by_cases h : i = j
  · subst j; simp [tensor, diagonal, jointDiagonal]
  · simp [tensor, diagonal, jointDiagonal, h]

theorem sourceAction_eq_joint {S T : Type} (US : Mat S) (UT : Mat T) (m : ℕ) :
    sourceAction US UT m = jointDiagonal (sourceLocal US UT m) :=
  tensor_diagonal US (sectorAction US UT m)

theorem targetAction_eq_joint {S T : Type} (US : Mat S) (UT : Mat T) (m : ℕ) :
    targetAction US UT m = jointDiagonal (targetLocal US UT m) :=
  tensor_diagonal UT (sectorAction US UT m)

theorem relabel_trans {A B C : Type} (e : A ≃ B) (f : B ≃ C) (X : Mat A) :
    relabel (e.trans f) X = relabel f (relabel e X) := rfl

theorem relabel_ad {A B : Type} [Fintype A] [Fintype B]
    (e : A ≃ B) (U X : Mat A) :
    relabel e (ad U X) = ad (relabel e U) (relabel e X) := by
  apply Matrix.of.injective
  change (Matrix.of U * Matrix.of X * (Matrix.of U)ᴴ).submatrix e.symm e.symm =
    (Matrix.of U).submatrix e.symm e.symm *
      (Matrix.of X).submatrix e.symm e.symm *
        ((Matrix.of U).submatrix e.symm e.symm)ᴴ
  simp only [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]

theorem castTargetCount_operator {S T : Type} (US : Mat S) (UT : Mat T)
    (k : ℕ) {a b : ℕ} (h : a = b) :
    relabel (castTargetCount S T k h)
        (tensor US (tensor (power US k) (power UT a))) =
      tensor US (tensor (power US k) (power UT b)) := by
  cases h
  rfl

theorem ordinary_operator {S T : Type} (US : Mat S) (UT : Mat T)
    (m : ℕ) (k : Fin m) :
    relabel (ordinaryEquiv S T m k) (sourceLocal US UT m k.castSucc) =
      targetLocal US UT m k.succ := by
  change relabel ((castTargetCount S T k.val (remaining_succ m k)).trans
      (shuffle S T k.val (m - (k.val + 1))))
    (tensor US (tensor (power US k.val) (power UT (m - k.val)))) =
      tensor UT (tensor (power US (k.val + 1)) (power UT (m - (k.val + 1))))
  rw [relabel_trans, castTargetCount_operator]
  exact shuffle_atom US UT k.val (m - (k.val + 1))

theorem gather_operator {S T : Type} (US : Mat S) (UT : Mat T) (m : ℕ) :
    relabel (gatherLast S T m) (sourceLocal US UT m (Fin.last m)) =
      power US (m + 1) := by
  change relabel ((castTargetCount S T m (Nat.sub_self m)).trans (gather S T m))
    (tensor US (tensor (power US m) (power UT (m - m)))) = _
  rw [relabel_trans, castTargetCount_operator]
  exact gather_input US m

theorem split_operator {S T : Type} (US : Mat S) (UT : Mat T) (m : ℕ) :
    relabel (splitFirst S T m) (power UT (m + 1)) =
      targetLocal US UT m (0 : Fin (m + 1)) := by
  funext x y
  change UT x.1 y.1 * power UT m x.2.2 y.2.2 =
    UT x.1 y.1 * (1 * power UT m x.2.2 y.2.2)
  simp

/- Explicit rectangular intertwiner, derived from coordinate equality. -/
theorem permutation_intertwines {A B : Type} [Fintype A] [Fintype B]
    (e : A ≃ B) (U : Mat A) (V : Mat B) (h : relabel e U = V) :
    permutation e * Matrix.of U = Matrix.of V * permutation e := by
  classical
  have hp : permutation e * Matrix.of U * (permutation e)ᴴ = Matrix.of V := by
    rw [permutation_conjugate]
    simpa only [Equiv.symm_apply_apply] using congrArg Matrix.of h
  calc
    permutation e * Matrix.of U =
        (permutation e * Matrix.of U * (permutation e)ᴴ) * permutation e := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, permutation_isometry, Matrix.mul_one]
    _ = Matrix.of V * permutation e := by rw [hp]

theorem ordinary_intertwines {S T : Type} [Fintype S] [Fintype T]
    (US : Mat S) (UT : Mat T) (m : ℕ) (k : Fin m) :
    ordinaryLocal m k * Matrix.of (sourceLocal US UT m k.castSucc) =
      Matrix.of (targetLocal US UT m k.succ) * ordinaryLocal m k :=
  permutation_intertwines (ordinaryEquiv S T m k) _ _ (ordinary_operator US UT m k)

theorem gather_intertwines {S T : Type} [Fintype S] [Fintype T]
    (US : Mat S) (UT : Mat T) (m : ℕ) :
    permutation (gatherLast S T m) * Matrix.of (sourceLocal US UT m (Fin.last m)) =
      Matrix.of (power US (m + 1)) * permutation (gatherLast S T m) :=
  permutation_intertwines (gatherLast S T m) _ _ (gather_operator US UT m)

theorem split_intertwines {S T : Type} [Fintype S] [Fintype T]
    (US : Mat S) (UT : Mat T) (m : ℕ) :
    permutation (splitFirst S T m) * Matrix.of (power UT (m + 1)) =
      Matrix.of (targetLocal US UT m 0) * permutation (splitFirst S T m) :=
  permutation_intertwines (splitFirst S T m) _ _ (split_operator US UT m)

theorem ordinary_covariance {S T : Type} [Fintype S] [Fintype T]
    (US : Mat S) (UT : Mat T) (m : ℕ) (k : Fin m)
    (X : Mat (S × Sector S T m k.castSucc)) :
    ordinaryAt S T m k (ad (sourceLocal US UT m k.castSucc) X) =
      ad (targetLocal US UT m k.succ) (ordinaryAt S T m k X) := by
  rw [ordinaryAt_eq_relabel, ordinaryAt_eq_relabel, relabel_ad, ordinary_operator]

theorem final_covariance {S T : Type} [Fintype S] [Fintype T]
    (US : Mat S) (UT : Mat T) (m : ℕ)
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hF : ∀ X, F (ad (power US (m + 1)) X) =
      ad (power UT (m + 1)) (F X))
    (X : Mat (S × Sector S T m (Fin.last m))) :
    finalAt S T m F (ad (sourceLocal US UT m (Fin.last m)) X) =
      ad (targetLocal US UT m 0) (finalAt S T m F X) := by
  rw [finalAt_eq_gather_F_split, finalAt_eq_gather_F_split,
    relabel_ad, gather_operator, hF, relabel_ad, split_operator]

/- Genuine block-inclusion intertwiner for the supplied, actual direct sum. -/
theorem joint_mul_include {J A : Type} [Fintype A] [Fintype J]
    {B : J → Type} [∀ j, Fintype (B j)]
    (U : ∀ j, Mat (A × B j)) (j : J) :
    Matrix.of (jointDiagonal U) * includeSector A B j =
      includeSector A B j * Matrix.of (U j) := by
  classical
  rw [includeSector, mul_inclusion]
  ext x y
  rcases x with ⟨a,i,x⟩
  rcases y with ⟨b,y⟩
  by_cases h : i = j
  · subst i
    simp [jointDiagonal, Matrix.submatrix_apply, inclusion, sectorEmbedding_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
  · simp [jointDiagonal, Matrix.submatrix_apply, h, inclusion, Matrix.mul_apply]

theorem joint_adj {J A : Type} {B : J → Type}
    (U : ∀ j, Mat (A × B j)) :
    (Matrix.of (jointDiagonal U))ᴴ =
      Matrix.of (jointDiagonal (fun j => rawAdj (U j))) := by
  classical
  ext x y
  rcases x with ⟨a,i,x⟩
  rcases y with ⟨b,j,y⟩
  by_cases h : i = j
  · subst j
    simp [jointDiagonal, rawAdj, Matrix.conjTranspose_apply]
  · simp [jointDiagonal, h, Ne.symm h, Matrix.conjTranspose_apply]

theorem source_include_intertwines {S T : Type} [Fintype S] [Fintype T]
    (US : Mat S) (UT : Mat T) (m : ℕ) (j : Fin (m + 1)) :
    Matrix.of (sourceAction US UT m) * includeSector S (Sector S T m) j =
      includeSector S (Sector S T m) j * Matrix.of (sourceLocal US UT m j) := by
  rw [sourceAction_eq_joint]
  exact joint_mul_include _ j

theorem target_include_intertwines {S T : Type} [Fintype S] [Fintype T]
    (US : Mat S) (UT : Mat T) (m : ℕ) (j : Fin (m + 1)) :
    Matrix.of (targetAction US UT m) * includeSector T (Sector S T m) j =
      includeSector T (Sector S T m) j * Matrix.of (targetLocal US UT m j) := by
  rw [targetAction_eq_joint]
  exact joint_mul_include _ j

theorem include_adj_mul_joint {J A : Type} [Fintype A] [Fintype J]
    {B : J → Type} [∀ j, Fintype (B j)]
    (U : ∀ j, Mat (A × B j)) (j : J) :
    (includeSector A B j)ᴴ * Matrix.of (jointDiagonal U) =
      Matrix.of (U j) * (includeSector A B j)ᴴ := by
  have he := congrArg Matrix.conjTranspose
    (joint_mul_include (fun j => rawAdj (U j)) j)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    ← joint_adj, Matrix.conjTranspose_conjTranspose, matrix_rawAdj,
    Matrix.conjTranspose_conjTranspose] at he
  exact he

theorem compress_ad_joint {J A : Type} [Fintype A] [Fintype J]
    {B : J → Type} [∀ j, Fintype (B j)]
    (U : ∀ j, Mat (A × B j)) (X : Mat (A × Sigma B)) (j : J) :
    compress (ad (jointDiagonal U) X) j = ad (U j) (compress X j) := by
  apply Matrix.of.injective
  have hc₁ := compress_eq j (Matrix.of (ad (jointDiagonal U) X))
  have hc₂ := compress_eq j (Matrix.of X)
  simp only [Equiv.symm_apply_apply] at hc₁ hc₂
  rw [← hc₁, matrix_ad, matrix_ad, ← hc₂]
  calc
    (includeSector A B j)ᴴ *
        (Matrix.of (jointDiagonal U) * Matrix.of X * (Matrix.of (jointDiagonal U))ᴴ) *
          includeSector A B j =
      ((includeSector A B j)ᴴ * Matrix.of (jointDiagonal U)) * Matrix.of X *
        ((includeSector A B j)ᴴ * Matrix.of (jointDiagonal U))ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    _ = Matrix.of (U j) *
        ((includeSector A B j)ᴴ * Matrix.of X * includeSector A B j) *
          (Matrix.of (U j))ᴴ := by
      rw [include_adj_mul_joint]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]

theorem joint_ad_joint {J A : Type} [Fintype A] [Fintype J]
    {B : J → Type} [∀ j, Fintype (B j)]
    (U Y : ∀ j, Mat (A × B j)) :
    ad (jointDiagonal U) (jointDiagonal Y) =
      jointDiagonal (fun j => ad (U j) (Y j)) := by
  apply Matrix.of.injective
  rw [matrix_ad, jointDiagonal_eq_sum_place Y,
    jointDiagonal_eq_sum_place (fun j => ad (U j) (Y j))]
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  calc
    Matrix.of (jointDiagonal U) * place j (Matrix.of (Y j)) *
        (Matrix.of (jointDiagonal U))ᴴ =
      (Matrix.of (jointDiagonal U) * includeSector A B j) * Matrix.of (Y j) *
        (Matrix.of (jointDiagonal U) * includeSector A B j)ᴴ := by
      simp only [place, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = place j (Matrix.of (ad (U j) (Y j))) := by
      rw [joint_mul_include, matrix_ad]
      simp only [place, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem inputReindex_ad {J A : Type} [Fintype A] {B : J → Type}
    [∀ j, Fintype (B j)] {i j : J} (h : i = j)
    (U : ∀ j, Mat (A × B j)) (X : Mat (A × B i)) :
    inputReindex (B := B) h (ad (U i) X) =
      ad (U j) (inputReindex (B := B) h X) := by
  cases h
  rfl

theorem cyclicBranch_covariance {S T : Type} [Fintype S] [Fintype T]
    (US : Mat S) (UT : Mat T) (m : ℕ)
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hF : ∀ X, F (ad (power US (m + 1)) X) =
      ad (power UT (m + 1)) (F X)) (j : Fin (m + 1))
    (X : Mat (S × Sector S T m (cyclicPrevious m j))) :
    cyclicBranch m F j (ad (sourceLocal US UT m (cyclicPrevious m j)) X) =
      ad (targetLocal US UT m j) (cyclicBranch m F j X) := by
  revert X
  refine Fin.cases ?_ (fun k => ?_) j
  · intro X
    change finalAt S T m F
      (inputReindex (B := Sector S T m) (cyclicPrevious_zero m)
        (ad (sourceLocal US UT m (cyclicPrevious m 0)) X)) =
      ad (targetLocal US UT m 0)
        (finalAt S T m F (inputReindex (B := Sector S T m) (cyclicPrevious_zero m) X))
    rw [inputReindex_ad]
    exact final_covariance US UT m F hF _
  · intro X
    change ordinaryAt S T m k
      (inputReindex (B := Sector S T m) (cyclicPrevious_succ m k)
        (ad (sourceLocal US UT m (cyclicPrevious m k.succ)) X)) =
      ad (targetLocal US UT m k.succ)
        (ordinaryAt S T m k (inputReindex (B := Sector S T m) (cyclicPrevious_succ m k) X))
    rw [inputReindex_ad]
    exact ordinary_covariance US UT m k _

/- Pointwise all-input result for the SAME accepted actualCyclicMap.
UnitaryAt is proved above when the source/target matrices are genuine unitaries;
the covariance identity itself even holds for arbitrary matrices satisfying hF.
Neither the intended state nor a Kraus family occurs in this statement. -/
theorem actualCyclicMap_covariance {S T : Type} [Fintype S] [Fintype T]
    (US : Mat S) (UT : Mat T) (m : ℕ)
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hF : ∀ X, F (ad (power US (m + 1)) X) =
      ad (power UT (m + 1)) (F X))
    (X : Mat (S × Cat S T m)) :
    actualCyclicMap m F (ad (sourceAction US UT m) X) =
      ad (targetAction US UT m) (actualCyclicMap m F X) := by
  rw [sourceAction_eq_joint, targetAction_eq_joint]
  unfold actualCyclicMap fullChannel
  simp_rw [compress_ad_joint, cyclicBranch_covariance US UT m F hF]
  exact (joint_ad_joint (targetLocal US UT m)
    (fun j => cyclicBranch m F j (compress X (cyclicPrevious m j)))).symm

/- Finite-dimensional ordinary group-law and topology lift, entrywise.
The laws below apply to ACTUAL recursive products/direct sums, with no Lie,
compactness, Haar measure, tomography, or state-invariance hypothesis. -/
theorem diagonal_rawMul {J : Type} [Fintype J] {B : J → Type}
    [∀ j, Fintype (B j)] (U V : ∀ j, Mat (B j)) :
    diagonal (fun j => rawMul (U j) (V j)) = rawMul (diagonal U) (diagonal V) := by
  apply Matrix.of.injective
  simp only [matrix_rawMul, diagonal_matrix]
  exact Matrix.blockDiagonal'_mul _ _

theorem sectorAction_rawMul {S T : Type} [Fintype S] [Fintype T]
    (US VS : Mat S) (UT VT : Mat T) (m : ℕ) (j : Fin (m + 1)) :
    sectorAction (rawMul US VS) (rawMul UT VT) m j =
      rawMul (sectorAction US UT m j) (sectorAction VS VT m j) := by
  unfold sectorAction atom
  rw [power_rawMul, power_rawMul, tensor_rawMul]

theorem catalystAction_rawMul {S T : Type} [Fintype S] [Fintype T]
    (US VS : Mat S) (UT VT : Mat T) (m : ℕ) :
    catalystAction (rawMul US VS) (rawMul UT VT) m =
      rawMul (catalystAction US UT m) (catalystAction VS VT m) := by
  change diagonal (fun j => sectorAction (rawMul US VS) (rawMul UT VT) m j) = _
  simp_rw [sectorAction_rawMul]
  exact diagonal_rawMul _ _

theorem sourceAction_rawMul {S T : Type} [Fintype S] [Fintype T]
    (US VS : Mat S) (UT VT : Mat T) (m : ℕ) :
    sourceAction (rawMul US VS) (rawMul UT VT) m =
      rawMul (sourceAction US UT m) (sourceAction VS VT m) := by
  unfold sourceAction
  rw [catalystAction_rawMul, tensor_rawMul]

theorem targetAction_rawMul {S T : Type} [Fintype S] [Fintype T]
    (US VS : Mat S) (UT VT : Mat T) (m : ℕ) :
    targetAction (rawMul US VS) (rawMul UT VT) m =
      rawMul (targetAction US UT m) (targetAction VS VT m) := by
  unfold targetAction
  rw [catalystAction_rawMul, tensor_rawMul]

theorem diagonal_rawOne {J : Type} {B : J → Type} [∀ j, DecidableEq (B j)] :
    diagonal (fun j => rawOne (B j)) = rawOne (Sigma B) := by
  classical
  apply Matrix.of.injective
  simp only [diagonal_matrix, matrix_rawOne]
  convert (Matrix.blockDiagonal'_one (m' := B) (α := ℂ)) using 1

theorem actual_actions_rawOne {S T : Type} [DecidableEq S] [DecidableEq T] (m : ℕ) :
    catalystAction (rawOne S) (rawOne T) m = rawOne (Cat S T m) ∧
      sourceAction (rawOne S) (rawOne T) m = rawOne (S × Cat S T m) ∧
      targetAction (rawOne S) (rawOne T) m = rawOne (T × Cat S T m) := by
  classical
  have hs (j : Fin (m + 1)) :
      sectorAction (rawOne S) (rawOne T) m j = rawOne (Sector S T m j) := by
    unfold sectorAction atom
    rw [power_rawOne_ofDecidableEq, power_rawOne_ofDecidableEq, tensor_rawOne]
  have hc : catalystAction (rawOne S) (rawOne T) m = rawOne (Cat S T m) := by
    change diagonal (fun j => sectorAction (rawOne S) (rawOne T) m j) = _
    simp_rw [hs]
    let _ : DecidableEq (Fin (m + 1)) := fun a b => Classical.propDecidable (a = b)
    calc
      _ = @rawOne (Sigma (Sector S T m)) _ :=
        diagonal_rawOne (J := Fin (m + 1)) (B := Sector S T m)
      _ = _ := by
        apply congrArg (fun d : DecidableEq (Cat S T m) => @rawOne (Cat S T m) d)
        exact Subsingleton.elim _ _
  refine ⟨hc, ?_, ?_⟩
  · change tensor (rawOne S) (catalystAction (rawOne S) (rawOne T) m) = _
    rw [hc, tensor_rawOne]
  · change tensor (rawOne T) (catalystAction (rawOne S) (rawOne T) m) = _
    rw [hc, tensor_rawOne]

theorem continuous_tensor {G A B : Type} [TopologicalSpace G]
    (U : G → Mat A) (V : G → Mat B) (hU : Continuous U) (hV : Continuous V) :
    Continuous (fun g => tensor (U g) (V g)) := by
  apply continuous_pi
  intro x
  apply continuous_pi
  intro y
  exact ((continuous_apply y.1).comp ((continuous_apply x.1).comp hU)).mul
    ((continuous_apply y.2).comp ((continuous_apply x.2).comp hV))

theorem continuous_power {G A : Type} [TopologicalSpace G]
    (U : G → Mat A) (hU : Continuous U) (k : ℕ) :
    Continuous (fun g => power (U g) k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih => exact continuous_tensor U (fun g => power (U g) k) hU ih

theorem continuous_diagonal {G J : Type} [TopologicalSpace G] {B : J → Type}
    (U : ∀ j, G → Mat (B j)) (hU : ∀ j, Continuous (U j)) :
    Continuous (fun g => diagonal (fun j => U j g)) := by
  classical
  apply continuous_pi
  rintro ⟨i,x⟩
  apply continuous_pi
  rintro ⟨j,y⟩
  by_cases h : i = j
  · subst j
    simpa [diagonal, Function.comp_def] using
      (continuous_apply y).comp ((continuous_apply x).comp (hU i))
  · simpa [diagonal, h] using (continuous_const : Continuous (fun _ : G => (0 : ℂ)))

theorem actual_actions_continuous {G S T : Type} [TopologicalSpace G]
    (US : G → Mat S) (UT : G → Mat T) (hS : Continuous US) (hT : Continuous UT)
    (m : ℕ) :
    Continuous (fun g => catalystAction (US g) (UT g) m) ∧
      Continuous (fun g => sourceAction (US g) (UT g) m) ∧
      Continuous (fun g => targetAction (US g) (UT g) m) := by
  have hs (j : Fin (m + 1)) :
      Continuous (fun g => sectorAction (US g) (UT g) m j) :=
    continuous_tensor _ _ (continuous_power US hS j.val)
      (continuous_power UT hT (m - j.val))
  have hc : Continuous (fun g => catalystAction (US g) (UT g) m) :=
    continuous_diagonal _ hs
  exact ⟨hc, continuous_tensor _ _ hS hc, continuous_tensor _ _ hT hc⟩

theorem actualCyclicMap_group_covariance {G S T : Type}
    [Fintype S] [Fintype T] (US : G → Mat S) (UT : G → Mat T) (m : ℕ)
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hF : ∀ g X, F (ad (power (US g) (m + 1)) X) =
      ad (power (UT g) (m + 1)) (F X))
    (g : G) (X : Mat (S × Cat S T m)) :
    actualCyclicMap m F (ad (sourceAction (US g) (UT g) m) X) =
      ad (targetAction (US g) (UT g) m) (actualCyclicMap m F X) :=
  actualCyclicMap_covariance (US g) (UT g) m F (hF g) X

end C126TypedCyclicActualCovariance
