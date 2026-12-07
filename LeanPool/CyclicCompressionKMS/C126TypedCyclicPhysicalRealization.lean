/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126TypedCyclicActualReturn

/-! Finite rectangular Kraus realization of the typed cyclic map.
The physical claims use an upstream Kraus representation on all inputs and its completeness. -/

@[expose] public section

noncomputable section
namespace C126TypedCyclicPhysicalRealization
open C126TypedCyclicDraft
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable

/-- A complex rectangular matrix with codomain row indices and domain column indices. -/
abbrev Rect (B A : Type) := Matrix B A ℂ

/-- The matrix of a coordinate embedding whose columns are the corresponding unit vectors. -/
def inclusion {A B : Type} (e : A ↪ B) : Rect B A := by
  classical
  exact fun b a => if b = e a then 1 else 0

theorem adj_inclusion_mul {A B C : Type} [Fintype B]
    (e : A ↪ B) (M : Rect B C) :
    (inclusion e)ᴴ * M = M.submatrix e id := by
  classical
  ext a c
  simp [inclusion, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem mul_inclusion {A B C : Type} [Fintype B]
    (e : A ↪ B) (M : Rect C B) :
    M * inclusion e = M.submatrix id e := by
  classical
  ext c a
  simp [inclusion, Matrix.mul_apply]

theorem inclusion_isometry {A B : Type} [Fintype B] [DecidableEq A]
    (e : A ↪ B) : (inclusion e)ᴴ * inclusion e = (1 : Rect A A) := by
  classical
  rw [adj_inclusion_mul]
  ext a b
  simp [inclusion, Matrix.submatrix_apply, e.injective.eq_iff, Matrix.one_apply]

/-- The basis permutation matrix associated with a coordinate equivalence. -/
def permutation {A B : Type} (e : A ≃ B) : Rect B A :=
  inclusion e.toEmbedding

theorem permutation_mul {A B C : Type} [Fintype A]
    (e : A ≃ B) (M : Rect A C) :
    permutation e * M = M.submatrix e.symm id := by
  classical
  ext b c
  simp [permutation, inclusion, Matrix.mul_apply, ← e.symm_apply_eq]

theorem permutation_conjugate {A B : Type} [Fintype A]
    (e : A ≃ B) (X : Rect A A) :
    permutation e * X * (permutation e)ᴴ = Matrix.of (relabel e (Matrix.of.symm X)) := by
  classical
  rw [permutation_mul]
  ext b c
  simp [permutation, inclusion, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, ← e.symm_apply_eq, relabel]

theorem permutation_isometry {A B : Type} [Fintype B] [DecidableEq A]
    (e : A ≃ B) : (permutation e)ᴴ * permutation e = (1 : Rect A A) :=
  inclusion_isometry e.toEmbedding

/-- The embedding that keeps the external coordinate and attaches a fixed sector label. -/
def sectorEmbedding {J A : Type} {B : J → Type} (j : J) :
    (A × B j) ↪ (A × Sigma B) where
  toFun x := (x.1, ⟨j, x.2⟩)
  inj' := by rintro ⟨a,x⟩ ⟨b,y⟩ h; cases h; rfl

@[simp] theorem sectorEmbedding_apply {J A : Type} {B : J → Type} (j : J) (x : A × B j) :
    sectorEmbedding j x = (x.1, (⟨j,x.2⟩ : Sigma B)) := rfl

/-- The inclusion matrix of one sector into the full flagged space, with the external coordinate
retained. -/
def includeSector {J : Type} (A : Type) (B : J → Type) (j : J) :
    Rect (A × Sigma B) (A × B j) := inclusion (sectorEmbedding j)

theorem compress_eq {J A : Type} [Fintype A] [Fintype J]
    {B : J → Type} [∀ j, Fintype (B j)]
    (j : J) (X : Rect (A × Sigma B) (A × Sigma B)) :
    (includeSector A B j)ᴴ * X * includeSector A B j =
      Matrix.of (compress (Matrix.of.symm X) j) := by
  rw [includeSector, adj_inclusion_mul, mul_inclusion]
  rfl

/-- The matrix obtained by placing a joint sector matrix into the corresponding diagonal block. -/
def place {J A : Type} [Fintype A] {B : J → Type} [∀ j, Fintype (B j)]
    (j : J) (Y : Rect (A × B j) (A × B j)) : Rect (A × Sigma B) (A × Sigma B) :=
  includeSector A B j * Y * (includeSector A B j)ᴴ

theorem place_same {J A : Type} [Fintype A] {B : J → Type}
    [∀ j, Fintype (B j)] (j : J) (Y : Rect (A × B j) (A × B j)) (a b : A) (x y : B j) :
    place j Y (a, ⟨j,x⟩) (b, ⟨j,y⟩) = Y (a,x) (b,y) := by
  classical
  simp [place, includeSector, inclusion, sectorEmbedding_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, ite_and, apply_ite]

theorem place_other_left {J A : Type} [Fintype A] {B : J → Type}
    [∀ j, Fintype (B j)] (j i k : J) (Y : Rect (A × B j) (A × B j))
    (a b : A) (x : B i) (y : B k) (h : i ≠ j) :
    place j Y (a, ⟨i,x⟩) (b, ⟨k,y⟩) = 0 := by
  classical
  have hn (z : A × B j) : (a, (⟨i,x⟩ : Sigma B)) ≠ (z.1, ⟨j,z.2⟩) := by
    intro he; exact h (congrArg (fun u : A × Sigma B => u.2.1) he)
  simp [place, includeSector, inclusion, Matrix.mul_apply, sectorEmbedding_apply, hn]

theorem place_other_right {J A : Type} [Fintype A] {B : J → Type}
    [∀ j, Fintype (B j)] (j i k : J) (Y : Rect (A × B j) (A × B j))
    (a b : A) (x : B i) (y : B k) (h : k ≠ j) :
    place j Y (a, ⟨i,x⟩) (b, ⟨k,y⟩) = 0 := by
  classical
  have hn (z : A × B j) : (b, (⟨k,y⟩ : Sigma B)) ≠ (z.1, ⟨j,z.2⟩) := by
    intro he; exact h (congrArg (fun u : A × Sigma B => u.2.1) he)
  simp [place, includeSector, inclusion, Matrix.mul_apply, Matrix.conjTranspose_apply,
    sectorEmbedding_apply, hn]

theorem jointDiagonal_eq_sum_place {J A : Type} [Fintype A] [Fintype J]
    {B : J → Type} [∀ j, Fintype (B j)] (Y : ∀ j, Rect (A × B j) (A × B j)) :
    Matrix.of (jointDiagonal Y) = ∑ j, place j (Y j) := by
  classical
  ext u v
  rcases u with ⟨a,i,x⟩
  rcases v with ⟨b,k,y⟩
  simp only [Matrix.sum_apply]
  by_cases h : i = k
  · subst k
    rw [Finset.sum_eq_single i]
    · simp [jointDiagonal, place_same]
    · intro j _ hj
      exact place_other_left j i i (Y j) a b x y (Ne.symm hj)
    · simp
  · have hz : ∀ j, place j (Y j) (a,⟨i,x⟩) (b,⟨k,y⟩) = 0 := by
      intro j
      by_cases hi : i = j
      · subst j
        exact place_other_right i i k (Y i) a b x y (Ne.symm h)
      · exact place_other_left j i k (Y j) a b x y hi
    simp [jointDiagonal, h, hz]

theorem sector_resolution {J A : Type} [Fintype A] [Fintype J]
    {B : J → Type} [∀ j, Fintype (B j)] :
    (∑ j, includeSector A B j * (includeSector A B j)ᴴ) =
      (1 : Rect (A × Sigma B) (A × Sigma B)) := by
  classical
  have hj : Matrix.of (jointDiagonal (fun j => (1 : Rect (A × B j) (A × B j)))) =
      (1 : Rect (A × Sigma B) (A × Sigma B)) := by
    ext u v
    rcases u with ⟨a,i,x⟩
    rcases v with ⟨b,k,y⟩
    by_cases h : i = k
    · subst k; simp [jointDiagonal, Matrix.one_apply, Prod.mk.injEq]
    · have hn : (a, (⟨i,x⟩ : Sigma B)) ≠ (b, ⟨k,y⟩) := by
        intro he; exact h (congrArg (fun u : A × Sigma B => u.2.1) he)
      simp [jointDiagonal, h, hn]
  rw [jointDiagonal_eq_sum_place] at hj
  ext u v
  have he := congrFun (congrFun hj u) v
  simpa [place, Matrix.sum_apply] using he

end C126TypedCyclicPhysicalRealization

namespace C126TypedCyclicPhysicalRealization
open C126TypedCyclicDraft
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable

/-- The action on a matrix by summing its conjugations with the given Kraus operators. -/
def applyKraus {A B R : Type} [Fintype A] [Fintype R]
    (V : R → Rect B A) (X : Rect A A) : Rect B B :=
  ∑ r, V r * X * (V r)ᴴ

/-- The condition that the summed adjoint products of the Kraus operators equal the input identity.
-/
def Complete {A B R : Type} [Fintype B] [Fintype R] [DecidableEq A]
    (V : R → Rect B A) : Prop := ∑ r, (V r)ᴴ * V r = (1 : Rect A A)

/-- The condition that the Kraus formula agrees with the given linear map on every input. -/
def Represents {A B R : Type} [Fintype A] [Fintype R]
    (V : R → Rect B A) (F : Mat A →ₗ[ℂ] Mat B) : Prop :=
  ∀ X : Mat A, Matrix.of (F X) = applyKraus V (Matrix.of X)

/-- The coordinate equivalence implementing an ordinary shift between two neighboring sectors. -/
def ordinaryEquiv (S T : Type) (m : ℕ) (k : Fin m) :
    (S × Sector S T m k.castSucc) ≃ (T × Sector S T m k.succ) :=
  (castTargetCount S T k.val (remaining_succ m k)).trans
    (shuffle S T k.val (m - (k.val + 1)))

/-- The equivalence gathering the source input and last catalyst sector into a source tensor-power
basis. -/
def gatherLast (S T : Type) (m : ℕ) :
    (S × Sector S T m (Fin.last m)) ≃ Basis S (m + 1) :=
  (castTargetCount S T m (Nat.sub_self m)).trans (gather S T m)

/-- The equivalence splitting the target tensor-power basis into the emitted target and first
catalyst sector. -/
def splitFirst (S T : Type) (m : ℕ) :
    Basis T (m + 1) ≃ (T × Sector S T m (0 : Fin (m + 1))) := split S T m

theorem ordinaryAt_eq_relabel (S T : Type) (m : ℕ) (k : Fin m)
    (X : Mat (S × Sector S T m k.castSucc)) :
    ordinaryAt S T m k X = relabel (ordinaryEquiv S T m k) X := rfl

theorem finalAt_eq_gather_F_split (S T : Type) (m : ℕ)
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (X : Mat (S × Sector S T m (Fin.last m))) :
    finalAt S T m F X =
      relabel (splitFirst S T m) (F (relabel (gatherLast S T m) X)) := rfl

section Finite
variable {S T : Type} [Fintype S] [Fintype T]

/-- The permutation matrix for the ordinary shift on one sector. -/
def ordinaryLocal (m : ℕ) (k : Fin m) :
    Rect (T × Sector S T m k.succ) (S × Sector S T m k.castSucc) :=
  permutation (ordinaryEquiv S T m k)

/-- The Kraus operator for the final branch between the last and first sectors after the basis
relabellings. -/
def finalLocal {R : Type} (m : ℕ)
    (V : R → Rect (Basis T (m + 1)) (Basis S (m + 1))) (r : R) :
    Rect (T × Sector S T m (0 : Fin (m + 1))) (S × Sector S T m (Fin.last m)) :=
  permutation (splitFirst S T m) * V r * permutation (gatherLast S T m)

/-- The rectangular matrix that acts as the local operator from sector `i` to sector `j`. -/
def liftLocal {J A D : Type} [Fintype A] [Fintype D] {B : J → Type}
    [∀ j, Fintype (B j)] (i j : J) (K : Rect (D × B j) (A × B i)) :
    Rect (D × Sigma B) (A × Sigma B) :=
  includeSector D B j * K * (includeSector A B i)ᴴ

theorem lift_conjugate {J A D : Type} [Fintype A] [Fintype D] [Fintype J]
    {B : J → Type} [∀ j, Fintype (B j)] (i j : J)
    (K : Rect (D × B j) (A × B i)) (X : Rect (A × Sigma B) (A × Sigma B)) :
    liftLocal i j K * X * (liftLocal i j K)ᴴ =
      place j (K * (Matrix.of (compress (Matrix.of.symm X) i)) * Kᴴ) := by
  rw [← compress_eq i X]
  simp only [liftLocal, place, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem lift_weight {J A D : Type} [Fintype A] [Fintype D] [Fintype J]
    {B : J → Type} [∀ j, Fintype (B j)] (i j : J)
    (K : Rect (D × B j) (A × B i)) :
    (liftLocal i j K)ᴴ * liftLocal i j K = place i (Kᴴ * K) := by
  have he : (includeSector D B j)ᴴ * includeSector D B j = (1 : Rect (D × B j) (D × B j)) :=
    inclusion_isometry (sectorEmbedding (A := D) (B := B) j)
  calc
    (liftLocal i j K)ᴴ * liftLocal i j K =
      includeSector A B i * (Kᴴ * ((includeSector D B j)ᴴ * includeSector D B j) * K) *
        (includeSector A B i)ᴴ := by
      simp only [liftLocal, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = place i (Kᴴ * K) := by rw [he]; simp [place]

/-- The ordinary shift Kraus operator lifted to the full cyclic catalyst space. -/
def ordinaryGlobal (m : ℕ) (k : Fin m) :
    Rect (T × Cat S T m) (S × Cat S T m) :=
  liftLocal k.castSucc k.succ (ordinaryLocal m k)

/-- The final-branch Kraus operator lifted to the full cyclic catalyst space. -/
def finalGlobal {R : Type} (m : ℕ)
    (V : R → Rect (Basis T (m + 1)) (Basis S (m + 1))) (r : R) :
    Rect (T × Cat S T m) (S × Cat S T m) :=
  liftLocal (Fin.last m) (0 : Fin (m + 1)) (finalLocal m V r)

/-- The complete list of Kraus operators from the ordinary shifts and the final branch. -/
def physicalKraus {R : Type} (m : ℕ)
    (V : R → Rect (Basis T (m + 1)) (Basis S (m + 1))) :
    Sum (Fin m) R → Rect (T × Cat S T m) (S × Cat S T m) :=
  Sum.elim (ordinaryGlobal m) (finalGlobal m V)

/-- The cyclic map obtained by applying the full physical Kraus family. -/
def physicalCyclicMap {R : Type} [Fintype R] (m : ℕ)
    (V : R → Rect (Basis T (m + 1)) (Basis S (m + 1)))
    (X : Rect (S × Cat S T m) (S × Cat S T m)) :
    Rect (T × Cat S T m) (T × Cat S T m) := applyKraus (physicalKraus m V) X

end Finite
end C126TypedCyclicPhysicalRealization

namespace C126TypedCyclicPhysicalRealization
open C126TypedCyclicDraft
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable
section Main
variable {S T R : Type} [Fintype S] [Fintype T] [Fintype R]

theorem ordinaryLocal_action (m : ℕ) (k : Fin m)
    (X : Rect (S × Sector S T m k.castSucc) (S × Sector S T m k.castSucc)) :
    ordinaryLocal (S := S) (T := T) m k * X * (ordinaryLocal (S := S) (T := T) m k)ᴴ =
      Matrix.of (ordinaryAt S T m k (Matrix.of.symm X)) := by
  rw [ordinaryAt_eq_relabel]
  exact permutation_conjugate (ordinaryEquiv S T m k) X

theorem finalLocal_action (m : ℕ)
    (V : R → Rect (Basis T (m + 1)) (Basis S (m + 1)))
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hF : Represents V F)
    (X : Rect (S × Sector S T m (Fin.last m)) (S × Sector S T m (Fin.last m))) :
    applyKraus (finalLocal m V) X = Matrix.of (finalAt S T m F (Matrix.of.symm X)) := by
  rw [finalAt_eq_gather_F_split]
  have hs := permutation_conjugate (splitFirst S T m)
    (Matrix.of (F (relabel (gatherLast S T m) (Matrix.of.symm X))))
  simp only [Equiv.symm_apply_apply] at hs
  rw [← hs]
  rw [hF]
  change (∑ r, finalLocal m V r * X * (finalLocal m V r)ᴴ) =
    permutation (splitFirst S T m) *
      (∑ r, V r * Matrix.of (relabel (gatherLast S T m) (Matrix.of.symm X)) * (V r)ᴴ) *
      (permutation (splitFirst S T m))ᴴ
  rw [← permutation_conjugate (gatherLast S T m) X]
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  simp only [finalLocal, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem place_sum {J A Q : Type} [Fintype A] [Fintype Q]
    {B : J → Type} [∀ j, Fintype (B j)] (j : J)
    (Y : Q → Rect (A × B j) (A × B j)) :
    (∑ q, place j (Y q)) = place j (∑ q, Y q) := by
  simp only [place, Matrix.mul_sum, Matrix.sum_mul]

theorem inputReindex_compress {J A : Type} {B : J → Type}
    {i j : J} (h : i = j) (X : Mat (A × Sigma B)) :
    inputReindex (B := B) h (compress X i) = compress X j := by
  cases h
  rfl

theorem jointDiagonal_raw_eq_sum_place {J A : Type} [Fintype A] [Fintype J]
    {B : J → Type} [∀ j, Fintype (B j)] (Y : ∀ j, Mat (A × B j)) :
    Matrix.of (jointDiagonal Y) = ∑ j, place j (Matrix.of (Y j)) := by
  exact jointDiagonal_eq_sum_place (fun j => Matrix.of (Y j))

omit [Fintype S] [Fintype T] in
theorem actual_zero (m : ℕ)
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (X : Mat (S × Cat S T m)) :
    cyclicBranch m F (0 : Fin (m + 1)) (compress X (cyclicPrevious m 0)) =
      finalAt S T m F (compress X (Fin.last m)) := by
  change finalAt S T m F (inputReindex (B := Sector S T m) (cyclicPrevious_zero m)
    (compress X (cyclicPrevious m 0))) = _
  rw [inputReindex_compress]

omit [Fintype S] [Fintype T] in
theorem actual_succ (m : ℕ)
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (X : Mat (S × Cat S T m)) (k : Fin m) :
    cyclicBranch m F k.succ (compress X (cyclicPrevious m k.succ)) =
      ordinaryAt S T m k (compress X k.castSucc) := by
  change ordinaryAt S T m k (inputReindex (B := Sector S T m) (cyclicPrevious_succ m k)
    (compress X (cyclicPrevious m k.succ))) = _
  rw [inputReindex_compress]

/- ALL matrices X, including arbitrary off-diagonal flag coherences; m may be zero. -/
theorem physicalCyclicMap_eq_actualCyclicMap (m : ℕ)
    (V : R → Rect (Basis T (m + 1)) (Basis S (m + 1)))
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hF : Represents V F)
    (X : Rect (S × Cat S T m) (S × Cat S T m)) :
    physicalCyclicMap m V X = Matrix.of (actualCyclicMap m F (Matrix.of.symm X)) := by
  unfold physicalCyclicMap applyKraus
  rw [Fintype.sum_sum_type]
  simp only [physicalKraus, Sum.elim_inl, Sum.elim_inr, ordinaryGlobal, finalGlobal,
    lift_conjugate]
  have ho (k : Fin m) : place k.succ
      (ordinaryLocal (S := S) (T := T) m k *
        Matrix.of (compress (Matrix.of.symm X) k.castSucc) *
        (ordinaryLocal (S := S) (T := T) m k)ᴴ) =
      place k.succ (Matrix.of (ordinaryAt S T m k (compress (Matrix.of.symm X) k.castSucc))) := by
    rw [ordinaryLocal_action]
    simp only [Equiv.symm_apply_apply]
  simp_rw [ho]
  rw [place_sum]
  have hf := finalLocal_action m V F hF (Matrix.of (compress (Matrix.of.symm X) (Fin.last m)))
  change (∑ k : Fin m, place k.succ
      (Matrix.of (ordinaryAt S T m k (compress (Matrix.of.symm X) k.castSucc)))) +
        place (0 : Fin (m + 1))
          (applyKraus (finalLocal m V) (Matrix.of (compress (Matrix.of.symm X) (Fin.last m)))) = _
  rw [hf]
  unfold actualCyclicMap fullChannel
  rw [jointDiagonal_raw_eq_sum_place, Fin.sum_univ_succ]
  simp only [actual_zero, actual_succ, Equiv.symm_apply_apply]
  exact add_comm _ _

end Main
end C126TypedCyclicPhysicalRealization

namespace C126TypedCyclicPhysicalRealization
open C126TypedCyclicDraft
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable

section Channel
variable {S T R : Type} [Fintype S] [Fintype T] [Fintype R]

theorem ordinaryLocal_isometry (m : ℕ) (k : Fin m) :
    (ordinaryLocal (S := S) (T := T) m k)ᴴ * ordinaryLocal m k =
      (1 : Rect (S × Sector S T m k.castSucc) (S × Sector S T m k.castSucc)) :=
  permutation_isometry (ordinaryEquiv S T m k)

theorem finalLocal_complete (m : ℕ)
    (V : R → Rect (Basis T (m + 1)) (Basis S (m + 1)))
    (hV : Complete V) : Complete (finalLocal m V) := by
  have hh := permutation_isometry (splitFirst S T m)
  have hg := permutation_isometry (gatherLast S T m)
  change (∑ r, (V r)ᴴ * V r) = (1 : Rect (Basis S (m + 1)) (Basis S (m + 1))) at hV
  change (∑ r, (finalLocal m V r)ᴴ * finalLocal m V r) = _
  calc
    (∑ r, (finalLocal m V r)ᴴ * finalLocal m V r) =
      (permutation (gatherLast S T m))ᴴ * (∑ r, (V r)ᴴ * V r) *
        permutation (gatherLast S T m) := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      calc
        (finalLocal m V r)ᴴ * finalLocal m V r =
          (permutation (gatherLast S T m))ᴴ *
            ((V r)ᴴ * ((permutation (splitFirst S T m))ᴴ * permutation (splitFirst S T m)) * V r) *
              permutation (gatherLast S T m) := by
          simp only [finalLocal, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = _ := by rw [hh]; simp only [Matrix.mul_one]
    _ = _ := by rw [hV]; simpa only [Matrix.mul_one] using hg

theorem physicalKraus_complete (m : ℕ)
    (V : R → Rect (Basis T (m + 1)) (Basis S (m + 1)))
    (hV : Complete V) : Complete (physicalKraus m V) := by
  change (∑ z, (physicalKraus m V z)ᴴ * physicalKraus m V z) = _
  rw [Fintype.sum_sum_type]
  simp only [physicalKraus, Sum.elim_inl, Sum.elim_inr, ordinaryGlobal, finalGlobal,
    lift_weight]
  simp_rw [ordinaryLocal, permutation_isometry]
  rw [place_sum]
  have hf := finalLocal_complete m V hV
  unfold Complete at hf
  rw [hf]
  have hs := sector_resolution (A := S) (B := Sector S T m)
  have hp : (∑ j : Fin (m + 1), place j (1 : Rect (S × Sector S T m j) (S × Sector S T m j))) =
      (1 : Rect (S × Cat S T m) (S × Cat S T m)) := by
    ext u v
    have he := congrFun (congrFun hs u) v
    by_cases huv : u = v <;>
      simpa [place, Matrix.sum_apply, Matrix.one_apply, huv] using he
  rw [Fin.sum_univ_castSucc] at hp
  exact hp

end Channel

theorem applyKraus_trace {A B R : Type} [Fintype A] [Fintype B] [Fintype R] [DecidableEq A]
    (V : R → Rect B A) (hV : Complete V) (X : Rect A A) :
    Matrix.trace (applyKraus V X) = Matrix.trace X := by
  change (∑ r, (V r)ᴴ * V r) = (1 : Rect A A) at hV
  unfold applyKraus
  rw [Matrix.trace_sum]
  calc
    (∑ r, Matrix.trace (V r * X * (V r)ᴴ)) =
      ∑ r, Matrix.trace (((V r)ᴴ * V r) * X) := by
      apply Finset.sum_congr rfl
      intro r _
      exact Matrix.trace_mul_cycle (V r) X (V r)ᴴ
    _ = Matrix.trace ((∑ r, (V r)ᴴ * V r) * X) := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
    _ = Matrix.trace X := by rw [hV, Matrix.one_mul]

theorem applyKraus_posSemidef {A B R : Type} [Fintype A] [Fintype R]
    (V : R → Rect B A) (X : Rect A A) (hX : X.PosSemidef) :
    (applyKraus V X).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro r _
  exact hX.mul_mul_conjTranspose_same (V r)

theorem actualCyclicMap_trace {S T R : Type} [Fintype S] [Fintype T] [Fintype R]
    (m : ℕ) (V : R → Rect (Basis T (m + 1)) (Basis S (m + 1)))
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hF : Represents V F) (hV : Complete V)
    (X : Mat (S × Cat S T m)) : tr (actualCyclicMap m F X) = tr X := by
  have he := physicalCyclicMap_eq_actualCyclicMap m V F hF (Matrix.of X)
  simp only [Equiv.symm_apply_apply] at he
  change Matrix.trace (Matrix.of (actualCyclicMap m F X)) = Matrix.trace (Matrix.of X)
  rw [← he]
  exact applyKraus_trace (physicalKraus m V) (physicalKraus_complete m V hV) (Matrix.of X)

theorem actualCyclicMap_posSemidef {S T R : Type} [Fintype S] [Finite T] [Fintype R]
    (m : ℕ) (V : R → Rect (Basis T (m + 1)) (Basis S (m + 1)))
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hF : Represents V F) (X : Mat (S × Cat S T m))
    (hX : (Matrix.of X).PosSemidef) : (Matrix.of (actualCyclicMap m F X)).PosSemidef := by
  let _ : Fintype T := Fintype.ofFinite T
  have he := physicalCyclicMap_eq_actualCyclicMap m V F hF (Matrix.of X)
  simp only [Equiv.symm_apply_apply] at he
  rw [← he]
  exact applyKraus_posSemidef (physicalKraus m V) (Matrix.of X) hX

end C126TypedCyclicPhysicalRealization

namespace C126TypedCyclicPhysicalRealization
open C126TypedCyclicDraft
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable

/- The ordinary id_W tensor map: every (w,v) block is acted on by Φ,
including w ≠ v. This is not dephasing of an outside reference. -/
/-- The amplification that applies the given map to every block of the reference index. -/
def amplify {A B W : Type} (Φ : Rect A A → Rect B B)
    (Z : Rect (W × A) (W × A)) : Rect (W × B) (W × B) :=
  Matrix.of fun x y => Φ (Matrix.of fun a b => Z (x.1,a) (y.1,b)) x.2 y.2

/-- The Kraus operator tensored with the identity on the reference space. -/
def amplifiedKraus {A B : Type} (W : Type) (K : Rect B A) :
    Rect (W × B) (W × A) :=
  Matrix.of fun x y => if x.1 = y.1 then K x.2 y.2 else 0

theorem amplified_conjugate {A B W : Type} [Fintype A] [Fintype W]
    (K : Rect B A) (Z : Rect (W × A) (W × A)) (w v : W) (b c : B) :
    (amplifiedKraus W K * Z * (amplifiedKraus W K)ᴴ) (w,b) (v,c) =
      (K * Matrix.of (fun a a' => Z (w,a) (v,a')) * Kᴴ) b c := by
  classical
  simp [amplifiedKraus, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, apply_ite]

theorem amplify_applyKraus {A B R W : Type} [Fintype A] [Fintype R] [Fintype W]
    (V : R → Rect B A) (Z : Rect (W × A) (W × A)) :
    amplify (applyKraus V) Z = applyKraus (fun r => amplifiedKraus W (V r)) Z := by
  ext x y
  rcases x with ⟨w,b⟩
  rcases y with ⟨v,c⟩
  simp only [amplify, Matrix.of_apply, applyKraus, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  exact (amplified_conjugate (V r) Z w v b c).symm

theorem amplify_applyKraus_posSemidef {A B R W : Type}
    [Fintype A] [Fintype R] [Finite W]
    (V : R → Rect B A) (Z : Rect (W × A) (W × A)) (hZ : Z.PosSemidef) :
    (amplify (applyKraus V) Z).PosSemidef := by
  let _ : Fintype W := Fintype.ofFinite W
  rw [amplify_applyKraus]
  exact applyKraus_posSemidef (fun r => amplifiedKraus W (V r)) Z hZ

/- Complete positivity of the ACTUAL accepted cyclic map, for every finite W. -/
theorem actualCyclicMap_amplified_posSemidef {S T R W : Type}
    [Fintype S] [Finite T] [Fintype R] [Finite W]
    (m : ℕ) (V : R → Rect (Basis T (m + 1)) (Basis S (m + 1)))
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hF : Represents V F)
    (Z : Rect (W × (S × Cat S T m)) (W × (S × Cat S T m)))
    (hZ : Z.PosSemidef) :
    (amplify (fun X => Matrix.of (actualCyclicMap m F (Matrix.of.symm X))) Z).PosSemidef := by
  let _ : Fintype T := Fintype.ofFinite T
  have he : (fun X => Matrix.of (actualCyclicMap m F (Matrix.of.symm X))) =
      physicalCyclicMap m V := by
    funext X
    exact (physicalCyclicMap_eq_actualCyclicMap m V F hF X).symm
  rw [he]
  exact amplify_applyKraus_posSemidef (physicalKraus m V) Z hZ

/-- A positive semidefinite matrix of trace one. -/
def Density {A : Type} [Fintype A] (X : Rect A A) : Prop :=
  X.PosSemidef ∧ Matrix.trace X = 1

theorem actualCyclicMap_density {S T R : Type} [Fintype S] [Fintype T] [Fintype R]
    (m : ℕ) (V : R → Rect (Basis T (m + 1)) (Basis S (m + 1)))
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hF : Represents V F) (hV : Complete V) (X : Mat (S × Cat S T m))
    (hX : Density (Matrix.of X)) : Density (Matrix.of (actualCyclicMap m F X)) := by
  refine ⟨actualCyclicMap_posSemidef m V F hF X hX.1, ?_⟩
  change tr (actualCyclicMap m F X) = 1
  rw [actualCyclicMap_trace m V F hF hV X]
  exact hX.2

end C126TypedCyclicPhysicalRealization

namespace C126TypedCyclicPhysicalRealization
open C126TypedCyclicDraft
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable

/- The constructed Kraus action is genuinely complex linear. -/
theorem applyKraus_add {A B R : Type} [Fintype A] [Fintype R]
    (V : R → Rect B A) (X Y : Rect A A) :
    applyKraus V (X + Y) = applyKraus V X + applyKraus V Y := by
  simp only [applyKraus, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
theorem applyKraus_smul {A B R : Type} [Fintype A] [Fintype R]
    (V : R → Rect B A) (c : ℂ) (X : Rect A A) :
    applyKraus V (c • X) = c • applyKraus V X := by
  simp only [applyKraus, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
/-- The complex-linear map whose action is given by the specified family of Kraus operators. -/
def krausLinear {A B R : Type} [Fintype A] [Fintype R]
    (V : R → Rect B A) : Rect A A →ₗ[ℂ] Rect B B where
  toFun := applyKraus V
  map_add' := applyKraus_add V
  map_smul' := applyKraus_smul V

theorem actualCyclicMap_eq_linear {S T R : Type} [Fintype S] [Fintype T] [Fintype R]
    (m : ℕ) (V : R → Rect (Basis T (m + 1)) (Basis S (m + 1)))
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hF : Represents V F) (X : Rect (S × Cat S T m) (S × Cat S T m)) :
    Matrix.of (actualCyclicMap m F (Matrix.of.symm X)) =
      krausLinear (physicalKraus m V) X :=
  (physicalCyclicMap_eq_actualCyclicMap m V F hF X).symm

theorem amplify_trace {A B W : Type} [Fintype A] [Fintype B] [Fintype W]
    (Φ : Rect A A → Rect B B) (hΦ : ∀ X, Matrix.trace (Φ X) = Matrix.trace X)
    (Z : Rect (W × A) (W × A)) : Matrix.trace (amplify Φ Z) = Matrix.trace Z := by
  simp only [Matrix.trace, Fintype.sum_prod_type, amplify]
  apply Finset.sum_congr rfl
  intro w _
  exact hΦ (Matrix.of fun a b => Z (w,a) (w,b))

theorem actualCyclicMap_amplified_trace {S T R W : Type}
    [Fintype S] [Fintype T] [Fintype R] [Fintype W]
    (m : ℕ) (V : R → Rect (Basis T (m + 1)) (Basis S (m + 1)))
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hF : Represents V F) (hV : Complete V)
    (Z : Rect (W × (S × Cat S T m)) (W × (S × Cat S T m))) :
    Matrix.trace (amplify (fun X => Matrix.of (actualCyclicMap m F (Matrix.of.symm X))) Z) =
      Matrix.trace Z := by
  apply amplify_trace
  intro X
  exact actualCyclicMap_trace m V F hF hV (Matrix.of.symm X)

theorem actualCyclicMap_amplified_density {S T R W : Type}
    [Fintype S] [Fintype T] [Fintype R] [Fintype W]
    (m : ℕ) (V : R → Rect (Basis T (m + 1)) (Basis S (m + 1)))
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hF : Represents V F) (hV : Complete V)
    (Z : Rect (W × (S × Cat S T m)) (W × (S × Cat S T m))) (hZ : Density Z) :
    Density (amplify (fun X => Matrix.of (actualCyclicMap m F (Matrix.of.symm X))) Z) := by
  refine ⟨actualCyclicMap_amplified_posSemidef m V F hF Z hZ.1, ?_⟩
  rw [actualCyclicMap_amplified_trace m V F hF hV Z]
  exact hZ.2

end C126TypedCyclicPhysicalRealization
