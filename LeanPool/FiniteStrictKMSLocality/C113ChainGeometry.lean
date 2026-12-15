/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113FactorialLocality
public import LeanPool.FiniteStrictKMSLocality.C113UntouchedSite
public import Mathlib.Logic.Equiv.Prod

/-! Concrete identity extensions of finite, possibly heterogeneous, spin products.
The local dimensions are arbitrary; support means an actual tensor identity extension.
-/

@[expose] public section

noncomputable section
open Matrix Set
open scoped Kronecker Matrix.Norms.L2Operator BigOperators
namespace C113.ChainGeometry

variable {ι : Type*} (L : ι → Type*)
/-- Classical decidability of membership in a set of sites. -/
local instance instDecidablePredMemSetLeanPool (S : Set ι) : DecidablePred (· ∈ S) :=
  Classical.decPred _

/-- The basis configurations of the full chain. -/
abbrev Config := ∀ i, L i
/-- The basis configurations restricted to the specified sites. -/
abbrev Coords (S : Set ι) := ∀ i : S, L i
/-- Classical decidable equality of restricted configurations. -/
local instance instDecidableEqCoords (S : Set ι) : DecidableEq (Coords L S) := Classical.decEq _

/-- Restrict a configuration to the specified sites. -/
def restrict (S : Set ι) (p : Config L) : Coords L S := fun i => p i

/-- Split a configuration into its restrictions on a subset and its complement. -/
def split (S : Set ι) : Config L ≃ Coords L S × Coords L Sᶜ :=
  Equiv.piEquivPiSubtypeProd (· ∈ S) L

@[simp] lemma split_apply (S : Set ι) (p : Config L) :
    split L S p = (restrict L S p, restrict L Sᶜ p) := rfl

lemma restrict_join_left (S : Set ι) (p : Coords L S) (q : Coords L Sᶜ) :
    restrict L S ((split L S).symm (p,q)) = p := by
  exact congrArg Prod.fst ((split L S).apply_symm_apply (p,q))

lemma restrict_join_right (S : Set ι) (p : Coords L S) (q : Coords L Sᶜ) :
    restrict L Sᶜ ((split L S).symm (p,q)) = q := by
  exact congrArg Prod.snd ((split L S).apply_symm_apply (p,q))

@[simp] lemma restrict_join_right_prod (S : Set ι) (p : Coords L S × Coords L Sᶜ) :
    restrict L Sᶜ ((split L S).symm p) = p.2 :=
  congrArg Prod.snd ((split L S).apply_symm_apply p)

@[simp] lemma restrict_join_left_prod (S : Set ι) (p : Coords L S × Coords L Sᶜ) :
    restrict L S ((split L S).symm p) = p.1 :=
  congrArg Prod.fst ((split L S).apply_symm_apply p)

lemma join_apply_mem (S : Set ι) (p : Coords L S) (q : Coords L Sᶜ)
    (i : ι) (hi : i ∈ S) : (split L S).symm (p,q) i = p ⟨i,hi⟩ := by
  simp only [split]
  exact dite_eq_left hi

lemma join_apply_not_mem (S : Set ι) (p : Coords L S) (q : Coords L Sᶜ)
    (i : ι) (hi : i ∉ S) : (split L S).symm (p,q) i = q ⟨i,hi⟩ := by
  simp only [split]
  exact dite_eq_right hi

lemma restrict_eq_iff (S : Set ι) (p q : Config L) :
    restrict L S p = restrict L S q ↔ ∀ i, i ∈ S → p i = q i := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i,hi⟩
  · intro h
    funext i
    exact h i i.property

/-- Conjugation by a basis equivalence, as an actual unital algebra homomorphism. -/
def reindexHom {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] (e : m ≃ n) : Matrix n n ℂ →ₐ[ℂ] Matrix m m ℂ where
  toFun A := A.submatrix e e
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := Matrix.submatrix_one_equiv e
  map_mul' A B := (Matrix.submatrix_mul_equiv A B e e e).symm
  commutes' z := by simp [Algebra.algebraMap_eq_smul_one, Matrix.submatrix_smul]

/-- Identity on the complementary tensor factor. -/
def liftHom {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] : Matrix n n ℂ →ₐ[ℂ] Matrix (n × m) (n × m) ℂ where
  toFun A := A ⊗ₖ (1 : Matrix m m ℂ)
  map_zero' := by ext i j; simp
  map_add' A B := by ext i j; simp [add_mul]
  map_one' := by ext i j; simp [Matrix.one_apply]; aesop
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  commutes' z := by
    ext ⟨i,u⟩ ⟨j,v⟩
    simp [Matrix.algebraMap_eq_diagonal, Matrix.one_apply]
    by_cases hij : i=j <;> by_cases huv : u=v <;> simp [hij,huv]

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]

/-- The finite enumeration of a subset of the finite site set. -/
local instance instFintypeElemLeanPool (S : Set ι) : Fintype S := Fintype.ofFinite S

/-- Local matrix embedded in the literal finite spin product. -/
def extendHom (S : Set ι) :
    Matrix (Coords L S) (Coords L S) ℂ →ₐ[ℂ] Matrix (Config L) (Config L) ℂ :=
  (reindexHom (split L S)).comp liftHom

/-- Extend a restricted operator by the identity on the complement. -/
abbrev extend (S : Set ι) (A : Matrix (Coords L S) (Coords L S) ℂ) :=
  extendHom L S A

lemma extend_apply (S : Set ι) (A : Matrix (Coords L S) (Coords L S) ℂ)
    (p q : Config L) :
    extend L S A p q = if restrict L Sᶜ p = restrict L Sᶜ q then
      A (restrict L S p) (restrict L S q) else 0 := by
  change (A ⊗ₖ (1 : Matrix (Coords L Sᶜ) (Coords L Sᶜ) ℂ)) (split L S p) (split L S q) = _
  simp only [Matrix.kronecker_apply, split_apply, Matrix.one_apply]
  split_ifs <;> simp

@[simp] lemma extend_star (S : Set ι) (A : Matrix (Coords L S) (Coords L S) ℂ) :
    (extend L S A)ᴴ = extend L S Aᴴ := by
  change ((A ⊗ₖ (1 : Matrix (Coords L Sᶜ) (Coords L Sᶜ) ℂ)).submatrix
    (split L S) (split L S))ᴴ = (Aᴴ ⊗ₖ 1).submatrix (split L S) (split L S)
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

lemma extend_hermitian (S : Set ι) {A : Matrix (Coords L S) (Coords L S) ℂ}
    (hA : A.IsHermitian) : (extend L S A).IsHermitian := by
  change (extend L S A)ᴴ = extend L S A
  rw [extend_star, hA.eq]

/-- Literal tensor support, rather than a supplied commutator condition. -/
def Supports (S : Set ι) (A : Matrix (Config L) (Config L) ℂ) : Prop :=
  ∃ a : Matrix (Coords L S) (Coords L S) ℂ, A = extend L S a

lemma supports_extend (S : Set ι) (a : Matrix (Coords L S) (Coords L S) ℂ) :
    Supports L S (extend L S a) := ⟨a,rfl⟩

lemma supports_zero (S : Set ι) : Supports L S 0 := ⟨0, (map_zero _).symm⟩
lemma supports_one (S : Set ι) : Supports L S 1 := ⟨1, (map_one _).symm⟩
lemma Supports.add {S : Set ι} {A B : Matrix (Config L) (Config L) ℂ}
    (hA : Supports L S A) (hB : Supports L S B) : Supports L S (A+B) := by
  obtain ⟨a,rfl⟩ := hA
  obtain ⟨b,rfl⟩ := hB
  exact ⟨a+b, (map_add _ _ _).symm⟩
lemma Supports.mul {S : Set ι} {A B : Matrix (Config L) (Config L) ℂ}
    (hA : Supports L S A) (hB : Supports L S B) : Supports L S (A*B) := by
  obtain ⟨a,rfl⟩ := hA
  obtain ⟨b,rfl⟩ := hB
  exact ⟨a*b, (map_mul _ _ _).symm⟩
lemma Supports.star {S : Set ι} {A : Matrix (Config L) (Config L) ℂ}
    (hA : Supports L S A) : Supports L S Aᴴ := by
  obtain ⟨a,rfl⟩ := hA
  exact ⟨aᴴ, (extend_star L S a)⟩

variable [∀ i, Nonempty (L i)]

/-- Concrete compression obtained by fixing all complementary basis coordinates. -/
def fill (S : Set ι) (p : Coords L S) : Config L :=
  (split L S).symm (p, Classical.choice (inferInstance : Nonempty (Coords L Sᶜ)))

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] in
@[simp] lemma restrict_fill (S : Set ι) (p : Coords L S) :
    restrict L S (fill L S p) = p := restrict_join_left L S _ _

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] in
lemma fill_apply_mem (S : Set ι) (p : Coords L S) (i : ι) (hi : i ∈ S) :
    fill L S p i = p ⟨i,hi⟩ := join_apply_mem L S _ _ i hi

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] in
lemma fill_apply_not_mem (S : Set ι) (p q : Coords L S) (i : ι) (hi : i ∉ S) :
    fill L S p i = fill L S q i := by
  rw [fill, fill, join_apply_not_mem L S _ _ i hi, join_apply_not_mem L S _ _ i hi]

@[simp] lemma extend_fill (S : Set ι) (A : Matrix (Coords L S) (Coords L S) ℂ)
    (p q : Coords L S) : extend L S A (fill L S p) (fill L S q) = A p q := by
  rw [extend_apply]
  simp [fill]

lemma extend_injective (S : Set ι) : Function.Injective (extendHom L S) := by
  intro A B h
  ext p q
  simpa only [extend_fill] using congrArg (fun M => M (fill L S p) (fill L S q)) h

lemma extend_hermitian_iff (S : Set ι) (A : Matrix (Coords L S) (Coords L S) ℂ) :
    (extend L S A).IsHermitian ↔ A.IsHermitian := by
  constructor
  · intro h
    apply (extend_injective L S)
    simpa only [extend_star] using h.eq
  · exact extend_hermitian L S

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] in
lemma restrict_fill_of_subset {S T : Set ι} (hST : S ⊆ T) (p : Config L) :
    restrict L S (fill L T (restrict L T p)) = restrict L S p := by
  funext i
  exact fill_apply_mem L T _ i (hST i.property)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] in
lemma outside_fill_iff {S T : Set ι} (p q : Config L)
    (hT : restrict L Tᶜ p = restrict L Tᶜ q) :
    restrict L Sᶜ (fill L T (restrict L T p)) =
      restrict L Sᶜ (fill L T (restrict L T q)) ↔
      restrict L Sᶜ p = restrict L Sᶜ q := by
  rw [restrict_eq_iff, restrict_eq_iff]
  constructor
  · intro h i hi
    by_cases hiT : i ∈ T
    · simpa only [fill_apply_mem L T _ i hiT, restrict] using h i hi
    · exact (restrict_eq_iff L Tᶜ p q).mp hT i hiT
  · intro h i hi
    by_cases hiT : i ∈ T
    · simpa only [fill_apply_mem L T _ i hiT, restrict] using h i hi
    · exact fill_apply_not_mem L T _ _ i hiT

/-- Enlarging support is proved from the literal tensor extension. -/
lemma Supports.mono {S T : Set ι} {A : Matrix (Config L) (Config L) ℂ}
    (hA : Supports L S A) (hST : S ⊆ T) : Supports L T A := by
  obtain ⟨a,rfl⟩ := hA
  let b : Matrix (Coords L T) (Coords L T) ℂ :=
    fun p q => extend L S a (fill L T p) (fill L T q)
  refine ⟨b, ?_⟩
  ext p q
  rw [extend_apply L T]
  by_cases hT : restrict L Tᶜ p = restrict L Tᶜ q
  · rw [ite_eq_left hT]
    dsimp only [b]
    simp only [extend_apply, restrict_fill_of_subset L hST, outside_fill_iff L (S := S) p q hT]
  · rw [ite_eq_right hT, extend_apply]
    have hS : restrict L Sᶜ p ≠ restrict L Sᶜ q := by
      intro h
      apply hT
      apply (restrict_eq_iff L Tᶜ p q).mpr
      intro i hi
      exact (restrict_eq_iff L Sᶜ p q).mp h i (fun hiS => hi (hST hiS))
    rw [ite_eq_right hS]

omit [∀ i, Nonempty (L i)] in
/-- A finite sum of operators supported in the same literal subsystem. -/
lemma supports_sum {κ : Type*} (s : Finset κ)
    (A : κ → Matrix (Config L) (Config L) ℂ) (S : Set ι)
    (hA : ∀ a ∈ s, Supports L S (A a)) : Supports L S (∑ a ∈ s, A a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supports_zero L S
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hA a (by simp)).add L (ih (fun b hb => hA b (by simp [hb])))

omit [∀ i, Nonempty (L i)] in
lemma reindex_extend (S : Set ι) (A : Matrix (Coords L S) (Coords L S) ℂ) :
    reindexHom (split L S).symm (extend L S A) = liftHom A := by
  ext p q
  change (A ⊗ₖ (1 : Matrix (Coords L Sᶜ) (Coords L Sᶜ) ℂ))
    (split L S ((split L S).symm p)) (split L S ((split L S).symm q)) = _
  rw [(split L S).apply_symm_apply, (split L S).apply_symm_apply]
  rfl

omit [∀ i, Nonempty (L i)] in
lemma reindex_extend_compl (S : Set ι) (B : Matrix (Coords L Sᶜ) (Coords L Sᶜ) ℂ) :
    reindexHom (split L S).symm (extend L Sᶜ B) =
      (1 : Matrix (Coords L S) (Coords L S) ℂ) ⊗ₖ B := by
  ext p q
  have hc : restrict L Sᶜᶜ ((split L S).symm p) =
      restrict L Sᶜᶜ ((split L S).symm q) ↔ p.1 = q.1 := by
    rw [restrict_eq_iff]
    constructor
    · intro h
      funext i
      have hi : i.val ∈ Sᶜᶜ := not_not.mpr i.property
      have hv := h i hi
      rw [join_apply_mem L S _ _ i i.property, join_apply_mem L S _ _ i i.property] at hv
      exact hv
    · intro h i hi
      have hiS : i ∈ S := not_not.mp hi
      rw [join_apply_mem L S _ _ i hiS, join_apply_mem L S _ _ i hiS]
      exact congrFun h ⟨i,hiS⟩
  change extend L Sᶜ B ((split L S).symm p) ((split L S).symm q) = _
  calc
    _ = if restrict L Sᶜᶜ ((split L S).symm p) = restrict L Sᶜᶜ ((split L S).symm q)
        then B p.2 q.2 else 0 := by
      simpa only [restrict_join_right_prod] using
        extend_apply L Sᶜ B ((split L S).symm p) ((split L S).symm q)
    _ = _ := by
      change _ = (if p.1 = q.1 then 1 else 0) * B p.2 q.2
      by_cases h : p.1 = q.1
      · rw [ite_eq_left (hc.mpr h), ite_eq_left h, one_mul]
      · rw [ite_eq_right (fun hn => h (hc.mp hn)), ite_eq_right h, zero_mul]

/-- Disjoint literal finite-spin tensor supports commute. -/
lemma Supports.commute {S T : Set ι} {A B : Matrix (Config L) (Config L) ℂ}
    (hA : Supports L S A) (hB : Supports L T B) (hST : Disjoint S T) : Commute A B := by
  have hTc : T ⊆ Sᶜ := fun i hi hiS => Set.disjoint_left.mp hST hiS hi
  obtain ⟨a,rfl⟩ := hA
  obtain ⟨b,hb⟩ := hB.mono L hTc
  rw [hb]
  let φ := reindexHom (split L S).symm
  have hφ : Function.Injective φ := by
    intro M N h
    ext p q
    have he := congrArg (fun X => X (split L S p) (split L S q)) h
    change M ((split L S).symm (split L S p)) ((split L S).symm (split L S q)) =
      N ((split L S).symm (split L S p)) ((split L S).symm (split L S q)) at he
    simpa only [Equiv.symm_apply_apply] using he
  apply hφ
  change φ (extend L S a * extend L Sᶜ b) = φ (extend L Sᶜ b * extend L S a)
  rw [map_mul, map_mul, reindex_extend, reindex_extend_compl]
  change (a ⊗ₖ 1) * (1 ⊗ₖ b) = (1 ⊗ₖ b) * (a ⊗ₖ 1)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp

end C113.ChainGeometry
