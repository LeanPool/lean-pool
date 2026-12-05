/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.SeparatorInverse
public import LeanPool.WeightedClockIdentifiability.PrincipalInverse
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Logic.Equiv.Set

/-! Exact leaf elimination for nonsymmetric inverse-sparse matrices, and a
recursive clique decomposition theorem. No completion identities are assumed. -/

@[expose] public section

open Matrix SeparatorInverse
open scoped BigOperators

namespace CliqueTreeInverse

universe u v
variable {a b s n m : Type u} {K : Type v}
variable [Field K]

section Leaf

variable [Fintype a] [Fintype b] [Fintype s]
variable [DecidableEq a] [DecidableEq b] [DecidableEq s]

omit [Field K] [Fintype a] [Fintype b] [Fintype s]
  [DecidableEq a] [DecidableEq b] [DecidableEq s] in
theorem assemble_blocks (G : Matrix ((a ⊕ b) ⊕ s) ((a ⊕ b) ⊕ s) K) :
    assemble G.toBlocks₁₁.toBlocks₁₁ G.toBlocks₁₁.toBlocks₂₂
      G.toBlocks₁₁.toBlocks₁₂ G.toBlocks₁₁.toBlocks₂₁
      G.toBlocks₁₂.toRows₁ G.toBlocks₁₂.toRows₂
      G.toBlocks₂₁.toCols₁ G.toBlocks₂₁.toCols₂ G.toBlocks₂₂ = G := by
  simp only [assemble, fromBlocks_toBlocks, fromRows_toRows, fromCols_toCols]

/-- The two-clique formula directly for an arbitrary matrix in this partition. -/
theorem two_clique_principal
    (G : Matrix ((a ⊕ b) ⊕ s) ((a ⊕ b) ⊕ s) K)
    (hS : IsUnit G.toBlocks₂₂) (hG : IsUnit G)
    (hAB : G⁻¹.toBlocks₁₁.toBlocks₁₂ = 0)
    (hBA : G⁻¹.toBlocks₁₁.toBlocks₂₁ = 0) :
    G⁻¹ = embedA ((G.submatrix inclA inclA)⁻¹) +
      embedB ((G.submatrix inclB inclB)⁻¹) - embedS G.toBlocks₂₂⁻¹ := by
  have ha : fromBlocks G.toBlocks₁₁.toBlocks₁₁ G.toBlocks₁₂.toRows₁
      G.toBlocks₂₁.toCols₁ G.toBlocks₂₂ = G.submatrix inclA inclA := by
    ext i j
    cases i <;> cases j <;> rfl
  have hb : fromBlocks G.toBlocks₁₁.toBlocks₂₂ G.toBlocks₁₂.toRows₂
      G.toBlocks₂₁.toCols₂ G.toBlocks₂₂ = G.submatrix inclB inclB := by
    ext i j
    cases i <;> cases j <;> rfl
  have hi := two_clique_minus_separator
    G.toBlocks₁₁.toBlocks₁₁ G.toBlocks₁₁.toBlocks₂₂
    G.toBlocks₁₁.toBlocks₁₂ G.toBlocks₁₁.toBlocks₂₁
    G.toBlocks₁₂.toRows₁ G.toBlocks₁₂.toRows₂
    G.toBlocks₂₁.toCols₁ G.toBlocks₂₁.toCols₂ G.toBlocks₂₂ hS
    (by simpa only [assemble_blocks] using hG)
    (by simpa only [assemble_blocks] using hAB)
    (by simpa only [assemble_blocks] using hBA)
  simpa only [assemble_blocks, ha, hb] using hi

/-- Exact leaf-elimination correction. The inverse of the actual remaining
principal matrix differs from the restriction of the original inverse only
in its separator-separator block. -/
theorem leaf_inverse_correction
    (G : Matrix ((a ⊕ b) ⊕ s) ((a ⊕ b) ⊕ s) K)
    (hS : IsUnit G.toBlocks₂₂) (hG : IsUnit G)
    (hAB : G⁻¹.toBlocks₁₁.toBlocks₁₂ = 0)
    (hBA : G⁻¹.toBlocks₁₁.toBlocks₂₁ = 0) :
    (G.submatrix inclB inclB)⁻¹ = (G⁻¹).submatrix inclB inclB -
      fromBlocks 0 0 0 ((G.submatrix inclA inclA)⁻¹.toBlocks₂₂ - G.toBlocks₂₂⁻¹) := by
  have hi := two_clique_principal G hS hG hAB hBA
  ext i j
  have hij := congrArg (fun M => M (inclB i) (inclB j)) hi
  cases i <;> cases j <;>
    simp [embedA, embedB, embedS, inclB, fromBlocks, fromRows, fromCols, Sum.elim,
      toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, submatrix] at hij ⊢
  all_goals linear_combination -hij

/-- Membership in the separator part of the remaining indices. -/
def InSeparator : b ⊕ s → Prop := Sum.elim (fun _ => False) (fun _ => True)

/-- Every inverse entry outside the separator square is exactly unchanged. -/
theorem leaf_inverse_unchanged_outside_separator
    (G : Matrix ((a ⊕ b) ⊕ s) ((a ⊕ b) ⊕ s) K)
    (hS : IsUnit G.toBlocks₂₂) (hG : IsUnit G)
    (hAB : G⁻¹.toBlocks₁₁.toBlocks₁₂ = 0)
    (hBA : G⁻¹.toBlocks₁₁.toBlocks₂₁ = 0)
    (i j : b ⊕ s) (hout : ¬(InSeparator i ∧ InSeparator j)) :
    (G.submatrix inclB inclB)⁻¹ i j = G⁻¹ (inclB i) (inclB j) := by
  rw [leaf_inverse_correction G hS hG hAB hBA]
  cases i <;> cases j <;>
    simp [InSeparator, Sum.elim, fromBlocks, submatrix] at hout ⊢

/-- In particular, any missing-edge inverse zero outside the separator square
is preserved by deleting the leaf residual. -/
theorem leaf_preserves_inverse_zero
    (G : Matrix ((a ⊕ b) ⊕ s) ((a ⊕ b) ⊕ s) K)
    (hS : IsUnit G.toBlocks₂₂) (hG : IsUnit G)
    (hAB : G⁻¹.toBlocks₁₁.toBlocks₁₂ = 0)
    (hBA : G⁻¹.toBlocks₁₁.toBlocks₂₁ = 0)
    (i j : b ⊕ s) (hout : ¬(InSeparator i ∧ InSeparator j))
    (hzero : G⁻¹ (inclB i) (inclB j) = 0) :
    (G.submatrix inclB inclB)⁻¹ i j = 0 := by
  rw [leaf_inverse_unchanged_outside_separator G hS hG hAB hBA i j hout]
  exact hzero

end Leaf

section Principal

variable [Fintype n] [DecidableEq n]

/-- All finite injective principal restrictions are invertible. -/
def PrincipalUnits (M : Matrix n n K) : Prop :=
  ∀ (m : Type u) [Fintype m] [DecidableEq m] (f : m → n),
    Function.Injective f → IsUnit (M.submatrix f f)

theorem PrincipalUnits.global (M : Matrix n n K) (hM : PrincipalUnits M) : IsUnit M := by
  simpa only [submatrix_id_id] using hM n id Function.injective_id

omit [Fintype n] [DecidableEq n] in
theorem PrincipalUnits.restrict
    (M : Matrix n n K) (hM : PrincipalUnits M) (f : m → n)
    (hf : Function.Injective f) : PrincipalUnits (M.submatrix f f) := by
  intro l _ _ g hg
  simpa only [submatrix_submatrix] using hM l (f ∘ g) (hf.comp hg)

/-- An allowed-entry relation, with every forbidden entry of the inverse zero.
The relation need not be symmetric. -/
def InverseSupported (M : Matrix n n K) (E : n → n → Prop) : Prop :=
  ∀ i j, ¬E i j → M⁻¹ i j = 0

end Principal

section Support

variable [Fintype a] [Fintype b] [Fintype s]
variable [DecidableEq a] [DecidableEq b] [DecidableEq s]

omit [Fintype a] [Fintype b] [Fintype s]
  [DecidableEq a] [DecidableEq b] [DecidableEq s] in
theorem inclB_injective : Function.Injective (inclB : b ⊕ s → (a ⊕ b) ⊕ s) := by
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (Sum.inr.inj (Sum.inl.inj hij))
    | inr j => cases hij
  | inr i =>
    cases j with
    | inl j => cases hij
    | inr j => exact congrArg Sum.inr (Sum.inr.inj hij)

/-- Original sparsity forces both cross inverse blocks to vanish. -/
theorem inverse_cross_zero_of_supported
    (G : Matrix ((a ⊕ b) ⊕ s) ((a ⊕ b) ⊕ s) K)
    (E : ((a ⊕ b) ⊕ s) → ((a ⊕ b) ⊕ s) → Prop)
    (hK : InverseSupported G E)
    (hAB : ∀ i : a, ∀ j : b, ¬E (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)))
    (hBA : ∀ i : b, ∀ j : a, ¬E (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl j))) :
    G⁻¹.toBlocks₁₁.toBlocks₁₂ = 0 ∧ G⁻¹.toBlocks₁₁.toBlocks₂₁ = 0 := by
  constructor
  · ext i j
    exact hK _ _ (hAB i j)
  · ext i j
    exact hK _ _ (hBA i j)

/-- If the separator is a clique in the known allowed-entry relation, all
missing-edge zeros of the remaining inverse are preserved. This is the exact
support invariant needed for repeated leaf elimination. -/
theorem leaf_preserves_supported_inverse
    (G : Matrix ((a ⊕ b) ⊕ s) ((a ⊕ b) ⊕ s) K)
    (E : ((a ⊕ b) ⊕ s) → ((a ⊕ b) ⊕ s) → Prop)
    (hP : PrincipalUnits G) (hK : InverseSupported G E)
    (hAB : ∀ i : a, ∀ j : b, ¬E (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)))
    (hBA : ∀ i : b, ∀ j : a, ¬E (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl j)))
    (hS : ∀ i j : s, E (Sum.inr i) (Sum.inr j)) :
    InverseSupported (G.submatrix inclB inclB) (fun i j => E (inclB i) (inclB j)) := by
  have hz := inverse_cross_zero_of_supported G E hK hAB hBA
  have hGS : IsUnit G.toBlocks₂₂ := hP s Sum.inr Sum.inr_injective
  intro i j hij
  apply leaf_preserves_inverse_zero G hGS (hP.global G) hz.1 hz.2 i j
  · intro hs
    cases i <;> cases j <;> simp [InSeparator, Sum.elim] at hs
    exact hij (hS _ _)
  · exact hK _ _ hij


end Support

/-- A topology-only recursive clique elimination certificate. It records a
complete base clique; a leaf clique `A ∪ S` with no allowed cross entries to B;
or a relabeling. No matrix completion or inverse equation is a field. The
finite-index instances are indices so all recursive inverses use consistent
matrix index data. -/
inductive Decomposition : (n : Type u) → (Fintype n) → (DecidableEq n) →
    (n → n → Prop) → Type (u + 1) where
  | clique {n : Type u} [Fintype n] [DecidableEq n]
      (E : n → n → Prop) (hclique : ∀ i j, E i j) :
      Decomposition n inferInstance inferInstance E
  | leaf {a b s : Type u}
      [Fintype a] [Fintype b] [Fintype s]
      [DecidableEq a] [DecidableEq b] [DecidableEq s]
      (E : ((a ⊕ b) ⊕ s) → ((a ⊕ b) ⊕ s) → Prop)
      (hclique : ∀ i j : a ⊕ s, E (inclA i) (inclA j))
      (hAB : ∀ i : a, ∀ j : b, ¬E (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)))
      (hBA : ∀ i : b, ∀ j : a, ¬E (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl j)))
      (rest : Decomposition (b ⊕ s) inferInstance inferInstance
        (fun i j => E (inclB i) (inclB j))) :
      Decomposition ((a ⊕ b) ⊕ s) inferInstance inferInstance E
  | relabel {n m : Type u} [Fintype n] [Fintype m]
      [DecidableEq n] [DecidableEq m]
      (E : m → m → Prop) (e : n ≃ m)
      (rest : Decomposition n inferInstance inferInstance (fun i j => E (e i) (e j))) :
      Decomposition m inferInstance inferInstance E

/-- Recursively sum the local clique inverses and subtract the separator
inverses, zero-extending at each leaf and undoing explicit relabelings. -/
noncomputable def reconstruct {n : Type u} [fn : Fintype n] [dn : DecidableEq n]
    {E : n → n → Prop} (d : Decomposition n fn dn E) : Matrix n n K → Matrix n n K := by
  induction d with
  | clique E hclique => exact fun G => G⁻¹
  | @leaf a b s fa fb fs da db ds E hclique hAB hBA rest ih =>
      exact fun G => embedA ((G.submatrix inclA inclA)⁻¹) +
        embedB (ih (G.submatrix inclB inclB)) - embedS G.toBlocks₂₂⁻¹
  | relabel E e rest ih => exact fun G => (ih (G.submatrix e e)).submatrix e.symm e.symm

/-- GENERAL RECURSIVE LOCAL-INVERSE THEOREM. A supplied topology-only clique
elimination certificate, original inverse sparsity, and all-principal
invertibility imply exact reconstruction by local clique and separator
inverses. Every recursive sparse-pattern premise is derived by leaf elimination.
No symmetry or pre-assumed completion equation is used. -/
theorem reconstruct_eq_inverse {n : Type u} [fn : Fintype n] [dn : DecidableEq n]
    {E : n → n → Prop} (d : Decomposition n fn dn E) (G : Matrix n n K)
    (hP : PrincipalUnits G) (hK : InverseSupported G E) : reconstruct d G = G⁻¹ := by
  induction d with
  | clique E hclique => rfl
  | @leaf a b s fa fb fs da db ds E hclique hAB hBA rest ih =>
    have hP' := PrincipalUnits.restrict G hP inclB inclB_injective
    have hK' := leaf_preserves_supported_inverse G E hP hK hAB hBA
      (fun i j => hclique (Sum.inr i) (Sum.inr j))
    have hz := inverse_cross_zero_of_supported G E hK hAB hBA
    have hGS : IsUnit G.toBlocks₂₂ := hP s Sum.inr Sum.inr_injective
    change embedA ((G.submatrix inclA inclA)⁻¹) +
      embedB (reconstruct rest (G.submatrix inclB inclB)) - embedS G.toBlocks₂₂⁻¹ = G⁻¹
    rw [ih _ hP' hK']
    exact (two_clique_principal G hGS (PrincipalUnits.global G hP) hz.1 hz.2).symm
  | @relabel n m fn fm dn dm E e rest ih =>
    have hP' := PrincipalUnits.restrict G hP e e.injective
    have hK' : InverseSupported (G.submatrix e e) (fun i j => E (e i) (e j)) := by
      intro i j hij
      rw [inv_submatrix_equiv]
      exact hK _ _ hij
    change (reconstruct rest (G.submatrix e e)).submatrix e.symm e.symm = G⁻¹
    rw [ih _ hP' hK', inv_submatrix_equiv]
    simp


section Physical

variable [Fintype n] [DecidableEq n]

/-- Predicate-indexed principal invertibility is equivalent in strength to the
injective-index property used by the recursive theorem. -/
theorem principalUnits_of_predicate_principals (M : Matrix n n K)
    (h : ∀ (p : n → Prop) [DecidablePred p],
      IsUnit (M.submatrix (Subtype.val : {i // p i} → n) (Subtype.val : {i // p i} → n))) :
    PrincipalUnits M := by
  intro m _ _ f hf
  classical
  let : Fintype (Set.range f) := Subtype.fintype (fun x => x ∈ Set.range f)
  let e := Equiv.ofInjective f hf
  have hp := h (fun x => x ∈ Set.range f)
  have he : M.submatrix f f =
      (M.submatrix (Subtype.val : Set.range f → n)
        (Subtype.val : Set.range f → n)).submatrix e e := by
    ext i j
    rfl
  rw [he]
  exact (isUnit_submatrix_equiv e e).mpr hp

theorem killedMatrix_star_principalUnits
    (r : n → ℝ) (q : Matrix n n ℝ)
    (hr : ∀ i, 0 < r i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j) :
    PrincipalUnits (diagonal r * (PrincipalInverse.killedMatrix r q)⁻¹) := by
  apply principalUnits_of_predicate_principals
  intro p _
  exact PrincipalInverse.killedMatrix_star_principal_isUnit r q hr hq p

/-- A topology certificate permits diagonal entries at every vertex. -/
theorem Decomposition.reflexive {n : Type u} [fn : Fintype n] [dn : DecidableEq n]
    {E : n → n → Prop} (d : Decomposition n fn dn E) : ∀ i, E i i := by
  induction d with
  | clique E hclique => exact fun i => hclique i i
  | leaf E hclique hAB hBA rest ih =>
    intro i
    rcases i with ((i | i) | i)
    · exact hclique (Sum.inl i) (Sum.inl i)
    · exact ih (Sum.inl i)
    · exact hclique (Sum.inr i) (Sum.inr i)
  | relabel E e rest ih =>
    intro i
    simpa only [Equiv.apply_symm_apply] using ih (e.symm i)

/-- Inverting the physical row-scaled inverse recovers the killed matrix
times the inverse return diagonal. -/
theorem killedMatrix_star_inverse
    (r : n → ℝ) (q : Matrix n n ℝ)
    (hr : ∀ i, 0 < r i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j) :
    (diagonal r * (PrincipalInverse.killedMatrix r q)⁻¹)⁻¹ =
      PrincipalInverse.killedMatrix r q * (diagonal r)⁻¹ := by
  have hs := PrincipalInverse.killedMatrix_isUnit r q hr hq
  cases hs.nonempty_invertible
  rw [Matrix.mul_inv_rev, Matrix.inv_inv_of_invertible]

/-- The original inverse sparse pattern follows from the known hidden rate
zero pattern; it is not a new recursive assumption. -/
theorem killedMatrix_star_inverse_supported
    (r : n → ℝ) (q : Matrix n n ℝ)
    (hr : ∀ i, 0 < r i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j)
    (E : n → n → Prop) (hdiag : ∀ i, E i i)
    (hzero : ∀ i j, ¬E i j → q j i = 0) :
    InverseSupported (diagonal r * (PrincipalInverse.killedMatrix r q)⁻¹) E := by
  intro i j hij
  have hne : i ≠ j := by
    intro he
    subst j
    exact hij (hdiag i)
  rw [killedMatrix_star_inverse r q hr hq, inv_diagonal, mul_diagonal]
  simp only [PrincipalInverse.killedMatrix, ite_eq_right hne, hzero i j hij, neg_zero, zero_mul]

/-- PHYSICAL RECURSIVE COMPLETION. The explicit killed-generator family,
positive sensor returns, nonnegative hidden rates, the graph rate-zero pattern,
and a topology-only recursive clique certificate imply the local inverse
formula. Principal invertibility and every sparse inverse premise are derived. -/
theorem reconstruct_killedMatrix_star_eq_inverse
    {E : n → n → Prop} (d : Decomposition n inferInstance inferInstance E)
    (r : n → ℝ) (q : Matrix n n ℝ)
    (hr : ∀ i, 0 < r i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j)
    (hzero : ∀ i j, ¬E i j → q j i = 0) :
    reconstruct d (diagonal r * (PrincipalInverse.killedMatrix r q)⁻¹) =
      (diagonal r * (PrincipalInverse.killedMatrix r q)⁻¹)⁻¹ := by
  apply reconstruct_eq_inverse
  · exact killedMatrix_star_principalUnits r q hr hq
  · exact killedMatrix_star_inverse_supported r q hr hq E (d.reflexive) hzero


end Physical

end CliqueTreeInverse
