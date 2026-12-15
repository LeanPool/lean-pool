/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualRootProgram
public import Mathlib.Data.List.Basic

/-!
# C143: one explicit permitted adjoint-word list for every actual Recipe

The actual settings are K0=H/J, K1=K0+(a+c), K2=K0+i(c-a). A word's first
letter is its outermost commutator. Concatenation represents composition in
that order; the bracket compiler subtracts the reversed composition. Every
zero coefficient and duplicate entry is retained. No host-specific Lie-span
choice, desired action premise or associative-product syntax is introduced.

The arbitrary-seed action proof is structural. Recipe output uses compileC
with measured a as its seed, hence no extra derivative leaf. ONE literal list
works in arbitrary finite hosts with the SAME nonzero complex J,U and Recipe.
No concrete target list is evaluated or enumerated.

This naive degree bound is not DRE3's sharp marked-leaf 3^R bound. Polynomial/
Fock comparison, cutoffs, positive-duration mixed jets, Dyson transfer, data
equality, calibration and global identification remain separate unproved joins.
There is no coefficient-norm, efficient word-count or practical pulse claim.
The source stops at same_recipeWords_both_hosts.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualPermittedAdjointWords

open AbPhLean.C143ActualRootAlgebra
open AbPhLean.C143ActualGeneratedLie
open AbPhLean.C143ActualRootProgram

universe u v

/-- The three settings for drift alone and the two root drives. -/
inductive Setting where
  | k0
  | k1
  | k2

/-- A sequence of settings, with the outermost commutator first. -/
abbrev Word := List Setting

/-- A permitted word with its complex coefficient. -/
abbrev WordTerm := ℂ × Word

/-- A finite list of weighted words, retaining multiplicity and order. -/
abbrev WordList := List WordTerm

/-- The actual polynomial-core operators for the three normalized settings. -/
def setting {V : Type u} [Fintype V]
    (G : SimpleGraph (Option V)) (J U : ℂ) : Setting → Op V
  | .k0 => J⁻¹ • hamiltonian G J U
  | .k1 => J⁻¹ • hamiltonian G J U + (a + c)
  | .k2 => J⁻¹ • hamiltonian G J U + Complex.I • (c - a)

/-- Apply the iterated commutator for a word to a polynomial-core seed operator. -/
def wordAction {V : Type u} (K : Setting → Op V) : Word → Op V → Op V
  | [], X => X
  | k :: w, X => comm (K k) (wordAction K w X)

/-- Sum the weighted commutator actions of a word list on a seed. -/
def evalWords {V : Type u} (K : Setting → Op V) : WordList → Op V → Op V
  | [], _ => 0
  | (z, w) :: L, X => z • wordAction K w X + evalWords K L X

/-- Scale each coefficient in the word list. -/
def scaleWords (z : ℂ) : WordList → WordList
  | [] => []
  | (b, w) :: L => (z * b, w) :: scaleWords z L

/-- Prefix each word and multiply its coefficient by the supplied factor. -/
def prefixWords (z : ℂ) (u : Word) : WordList → WordList
  | [] => []
  | (b, v) :: L => (z * b, u ++ v) :: prefixWords z u L

/-- Expand the ordered composition of two weighted commutator lists. -/
def composeWords : WordList → WordList → WordList
  | [], _ => []
  | (z, u) :: L, M => prefixWords z u M ++ composeWords L M

/-- Compile the commutator action of a root program into the permitted setting words. -/
def adjointWords (J : ℂ) : RootProgram → WordList
  | .zero => []
  | .ham => [(J, [.k0])]
  | .ann =>
      [(-((2 : ℂ)⁻¹) - Complex.I * ((2 : ℂ)⁻¹), [.k0]),
       ((2 : ℂ)⁻¹, [.k1]), (Complex.I * ((2 : ℂ)⁻¹), [.k2])]
  | .cre =>
      [(-((2 : ℂ)⁻¹) + Complex.I * ((2 : ℂ)⁻¹), [.k0]),
       ((2 : ℂ)⁻¹, [.k1]), (-Complex.I * ((2 : ℂ)⁻¹), [.k2])]
  | .add P Q => adjointWords J P ++ adjointWords J Q
  | .smul z P => scaleWords z (adjointWords J P)
  | .bracket P Q =>
      composeWords (adjointWords J P) (adjointWords J Q) ++
        scaleWords (-1) (composeWords (adjointWords J Q) (adjointWords J P))

/-- The permitted words for the commutator action of a recipe's creator tag. -/
def recipeWords (J U : ℂ) (R : Recipe) : WordList :=
  adjointWords J (compileC J U R)

private theorem comm_zero_left {V : Type u} (X : Op V) :
    comm 0 X = 0 := by
  simp only [AbPhLean.C143ActualRootAlgebra.comm, zero_mul, mul_zero, sub_zero]

private theorem comm_add_left {V : Type u} (P Q X : Op V) :
    comm (P + Q) X = comm P X + comm Q X := by
  unfold AbPhLean.C143ActualRootAlgebra.comm
  noncomm_ring

private theorem comm_smul_left {V : Type u} (z : ℂ) (P X : Op V) :
    comm (z • P) X = z • comm P X := by
  simp only [AbPhLean.C143ActualRootAlgebra.comm, smul_mul_assoc, mul_smul_comm, smul_sub]

private theorem comm_bracket_action {V : Type u} (P Q X : Op V) :
    comm (comm P Q) X = comm P (comm Q X) - comm Q (comm P X) := by
  unfold AbPhLean.C143ActualRootAlgebra.comm
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

private theorem ham_leaf_identity {V : Type u} [Fintype V]
    (G : SimpleGraph (Option V)) (J U : ℂ) (hJ : J ≠ 0) :
    J • setting G J U .k0 = hamiltonian G J U := by
  change J • (J⁻¹ • hamiltonian G J U) = hamiltonian G J U
  rw [smul_smul, mul_inv_cancel₀ hJ, one_smul]

private theorem ann_leaf_identity {V : Type u} [Fintype V]
    (G : SimpleGraph (Option V)) (J U : ℂ) :
    (-((2 : ℂ)⁻¹) - Complex.I * ((2 : ℂ)⁻¹)) • setting G J U .k0 +
      ((2 : ℂ)⁻¹) • setting G J U .k1 +
      (Complex.I * ((2 : ℂ)⁻¹)) • setting G J U .k2 = (a : Op V) := by
  have hI : (Complex.I * ((2 : ℂ)⁻¹)) * Complex.I = -((2 : ℂ)⁻¹) := by
    calc
      _ = (Complex.I * Complex.I) * ((2 : ℂ)⁻¹) := by ring
      _ = -((2 : ℂ)⁻¹) := by rw [Complex.I_mul_I, neg_one_mul]
  simp only [setting, smul_add, smul_sub, smul_smul]
  simp only [hI]
  module

private theorem cre_leaf_identity {V : Type u} [Fintype V]
    (G : SimpleGraph (Option V)) (J U : ℂ) :
    (-((2 : ℂ)⁻¹) + Complex.I * ((2 : ℂ)⁻¹)) • setting G J U .k0 +
      ((2 : ℂ)⁻¹) • setting G J U .k1 +
      (-Complex.I * ((2 : ℂ)⁻¹)) • setting G J U .k2 = (c : Op V) := by
  have hI : (-Complex.I * ((2 : ℂ)⁻¹)) * Complex.I = ((2 : ℂ)⁻¹) := by
    calc
      _ = -(Complex.I * Complex.I) * ((2 : ℂ)⁻¹) := by ring
      _ = ((2 : ℂ)⁻¹) := by rw [Complex.I_mul_I]; ring
  simp only [setting, smul_add, smul_sub, smul_smul]
  simp only [hI]
  module

private theorem wordAction_zero {V : Type u} (K : Setting → Op V) (w : Word) :
    wordAction K w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons k w ih => simp only [wordAction, ih, comm_zero_right]

private theorem wordAction_add {V : Type u} (K : Setting → Op V)
    (w : Word) (X Y : Op V) :
    wordAction K w (X + Y) = wordAction K w X + wordAction K w Y := by
  induction w with
  | nil => rfl
  | cons k w ih => simp only [wordAction, ih, comm_add_right]

private theorem wordAction_smul {V : Type u} (K : Setting → Op V)
    (w : Word) (z : ℂ) (X : Op V) :
    wordAction K w (z • X) = z • wordAction K w X := by
  induction w with
  | nil => rfl
  | cons k w ih => simp only [wordAction, ih, comm_smul_right]

private theorem wordAction_append {V : Type u} (K : Setting → Op V)
    (u w : Word) (X : Op V) :
    wordAction K (u ++ w) X = wordAction K u (wordAction K w X) := by
  induction u with
  | nil => rfl
  | cons k u ih => simp only [List.cons_append, wordAction, ih]

private theorem evalWords_zero {V : Type u} (K : Setting → Op V) (L : WordList) :
    evalWords K L 0 = 0 := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    rcases t with ⟨b, w⟩
    simp only [evalWords, wordAction_zero, ih, smul_zero, zero_add]

private theorem evalWords_add {V : Type u} (K : Setting → Op V)
    (L : WordList) (X Y : Op V) :
    evalWords K L (X + Y) = evalWords K L X + evalWords K L Y := by
  induction L with
  | nil => simp only [evalWords, add_zero]
  | cons t L ih =>
    rcases t with ⟨b, w⟩
    simp only [evalWords, wordAction_add, ih, smul_add]
    abel

private theorem evalWords_smul {V : Type u} (K : Setting → Op V)
    (L : WordList) (z : ℂ) (X : Op V) :
    evalWords K L (z • X) = z • evalWords K L X := by
  induction L with
  | nil => simp only [evalWords, smul_zero]
  | cons t L ih =>
    rcases t with ⟨b, w⟩
    simp only [evalWords, wordAction_smul, ih, smul_add, smul_smul]
    module

private theorem evalWords_append {V : Type u} (K : Setting → Op V)
    (L M : WordList) (X : Op V) :
    evalWords K (L ++ M) X = evalWords K L X + evalWords K M X := by
  induction L with
  | nil => simp only [List.nil_append, evalWords, zero_add]
  | cons t L ih =>
    rcases t with ⟨b, w⟩
    simp only [List.cons_append, evalWords, ih, add_assoc]

private theorem evalWords_scale {V : Type u} (K : Setting → Op V)
    (z : ℂ) (L : WordList) (X : Op V) :
    evalWords K (scaleWords z L) X = z • evalWords K L X := by
  induction L with
  | nil => simp only [scaleWords, evalWords, smul_zero]
  | cons t L ih =>
    rcases t with ⟨b, w⟩
    simp only [scaleWords, evalWords, ih, smul_add, smul_smul]

private theorem evalWords_prefix {V : Type u} (K : Setting → Op V)
    (z : ℂ) (u : Word) (L : WordList) (X : Op V) :
    evalWords K (prefixWords z u L) X = z • wordAction K u (evalWords K L X) := by
  induction L with
  | nil => simp only [prefixWords, evalWords, wordAction_zero, smul_zero]
  | cons t L ih =>
    rcases t with ⟨b, w⟩
    simp only [prefixWords, evalWords, wordAction_append, ih,
      wordAction_add, wordAction_smul, smul_add, smul_smul]

private theorem evalWords_compose {V : Type u} (K : Setting → Op V)
    (L M : WordList) (X : Op V) :
    evalWords K (composeWords L M) X = evalWords K L (evalWords K M X) := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    rcases t with ⟨b, w⟩
    simp only [composeWords, evalWords_append, evalWords_prefix, ih, evalWords]

private theorem scaleWords_bound (z : ℂ) (L : WordList) (d : ℕ)
    (hL : ∀ t ∈ L, t.2.length ≤ d) :
    ∀ t ∈ scaleWords z L, t.2.length ≤ d := by
  revert hL
  induction L with
  | nil => intro _ t ht; cases ht
  | cons head L ih =>
    rcases head with ⟨b, w⟩
    intro hL t ht
    rcases List.mem_cons.mp ht with ht | ht
    · subst t
      exact hL (b, w) (by simp)
    · exact ih (fun s hs => hL s (List.mem_cons_of_mem _ hs)) t ht

private theorem prefixWords_bound (z : ℂ) (u : Word) (L : WordList) (d : ℕ)
    (hL : ∀ t ∈ L, t.2.length ≤ d) :
    ∀ t ∈ prefixWords z u L, t.2.length ≤ u.length + d := by
  revert hL
  induction L with
  | nil => intro _ t ht; cases ht
  | cons head L ih =>
    rcases head with ⟨b, w⟩
    intro hL t ht
    rcases List.mem_cons.mp ht with ht | ht
    · subst t
      change (u ++ w).length ≤ u.length + d
      rw [List.length_append]
      exact Nat.add_le_add_left (hL (b, w) (by simp)) u.length
    · exact ih (fun s hs => hL s (List.mem_cons_of_mem _ hs)) t ht

private theorem composeWords_bound (L M : WordList) (d e : ℕ)
    (hL : ∀ t ∈ L, t.2.length ≤ d)
    (hM : ∀ t ∈ M, t.2.length ≤ e) :
    ∀ t ∈ composeWords L M, t.2.length ≤ d + e := by
  revert hL
  induction L with
  | nil => intro _ t ht; cases ht
  | cons head L ih =>
    rcases head with ⟨b, w⟩
    intro hL t ht
    rcases List.mem_append.mp ht with ht | ht
    · have hp := prefixWords_bound b w M e hM t ht
      have hw := hL (b, w) (by simp)
      change w.length ≤ d at hw
      omega
    · exact ih (fun s hs => hL s (List.mem_cons_of_mem _ hs)) t ht

/-- The entire induction retains arbitrary seeds, including in both compositions. -/
theorem adjointWords_action {V : Type u} [Fintype V]
    (G : SimpleGraph (Option V)) (J U : ℂ) (hJ : J ≠ 0)
    (P : RootProgram) (X : Op V) :
    evalWords (setting G J U) (adjointWords J P) X =
      comm (RootProgram.eval G J U P) X := by
  induction P generalizing X with
  | zero => simp only [adjointWords, evalWords, RootProgram.eval, comm_zero_left]
  | ham =>
    have h := congrArg (fun Y : Op V => comm Y X) (ham_leaf_identity G J U hJ)
    simpa only [adjointWords, evalWords, wordAction, RootProgram.eval,
      comm_smul_left, add_zero] using h
  | ann =>
    have h := congrArg (fun Y : Op V => comm Y X) (ann_leaf_identity G J U)
    simpa only [adjointWords, evalWords, wordAction, RootProgram.eval,
      comm_add_left, comm_smul_left, add_zero, add_assoc] using h
  | cre =>
    have h := congrArg (fun Y : Op V => comm Y X) (cre_leaf_identity G J U)
    simpa only [adjointWords, evalWords, wordAction, RootProgram.eval,
      comm_add_left, comm_smul_left, add_zero, add_assoc] using h
  | add P Q hP hQ =>
    simp only [adjointWords, RootProgram.eval, evalWords_append, hP, hQ, comm_add_left]
  | smul z P hP =>
    simp only [adjointWords, RootProgram.eval, evalWords_scale, hP, comm_smul_left]
  | bracket P Q hP hQ =>
    have hscale (L : WordList) :
        evalWords (setting G J U) (scaleWords (-1 : ℂ) L) X =
          -evalWords (setting G J U) L X := by
      rw [evalWords_scale]
      apply LinearMap.ext
      intro p
      change (-1 : ℂ) • (evalWords (setting G J U) L X) p =
        -((evalWords (setting G J U) L X) p)
      exact _root_.neg_one_smul ℂ ((evalWords (setting G J U) L X) p)
    simp only [adjointWords, RootProgram.eval, evalWords_append, hscale,
      evalWords_compose, hP, hQ, comm_bracket_action, sub_eq_add_neg]

theorem adjointWords_length (J : ℂ) (P : RootProgram) :
    ∀ t ∈ adjointWords J P, t.2.length ≤ P.wordDegree := by
  induction P with
  | zero => intro t ht; cases ht
  | ham =>
    intro t ht
    simp only [adjointWords, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst t
    simp [RootProgram.wordDegree]
  | ann =>
    intro t ht
    simp only [adjointWords, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> simp [RootProgram.wordDegree]
  | cre =>
    intro t ht
    simp only [adjointWords, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> simp [RootProgram.wordDegree]
  | add P Q hP hQ =>
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · have hb := hP t ht
      change t.2.length ≤ max P.wordDegree Q.wordDegree
      omega
    · have hb := hQ t ht
      change t.2.length ≤ max P.wordDegree Q.wordDegree
      omega
  | smul z P hP => exact scaleWords_bound z (adjointWords J P) P.wordDegree hP
  | bracket P Q hP hQ =>
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact composeWords_bound _ _ _ _ hP hQ t ht
    · have hrev := scaleWords_bound (-1)
        (composeWords (adjointWords J Q) (adjointWords J P))
        (Q.wordDegree + P.wordDegree) (composeWords_bound _ _ _ _ hQ hP) t ht
      change t.2.length ≤ P.wordDegree + Q.wordDegree
      omega

/-- Measured a is the output seed, not an appended generator in the word. -/
theorem recipeWords_action {V : Type u} [Fintype V]
    (G : SimpleGraph (Option V)) (J U : ℂ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe) :
    evalWords (setting G J U) (recipeWords J U R) (a : Op V) =
      -Recipe.eval G J U R := by
  unfold recipeWords
  rw [adjointWords_action G J U hJ]
  exact compileExposure_eval G J U hJ hU R

theorem recipeWords_length (J U : ℂ) (R : Recipe) :
    ∀ t ∈ recipeWords J U R, t.2.length ≤ aDegree R + 9 := by
  unfold recipeWords
  simpa only [compileC_wordDegree_eq] using adjointWords_length J (compileC J U R)

/-- One definitionally fixed list, independent of both hosts and their sizes. -/
theorem same_recipeWords_both_hosts
    {V : Type u} [Fintype V] {W : Type v} [Fintype W]
    (G : SimpleGraph (Option V)) (G' : SimpleGraph (Option W))
    (J U : ℂ) (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe) :
    let L := recipeWords J U R
    evalWords (setting G J U) L (a : Op V) = -Recipe.eval G J U R ∧
    evalWords (setting G' J U) L (a : Op W) = -Recipe.eval G' J U R ∧
    (∀ t ∈ L, t.2.length ≤ aDegree R + 9) := by
  dsimp only
  exact ⟨recipeWords_action G J U hJ hU R, recipeWords_action G' J U hJ hU R,
    recipeWords_length J U R⟩

end AbPhLean.C143ActualPermittedAdjointWords
