/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualFiniteFock
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.Complex.Norm

/-!
The algebraic finite-support core of uncapped, finite-site bosonic Fock space.
Occupations have arbitrary natural entries. No fixed occupation cap is used.
`coreNorm` is the occupation-basis l2 norm on this core; no completion or
self-adjoint/unitary realization is asserted here.
-/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AbPhLean.C143UncappedLadderCore

universe u
variable {V : Type u} [Fintype V]

/-- An unrestricted occupation with natural particle counts at the graph sites. -/
abbrev Occupation (V : Type u) := Option V →₀ ℕ
/-- The finitely supported complex amplitudes in the occupation basis. -/
abbrev Core (V : Type u) := Occupation V →₀ ℂ

/-- Total particle number, using the same occupation type as the accepted finite code. -/
def total (n : Occupation V) : ℕ := ∑ i : Option V, n i
/-- The positive number weight W = N + 1. -/
def W (n : Occupation V) : ℝ := (total n : ℝ) + 1

/-- A literal diagonal multiplier, retaining finite support. -/
def diag (f : Occupation V → ℂ) (ψ : Core V) : Core V :=
  Finsupp.onFinset ψ.support (fun n => f n * ψ n) (by
    intro n hn
    exact Finsupp.mem_support_iff.mpr (fun h => hn (by simp [h])))

omit [Fintype V] in
@[simp] theorem diag_apply (f : Occupation V → ℂ) (ψ : Core V) (n : Occupation V) :
    diag f ψ n = f n * ψ n := Finsupp.onFinset_apply

/-- The injective upward occupation shift. -/
def raiseEmb (i : Option V) : Occupation V ↪ Occupation V where
  toFun n := n + Finsupp.single i 1
  inj' := fun _ _ h => add_right_cancel h

omit [Fintype V] in
@[simp] theorem raiseEmb_apply (i : Option V) (n : Occupation V) :
    raiseEmb i n = n + Finsupp.single i 1 := rfl

/-- Creation on the normalized occupation basis: sqrt(n_i+1) |n+e_i>. -/
def creation (i : Option V) (ψ : Core V) : Core V :=
  (diag (fun n => (Real.sqrt (n i + 1 : ℝ) : ℂ)) ψ).embDomain (raiseEmb i)

/-- Annihilation, with coefficient at n equal to sqrt(n_i+1) ψ(n+e_i). -/
def annihilation (i : Option V) (ψ : Core V) : Core V :=
  Finsupp.comapDomain (raiseEmb i)
    (diag (fun n => (Real.sqrt (n i : ℝ) : ℂ)) ψ) (raiseEmb i).injective.injOn

omit [Fintype V] in
@[simp] theorem creation_raise (i : Option V) (ψ : Core V) (n : Occupation V) :
    creation i ψ (n + Finsupp.single i 1) =
      (Real.sqrt (n i + 1 : ℝ) : ℂ) * ψ n := by
  exact Finsupp.embDomain_apply_self (raiseEmb i) _ n

omit [Fintype V] in
@[simp] theorem annihilation_apply (i : Option V) (ψ : Core V) (n : Occupation V) :
    annihilation i ψ n = (Real.sqrt (n i + 1 : ℝ) : ℂ) *
      ψ (n + Finsupp.single i 1) := by
  simp [annihilation, diag_apply, Nat.cast_add, Nat.cast_one]

/-- Finite occupation-basis quadratic form; `qform 1` is norm squared. -/
def qform (w : Occupation V → ℝ) (ψ : Core V) : ℝ :=
  ψ.sum fun n z => w n * Complex.normSq z

/-- The squared occupation-basis norm of a finite-amplitude vector. -/
def sqNorm (ψ : Core V) : ℝ := qform (fun _ => 1) ψ
/-- The occupation-basis norm on the finite occupation core. -/
def coreNorm (ψ : Core V) : ℝ := Real.sqrt (sqNorm ψ)

omit [Fintype V] in
lemma qform_diag (w : Occupation V → ℝ) (f : Occupation V → ℂ) (ψ : Core V) :
    qform w (diag f ψ) = ψ.sum (fun n z => w n * Complex.normSq (f n) * Complex.normSq z) := by
  unfold qform diag
  rw [Finsupp.onFinset_sum (hg := fun _ => by simp)]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [Complex.normSq_mul]
  exact (mul_assoc _ _ _).symm

omit [Fintype V] in
lemma qform_emb (w : Occupation V → ℝ) (e : Occupation V ↪ Occupation V) (ψ : Core V) :
    qform w (ψ.embDomain e) = qform (fun n => w (e n)) ψ := by
  exact Finsupp.sum_embDomain

lemma normSq_sqrt_nat (n : ℕ) :
    Complex.normSq (Real.sqrt (n : ℝ) : ℂ) = (n : ℝ) := by
  rw [Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg n)]

lemma normSq_sqrt_nonneg (x : ℝ) (hx : 0 ≤ x) :
    Complex.normSq (Real.sqrt x : ℂ) = x := by
  rw [Complex.normSq_ofReal, Real.mul_self_sqrt hx]

lemma total_raise (i : Option V) (n : Occupation V) :
    total (n + Finsupp.single i 1) = total n + 1 := by
  simp [total, Finsupp.add_apply, Finset.sum_add_distrib]

lemma coord_le_total (i : Option V) (n : Occupation V) : n i ≤ total n := by
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)

lemma W_pos (n : Occupation V) : 0 < W n := by
  unfold W
  positivity

omit [Fintype V] in
lemma annihilation_emb (i : Option V) (ψ : Core V) :
    (annihilation i ψ).embDomain (raiseEmb i) =
      diag (fun n => (Real.sqrt (n i : ℝ) : ℂ)) ψ := by
  apply Finsupp.embDomain_comapDomain
  intro n hn
  have hnz : n i ≠ 0 := by
    intro hz
    have hval := Finsupp.mem_support_iff.mp hn
    exact hval (by simp [hz])
  refine ⟨n - Finsupp.single i 1, ?_⟩
  exact Finsupp.sub_add_single_one_cancel hnz

omit [Fintype V] in
/-- Exact uncapped creation quadratic identity. -/
theorem sqNorm_creation (i : Option V) (ψ : Core V) :
    sqNorm (creation i ψ) = qform (fun n => (n i : ℝ) + 1) ψ := by
  unfold creation sqNorm
  rw [qform_emb, qform_diag]
  apply Finsupp.sum_congr
  intro n hn
  simp only [one_mul]
  rw [normSq_sqrt_nonneg _ (by positivity)]

omit [Fintype V] in
/-- Exact uncapped annihilation quadratic identity. -/
theorem sqNorm_annihilation (i : Option V) (ψ : Core V) :
    sqNorm (annihilation i ψ) = qform (fun n => (n i : ℝ)) ψ := by
  have h := congrArg (qform (V := V) (fun _ => 1)) (annihilation_emb i ψ)
  rw [qform_emb, qform_diag] at h
  simpa [sqNorm, qform, normSq_sqrt_nat] using h

omit [Fintype V] in
lemma qform_mono {w₁ w₂ : Occupation V → ℝ} (h : ∀ n, w₁ n ≤ w₂ n) (ψ : Core V) :
    qform w₁ ψ ≤ qform w₂ ψ := by
  apply Finset.sum_le_sum
  intro n hn
  exact mul_le_mul_of_nonneg_right (h n) (Complex.normSq_nonneg _)

/-- The root/site annihilator is controlled by N^(1/2) on the actual finite-support core. -/
theorem sqNorm_annihilation_le_N (i : Option V) (ψ : Core V) :
    sqNorm (annihilation i ψ) ≤ qform (fun n => (total n : ℝ)) ψ := by
  rw [sqNorm_annihilation]
  exact qform_mono (fun n => by exact_mod_cast coord_le_total i n) ψ

/-- The root/site creator is controlled by W^(1/2), with W = N+1. -/
theorem sqNorm_creation_le_W (i : Option V) (ψ : Core V) :
    sqNorm (creation i ψ) ≤ qform W ψ := by
  rw [sqNorm_creation]
  apply qform_mono _ ψ
  intro n
  have h : (n i : ℝ) ≤ (total n : ℝ) := by exact_mod_cast coord_le_total i n
  dsimp [W]
  linarith

/-- Literal square-root number multiplier. -/
def sqrtNumber (ψ : Core V) : Core V := diag (fun n => (Real.sqrt (W n) : ℂ)) ψ

lemma sqNorm_sqrtNumber (ψ : Core V) : sqNorm (sqrtNumber ψ) = qform W ψ := by
  unfold sqNorm sqrtNumber
  rw [qform_diag]
  apply Finsupp.sum_congr
  intro n hn
  simp only [one_mul]
  rw [normSq_sqrt_nonneg _ (W_pos n).le]

/-- Unsquared norm form of the actual creation estimate. -/
theorem coreNorm_creation_le (i : Option V) (ψ : Core V) :
    coreNorm (creation i ψ) ≤ coreNorm (sqrtNumber ψ) := by
  apply Real.sqrt_le_sqrt
  rw [sqNorm_sqrtNumber]
  exact sqNorm_creation_le_W i ψ

/-- Unsquared norm form of the actual annihilation estimate, with common W. -/
theorem coreNorm_annihilation_le (i : Option V) (ψ : Core V) :
    coreNorm (annihilation i ψ) ≤ coreNorm (sqrtNumber ψ) := by
  apply Real.sqrt_le_sqrt
  rw [sqNorm_sqrtNumber]
  exact (sqNorm_annihilation_le_N i ψ).trans (qform_mono (fun n => by
    dsimp [W]
    linarith) ψ)

end AbPhLean.C143UncappedLadderCore
