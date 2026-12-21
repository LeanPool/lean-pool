/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzkCrossingArray
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Surjectivity of the ACTUAL parity map after protecting all digits at
the revealed A sites. A missing character is ruled out by one surviving bit.
The row set is arbitrary, not a contiguous block. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open A62U12.Family
/-- Two-element field used for linear parity observations. -/
abbrev F₂ := ZMod 2
/-- Zero all words at protected sites and retain the remaining words. -/
def protectedWord (k : ℕ) (A : Finset ℤ) (w : Env k) : Env k := fun i => if i∈A then 0 else w i
theorem digit_add (k : ℕ) (w v : Env k) (i : ℤ) :
    digit k (w+v) i=digit k w i+digit k v i := (parity k).map_add _ _
/-- Linear map reading selected row parities after masking the protected words. -/
def maskedMap (k : ℕ) (S A : Finset ℤ) : Env k →ₗ[F₂] (S→F₂) where
  toFun w r := digit k (protectedWord k A w) r
  map_add' x y := by
    have e : protectedWord k A (x+y)=protectedWord k A x+protectedWord k A y := by
      funext i;simp only [protectedWord,Pi.add_apply];split <;> simp
    funext r;rw [e,digit_add];rfl
  map_smul' a x := by
    funext r
    change digit k (protectedWord k A (a • x)) r=a*digit k (protectedWord k A x) r
    rw [digit_stencil,digit_stencil,Finset.mul_sum];apply Finset.sum_congr rfl;intro j _
    simp only [protectedWord,Pi.smul_apply,mul_add]
    split <;> split <;> simp
/-- Word environment with a single nonzero bit at the specified site and bit position. -/
def axis (k : ℕ) (a : ℤ) (j : Fin (k + 1)) : Env k := fun s t => if s=a ∧ t=j then 1 else 0
theorem digit_axis (k : ℕ) (a i : ℤ) (j : Fin (k + 1)) :
    digit k (axis k a j) i = if leftSite i j=a ∨ rightSite i j=a then 1 else 0 := by
  rw [digit_stencil,Finset.sum_eq_single j]
  · have ne : leftSite i j ≠ rightSite i j := by unfold leftSite rightSite;omega
    by_cases e : leftSite i j=a
    · have n : rightSite i j≠a := fun h => ne (e.trans h.symm)
      simp [axis,e,n]
    · by_cases n : rightSite i j=a <;> simp [axis,e,n]
  · intro z _ hz;simp [axis,hz]
  · simp
/-- Coordinate vector supported at one index over the two-element field. -/
def basisBit {I : Type*} [DecidableEq I] (i : I) : I→F₂ := fun j => if i=j then 1 else 0
theorem dual_coefficients {I : Type*} [Fintype I] [DecidableEq I] (L : Module.Dual F₂ (I → F₂)) (y :
    I → F₂) :
    L y=∑ i,y i*L (basisBit i) := by
  have h : (∑ i,y i • basisBit i)=y := by
    funext j;simp [Finset.sum_apply,basisBit,smul_eq_mul,mul_ite]
  conv_lhs => rw [←h,map_sum]
  simp only [map_smul,smul_eq_mul]
theorem masked_surjective (k : ℕ) (S A : Finset ℤ) (hA : A.card < 2 * (k + 1)) :
    Function.Surjective (maskedMap k S A) := by
  classical
  intro y; by_contra h
  have hn : y ∉ LinearMap.range (maskedMap k S A) := h
  obtain ⟨L, hy, hL⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let R := S.filter (fun i => ∃ hi : i ∈ S, L (basisBit (⟨i, hi⟩ : S)) ≠ 0)
  have mem (i : S) : i.val ∈ R ↔ L (basisBit i) ≠ 0 := by simp [R, i.property]
  have nz : R.Nonempty := by
    by_contra empty
    apply hy; rw [dual_coefficients]; apply Finset.sum_eq_zero; intro i _
    have zero : L (basisBit i) = 0 := by by_contra ne; exact empty ⟨i, (mem i).mpr ne⟩
    rw [zero, mul_zero]
  obtain ⟨a, ha, j, hj⟩ := unrevealed_singleton R A nz hA
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hj
  have rt : r ∈ hitRows R j a := by rw [hr]; simp
  obtain ⟨rR, rHit⟩ := Finset.mem_filter.mp rt
  let u : S := ⟨r, (Finset.mem_filter.mp rR).1⟩
  let w := axis k a j
  have clean : protectedWord k A w = w := by
    funext s t; by_cases e : s ∈ A
    · have ne : s ≠ a := by rintro rfl; exact ha e
      simp [protectedWord, w, axis, e, ne]
    · simp [protectedWord, e]
  have val (i : S) :
    maskedMap k S A w i = if leftSite i.val j = a ∨ rightSite i.val j = a then 1 else 0 := by
    change digit k (protectedWord k A w) i.val = _; rw [clean]; exact digit_axis ..
  have zer : L (maskedMap k S A w) = 0 := by
    have t : L (maskedMap k S A w) ∈ (LinearMap.range (maskedMap k S A)).map L :=
      ⟨_, ⟨w, rfl⟩, rfl⟩
    simpa only [hL, Submodule.mem_bot] using t
  apply (mem u).mp rR
  rw [dual_coefficients, Finset.sum_eq_single u] at zer
  · simpa [val, u, rHit] using zer
  · intro i _ ine
    by_cases z : L (basisBit i) = 0
    · simp [z]
    · have no : ¬(leftSite i.val j = a ∨ rightSite i.val j = a) := by
        intro yes
        have e : i.val ∈ hitRows R j a := Finset.mem_filter.mpr ⟨(mem i).mpr z, yes⟩
        rw [hr, Finset.mem_singleton] at e; exact ine (Subtype.ext e)
      simp [val, no]
  · simp
theorem paired_surjective (k : ℕ) (S A : Finset ℤ) (hA : A.card < 2 * (k + 1)) :
    Function.Surjective (fun w : Env k => ((fun i : A => w i), fun r : S => digit k w r)) := by
  intro p
  let base : Env k := fun i => if hi : i ∈ A then p.1 ⟨i, hi⟩ else 0
  obtain ⟨v, ev⟩ := masked_surjective k S A hA (fun r => p.2 r - digit k base r)
  refine ⟨base + protectedWord k A v, Prod.ext ?_ ?_⟩
  · funext i; simp [base, protectedWord, i.property]
  · funext r
    change digit k (base + protectedWord k A v) r = _
    rw [digit_add]; have e := congrFun ev r
    change digit k (protectedWord k A v) r = p.2 r - digit k base r at e
    rw [e]; abel
end A62U12.Ideal
