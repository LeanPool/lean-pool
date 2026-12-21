/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZTS2Upper
public import LeanPool.BinaryMovieApproximation.A62U12.YNoisyWords
public import Mathlib.Probability.ProductMeasure

/-! The actual two-sided crossing-index environment and the CP10 buffer.
Reflection is centered between A_0 and A_1, i.e. at B_0. -/

@[expose] public section
noncomputable section
namespace A62U12.Ideal
open A62U12.Family MeasureTheory ProbabilityTheory Set
open scoped ENNReal
/-- Bi-infinite sequence of finite binary words. -/
abbrev Env (k : ℕ) := ℤ → Word k
/-- Uniform probability measure on the finite word alphabet. -/
def wordLaw (k : ℕ) : Measure (Word k) := (Fintype.card (Word k):ℝ≥0∞)⁻¹ • Measure.count
instance (k : ℕ) : IsProbabilityMeasure (wordLaw k) where
  measure_univ := by simp [wordLaw,Measure.count_apply_finite,ENNReal.inv_mul_cancel]
/-- Product law of independent uniform words indexed by all integers. -/
def iid (k : ℕ) : Measure (Env k) := Measure.infinitePi (fun _ : ℤ => wordLaw k)
instance (k : ℕ) : IsProbabilityMeasure (iid k) := by unfold iid; infer_instance
/-- Read the length-`2k+2` local buffer positioned around word index `i`. -/
def buffer (k : ℕ) (w : Env k) (i : ℤ) : Buffer k := fun a => w (i+a.val-k)
/-- Parity digit computed from the sliding buffer at the specified index. -/
def digit (k : ℕ) (w : Env k) (i : ℤ) := parity k (buffer k w i)
theorem buffer_center (k : ℕ) (w : Env k) (i : ℤ) : centerWord k (buffer k w i)=w i := by
  change w (i+(k:ℤ)-k)=_;congr 1;omega
theorem digit_stencil (k : ℕ) (w : Env k) (i : ℤ) :
    digit k w i=∑ j : Fin (k+1),(w (leftSite i j) j+w (rightSite i j) j) := by
  change (∑ j : Fin (k+1), (buffer k w i (left k j) j + buffer k w i (right k j) j))=_
  apply Finset.sum_congr rfl;intro j _
  change w (i+((k-j.val:ℕ):ℤ)-k) j + w (i+((k+1+j.val:ℕ):ℤ)-k) j=_
  have a : i+((k-j.val:ℕ):ℤ)-k=leftSite i j := by unfold leftSite; omega
  have b : i+((k+1+j.val:ℕ):ℤ)-k=rightSite i j := by unfold rightSite;omega
  rw [a,b]
theorem buffer_next (k : ℕ) (w : Env k) (i : ℤ) : buffer k w (i+1)=
    (appendPerm (2*k+1) (Word k) (buffer k w i,w (i+k+2))).1 := by
  change buffer k w (i+1) = Fin.snoc (Fin.tail (buffer k w i)) (w (i+k+2))
  funext j;refine Fin.lastCases ?_ (fun a => ?_) j
  · rw [Fin.snoc_last];unfold buffer;congr 1;simp [Fin.val_last];omega
  · rw [Fin.snoc_castSucc];unfold buffer Fin.tail;congr 1;simp [Fin.val_succ];omega
/-- Return the center word and its associated stencil parity. -/
def readPair (k : ℕ) (w : Env k) (i : ℤ) := (w i,digit k w i)
/-- Permutation of the integer indices given by reflection `x ↦ c-x`. -/
def reflect (c : ℤ) : Equiv.Perm ℤ where
  toFun x := c-x
  invFun x := c-x
  left_inv x := by dsimp;omega
  right_inv x := by dsimp;omega
/-- Reindex a word environment by a permutation of the integers. -/
def relabel {k : ℕ} (e : Equiv.Perm ℤ) (w : Env k) : Env k := fun i => w (e i)
theorem iid_permute (k : ℕ) (e : Equiv.Perm ℤ) : MeasurePreserving (relabel (k:=k) e) (iid k)
    (iid k) := by
  refine ⟨Measurable.of_eval (fun i => measurable_pi_apply (e i)),?_⟩
  have h := Measure.infinitePi_map_piCongrLeft (fun _ : ℤ => wordLaw k) e.symm
  have q : (relabel (k:=k) e) = (MeasurableEquiv.piCongrLeft (fun _ : ℤ => Word k) e.symm) := by
    funext w i
    obtain ⟨j,rfl⟩ := e.symm.surjective i
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    simp [relabel]
  rw [q];exact h
theorem reflected_digit (k : ℕ) (c i : ℤ) (w : Env k) :
    digit k (relabel (reflect c) w) i=digit k w (c-i-1) := by
  rw [digit_stencil,digit_stencil]
  apply Finset.sum_congr rfl;intro j _
  change w (c-leftSite i j) j + w (c-rightSite i j) j=_
  have h : c-leftSite i j=rightSite (c-i-1) j := by unfold leftSite rightSite;omega
  have h' : c-rightSite i j=leftSite (c-i-1) j := by unfold leftSite rightSite;omega
  rw [h,h',add_comm]
theorem shifted_digit (k : ℕ) (c i : ℤ) (w : Env k) :
    digit k (fun n => w (n+c)) i=digit k w (i+c) := by
  rw [digit_stencil,digit_stencil];apply Finset.sum_congr rfl;intro j _
  have a : leftSite i j+c=leftSite (i+c) j := by unfold leftSite;ring
  have b : rightSite i j+c=rightSite (i+c) j := by unfold rightSite;ring
  simp [a,b]
theorem digit_meas (k : ℕ) (i : ℤ) : Measurable (fun w : Env k => digit k w i) := by
  apply (measurable_of_countable (parity k)).comp
  exact Measurable.of_eval (fun a => measurable_pi_apply _)
end A62U12.Ideal
