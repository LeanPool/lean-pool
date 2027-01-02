/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Volume.Sky
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Block

/-!
# Matrix of a packet addition and width vector
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C09

open Filter
open scoped Quaternion Topology

variable {ι κ : Type} {a : ℕ}

open scoped Classical in
/-- Read effective widths off a matrix. -/
def widths (a : ℕ) (D : HMat ι) (i : ι) : ℝ := a * D.diagonal i

open scoped Classical in
lemma widths_apply (a : ℕ) (D : HMat ι) (i : ι) :
    widths a D i = a * D.diagonal i := rfl

open scoped Classical in
@[simp] lemma widths_zero (a : ℕ) : widths a (0 : HMat ι) = 0 := by
  funext; simp [widths, HMat.diagonal]

open scoped Classical in
@[simp] lemma widths_add (a : ℕ) (D E : HMat ι) :
    widths a (D + E) = widths a D + widths a E := by
  funext; simp [widths, HMat.diagonal, mul_add]

open scoped Classical in
@[simp] lemma widths_sub (a : ℕ) (D E : HMat ι) :
    widths a (D - E) = widths a D - widths a E := by
  funext; simp [widths, HMat.diagonal, mul_sub]

open scoped Classical in
@[simp] lemma widths_smul (a : ℕ) (s : ℝ) (D : HMat ι) :
    widths a (s • D) = s • widths a D := by
  funext; simp [widths, HMat.diagonal]; ring

open scoped Classical in
lemma widths_block (a : ℕ) (D : HMat ι) (M : QMat ι κ) (E : HMat κ) :
    widths a (D.block M E) = Sum.elim (widths a D) (widths a E) := by
  funext i; cases i <;> rfl

open scoped Classical in
lemma widths_aug (ha : 0 < a) (D : HMat ι) (x : QCol ι) (t : ℝ) :
    widths a (D.aug x (t/a)) = vaug (widths a D) t := by
  funext i; cases i
  · rfl
  · change (a : ℝ) * (t / a) = t
    exact mul_div_cancel₀ _ (by positivity)

open scoped Classical in
lemma coe_widths_div (ha : 0 < a) (D : HMat ι) (i : ι) :
    ((widths a D i / a : ℝ) : ℍ) = D i i := by
  simp [widths, ha.ne']

variable [Finite ι]

open scoped Classical in
/-- Diagonal matrix with given effective widths. -/
def wdiag (a : ℕ) (k : ι → ℝ) : HMat ι := .diag (fun i => k i / a)

open scoped Classical in
lemma wdiag_apply [DecidableEq ι] (a : ℕ) (k : ι → ℝ) (i j : ι) :
    wdiag a k i j = if i = j then ((k i / a : ℝ) : ℍ) else 0 :=
  QMat.diag_apply _ _ _

open scoped Classical in
@[simp] lemma wdiag_diag (a : ℕ) (k : ι → ℝ) (i : ι) :
    wdiag a k i i = ((k i / a : ℝ) : ℍ) := by rw [wdiag_apply, ite_eq_left rfl]

open scoped Classical in
@[simp] lemma wdiag_of_ne (a : ℕ) (k : ι → ℝ) {i j : ι} (h : i ≠ j) :
    wdiag a k i j = 0 := by simp [wdiag_apply, h]

open scoped Classical in
@[simp] lemma wdiag_zero (a : ℕ) : wdiag a (0 : ι → ℝ) = 0 :=
  HMat.ext_apply fun i j => by simp [wdiag_apply]

open scoped Classical in
@[simp] lemma wdiag_add (a : ℕ) (k l : ι → ℝ) :
    wdiag a (k+l) = wdiag a k + wdiag a l := by
  apply HMat.ext_apply; intro i j
  by_cases h : i = j <;> simp [h, add_div]

open scoped Classical in
@[simp] lemma wdiag_sub (a : ℕ) (k l : ι → ℝ) :
    wdiag a (k-l) = wdiag a k - wdiag a l := by
  rw [eq_sub_iff_add_eq, ← wdiag_add, sub_add_cancel]

open scoped Classical in
@[simp] lemma wdiag_smul (a : ℕ) (t : ℝ) (k : ι → ℝ) :
    wdiag a (t • k) = t • wdiag a k := by
  apply HMat.ext_apply; intro i j
  by_cases h : i = j <;> simp [h, mul_div_assoc, Quaternion.coe_mul_eq_smul]

open scoped Classical in
lemma widths_wdiag (ha : 0 < a) (k : ι → ℝ) :
    widths a (wdiag a k) = k := by
  funext i; rw [widths, HMat.diagonal, wdiag_diag, Quaternion.re_coe]
  exact mul_div_cancel₀ _ (by positivity)

open scoped Classical in
lemma wdiag_block [Finite κ] (a : ℕ) (k : ι → ℝ) (l : κ → ℝ) :
    wdiag a (Sum.elim k l) = (wdiag a k).block 0 (wdiag a l) := by
  apply HMat.ext_apply; rintro (i|i) (j|j) <;> simp [wdiag_apply]

open scoped Classical in
lemma wdiag_vaug (a : ℕ) (k : ι → ℝ) (t : ℝ) :
    wdiag a (vaug k t) = (wdiag a k).aug 0 (t/a) := by
  apply HMat.ext_apply; rintro (i|⟨⟩) (j|⟨⟩) <;> simp [wdiag_apply]

namespace Edges

open scoped Classical in
/-- Matrix of a packet addition and effective widths. Off-diagonal mixed
degree `q` on orientation `i → j` is placed in entry `(j,i)`. -/
def coeff (A : Edges ι Packet) (a : ℕ) (k : ι → ℝ) : HMat ι where
  mat := .ofMatrix (Matrix.of fun i j => wdiag a k i j + (A j i).q)
  adj_mat := by
    apply QMat.ext; intro i j
    simp [HMat.star_apply, ← Packet.q_star, flip]

open scoped Classical in
lemma coeff_apply (A : Edges ι Packet) (a : ℕ) (k : ι → ℝ) (i j : ι) :
    A.coeff a k i j = wdiag a k i j + (A j i).q := rfl

open scoped Classical in
@[simp] lemma coeff_diag (A : Edges ι Packet) (a : ℕ) (k : ι → ℝ) (i : ι) :
    A.coeff a k i i = ((k i / a : ℝ) : ℍ) := by simp [coeff_apply]

open scoped Classical in
@[simp] lemma coeff_of_ne (A : Edges ι Packet) (a : ℕ) (k : ι → ℝ) {i j : ι} (h : i ≠ j) :
    A.coeff a k i j = (A j i).q := by simp [coeff_apply, h]

open scoped Classical in
lemma widths_coeff (A : Edges ι Packet) (ha : 0 < a) (k : ι → ℝ) :
    widths a (A.coeff a k) = k := by
  funext i; rw [widths, HMat.diagonal, coeff_diag, Quaternion.re_coe]
  exact mul_div_cancel₀ _ (by positivity)

open scoped Classical in
@[simp] lemma coeff_zero (a : ℕ) (k : ι → ℝ) :
    (0 : Edges ι Packet).coeff a k = wdiag a k :=
  HMat.ext_apply fun i j => by simp [coeff_apply]

open scoped Classical in
lemma coeff_add (A B : Edges ι Packet) (a : ℕ) (k l : ι → ℝ) :
    (A + B).coeff a (k+l) = A.coeff a k + B.coeff a l := by
  apply HMat.ext_apply; intro i j
  simpa [coeff_apply] using add_add_add_comm (wdiag a k i j) (wdiag a l i j)
    (A j i).q (B j i).q

open scoped Classical in
lemma coeff_shift (A : Edges ι Packet) (a : ℕ) (k l : ι → ℝ) :
    A.coeff a (k+l) = A.coeff a k + wdiag a l := by
  simpa using coeff_add A 0 a k l

end Edges
end OAI.NumberTheory.BSD.RADCOM.C09
