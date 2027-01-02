/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.QMat.Algebra
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.QMat.Coords

/-! # Masking rows and columns -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.QMat

open scoped Quaternion

variable {ι κ γ : Type}

section

open scoped Classical in
/-- Keep only rows with indices in the given set; all other entries become zero. -/
def rowsOn (s : Set ι) (A : QMat ι κ) : QMat ι κ :=
  QMat.of (fun i j => if i ∈ s then A i j else 0) <| by
    obtain ⟨a,b,h⟩ := A.isFinite
    refine ⟨a,b, ?_⟩
    intro i j
    split
    · exact fun p => h p
    · simp

variable (s : Set ι) (A B : QMat ι κ)

open scoped Classical in
theorem rowsOn_apply (i : ι) (j : κ) [Decidable (i ∈ s)] :
    A.rowsOn s i j = if i ∈ s then A i j else 0 := by
  rw [rowsOn, of_apply]; split <;> rfl

open scoped Classical in
theorem rowsOn_ne_zero_iff (i : ι) (j : κ) :
    A.rowsOn s i j ≠ 0 ↔ i ∈ s ∧ A i j ≠ 0 := by
  simp [rowsOn_apply]

open scoped Classical in
@[simp] theorem rowsOn_univ : A.rowsOn Set.univ = A := by
  exact ext fun _ _ => by simp [rowsOn_apply]

open scoped Classical in
@[simp] theorem rowsOn_empty : A.rowsOn ∅ = 0 := by
  exact ext fun _ _ => by simp [rowsOn_apply]

open scoped Classical in
theorem rowsOn_rowsOn (t : Set ι) :
    (A.rowsOn s).rowsOn t = A.rowsOn (s ∩ t) := by
  refine ext fun i j => ?_
  by_cases h : i ∈ t <;> simp [rowsOn_apply, h]

open scoped Classical in
@[simp] theorem rowsOn_idem : (A.rowsOn s).rowsOn s = A.rowsOn s := by
  rw [rowsOn_rowsOn, Set.inter_self]

open scoped Classical in
theorem rowsOn_add_rowsOn_compl : A.rowsOn s + A.rowsOn sᶜ = A := by
  refine ext fun i j => ?_
  by_cases h : i ∈ s <;> simp [rowsOn_apply, h]

open scoped Classical in
@[simp] theorem rowsOn_add : (A+B).rowsOn s = A.rowsOn s + B.rowsOn s := by
  refine ext fun i j => ?_
  by_cases h : i ∈ s <;> simp [rowsOn_apply, h]

open scoped Classical in
@[simp] theorem rowsOn_smul (r : ℝ) : (r • A).rowsOn s = r • A.rowsOn s := by
  refine ext fun i j => ?_
  by_cases h : i ∈ s <;> simp [rowsOn_apply, h]

open scoped Classical in
/-- rowsOn as a linear map. -/
def rowsOnLinear : QMat ι κ →ₗ[ℝ] QMat ι κ where
  toFun := rowsOn s
  map_add' := rowsOn_add s
  map_smul' r A := rowsOn_smul s A r

open scoped Classical in
@[simp] theorem rowsOnLinear_apply : rowsOnLinear s A = A.rowsOn s := rfl

open scoped Classical in
@[simp] theorem rowsOn_zero : (0 : QMat ι κ).rowsOn s = 0 :=
  map_zero (rowsOnLinear s)

open scoped Classical in
@[simp] theorem rowsOn_neg : (-A).rowsOn s = -A.rowsOn s :=
  map_neg (rowsOnLinear s) _

open scoped Classical in
@[simp] theorem rowsOn_sub : (A-B).rowsOn s = A.rowsOn s - B.rowsOn s :=
  map_sub (rowsOnLinear s) _ _

open scoped Classical in
@[simp] theorem rowsOn_rat_smul (r : ℚ) : (r • A).rowsOn s = r • A.rowsOn s := by
  refine ext fun i j => ?_
  by_cases h : i ∈ s <;> simp [rowsOn_apply, h]

open scoped Classical in
@[simp] theorem rowsOn_sum {α : Type*} (t : Finset α) (a : α → QMat ι κ) :
    (∑ i ∈ t, a i).rowsOn s = ∑ i ∈ t, (a i).rowsOn s :=
  map_sum (rowsOnLinear s) _ _

open scoped Classical in
theorem rowsOn_eq_self : A.rowsOn s = A ↔ ∀ ⦃i j⦄, A i j ≠ 0 → i ∈ s := by
  constructor
  · intro h i j p
    rw [← h] at p
    exact ((rowsOn_ne_zero_iff ..).mp p).1
  · intro h
    refine ext fun i j => ?_
    rw [rowsOn_apply]
    split
    · rfl
    · next hn => exact (not_ne_iff.mp fun p => hn (h p)).symm

open scoped Classical in
@[simp] theorem rowsOn_eq_self_coe (t : Finset ι) :
    A.rowsOn ↑t = A ↔ A.Rows t :=
  rowsOn_eq_self ..

open scoped Classical in
@[simp] theorem rows_rowsOn_coe (t : Finset ι) : (A.rowsOn ↑t).Rows t :=
  (rowsOn_eq_self_coe ..).mp (rowsOn_idem ..)

variable {A}

open scoped Classical in
theorem Rows.rowsOn {a} (h : A.Rows a) : (A.rowsOn s).Rows a :=
  fun _ _ p => h ((rowsOn_ne_zero_iff ..).mp p).2

open scoped Classical in
theorem Cols.rowsOn {b} (h : A.Cols b) : (A.rowsOn s).Cols b :=
  fun _ _ p => h ((rowsOn_ne_zero_iff ..).mp p).2

open scoped Classical in
theorem EntriesIn.rowsOn {S : Type} [SetLike S ℍ] [ZeroMemClass S ℍ] {U : S}
    (h : A.EntriesIn U) : (A.rowsOn s).EntriesIn U := by
  intro i j
  rw [rowsOn_apply]
  split
  · exact h _ _
  · exact zero_mem _

open scoped Classical in
theorem Rows.rowsOn_eq_filter {t : Finset ι} (h : A.Rows t)
    [DecidablePred (· ∈ s)] :
    A.rowsOn s = A.rowsOn (t.filter (· ∈ s)) := by
  rw [Finset.coe_filter]
  change _ = A.rowsOn (↑t ∩ s)
  rw [← rowsOn_rowsOn, (rowsOn_eq_self_coe ..).mpr h]

end

section

open scoped Classical in
/-- Keep only cols with indices in the given set; all other entries become zero. -/
def colsOn (s : Set κ) (A : QMat ι κ) : QMat ι κ :=
  QMat.of (fun i j => if j ∈ s then A i j else 0) <| by
    obtain ⟨a,b,h⟩ := A.isFinite
    refine ⟨a,b, ?_⟩
    intro i j
    split
    · exact fun p => h p
    · simp

variable (s : Set κ) (A B : QMat ι κ)

open scoped Classical in
theorem colsOn_apply (i : ι) (j : κ) [Decidable (j ∈ s)] :
    A.colsOn s i j = if j ∈ s then A i j else 0 := by
  rw [colsOn, of_apply]; split <;> rfl

open scoped Classical in
theorem colsOn_ne_zero_iff (i : ι) (j : κ) :
    A.colsOn s i j ≠ 0 ↔ j ∈ s ∧ A i j ≠ 0 := by
  simp [colsOn_apply]

open scoped Classical in
@[simp] theorem colsOn_univ : A.colsOn Set.univ = A := by
  exact ext fun _ _ => by simp [colsOn_apply]

open scoped Classical in
@[simp] theorem colsOn_empty : A.colsOn ∅ = 0 := by
  exact ext fun _ _ => by simp [colsOn_apply]

open scoped Classical in
theorem colsOn_colsOn (t : Set κ) :
    (A.colsOn s).colsOn t = A.colsOn (s ∩ t) := by
  refine ext fun i j => ?_
  by_cases h : j ∈ t <;> simp [colsOn_apply, h]

open scoped Classical in
@[simp] theorem colsOn_idem : (A.colsOn s).colsOn s = A.colsOn s := by
  rw [colsOn_colsOn, Set.inter_self]

open scoped Classical in
theorem colsOn_add_colsOn_compl : A.colsOn s + A.colsOn sᶜ = A := by
  refine ext fun i j => ?_
  by_cases h : j ∈ s <;> simp [colsOn_apply, h]

open scoped Classical in
@[simp] theorem colsOn_add : (A+B).colsOn s = A.colsOn s + B.colsOn s := by
  refine ext fun i j => ?_
  by_cases h : j ∈ s <;> simp [colsOn_apply, h]

open scoped Classical in
@[simp] theorem colsOn_smul (r : ℝ) : (r • A).colsOn s = r • A.colsOn s := by
  refine ext fun i j => ?_
  by_cases h : j ∈ s <;> simp [colsOn_apply, h]

open scoped Classical in
/-- colsOn as a linear map. -/
def colsOnLinear : QMat ι κ →ₗ[ℝ] QMat ι κ where
  toFun := colsOn s
  map_add' := colsOn_add s
  map_smul' r A := colsOn_smul s A r

open scoped Classical in
@[simp] theorem colsOnLinear_apply : colsOnLinear s A = A.colsOn s := rfl

open scoped Classical in
@[simp] theorem colsOn_zero : (0 : QMat ι κ).colsOn s = 0 :=
  map_zero (colsOnLinear s)

open scoped Classical in
@[simp] theorem colsOn_neg : (-A).colsOn s = -A.colsOn s :=
  map_neg (colsOnLinear s) _

open scoped Classical in
@[simp] theorem colsOn_sub : (A-B).colsOn s = A.colsOn s - B.colsOn s :=
  map_sub (colsOnLinear s) _ _

open scoped Classical in
@[simp] theorem colsOn_rat_smul (r : ℚ) : (r • A).colsOn s = r • A.colsOn s := by
  refine ext fun i j => ?_
  by_cases h : j ∈ s <;> simp [colsOn_apply, h]

open scoped Classical in
@[simp] theorem colsOn_sum {α : Type*} (t : Finset α) (a : α → QMat ι κ) :
    (∑ i ∈ t, a i).colsOn s = ∑ i ∈ t, (a i).colsOn s :=
  map_sum (colsOnLinear s) _ _

open scoped Classical in
theorem colsOn_eq_self : A.colsOn s = A ↔ ∀ ⦃i j⦄, A i j ≠ 0 → j ∈ s := by
  constructor
  · intro h i j p
    rw [← h] at p
    exact ((colsOn_ne_zero_iff ..).mp p).1
  · intro h
    refine ext fun i j => ?_
    rw [colsOn_apply]
    split
    · rfl
    · next hn => exact (not_ne_iff.mp fun p => hn (h p)).symm

open scoped Classical in
@[simp] theorem colsOn_eq_self_coe (t : Finset κ) :
    A.colsOn ↑t = A ↔ A.Cols t :=
  colsOn_eq_self ..

open scoped Classical in
@[simp] theorem cols_colsOn_coe (t : Finset κ) : (A.colsOn ↑t).Cols t :=
  (colsOn_eq_self_coe ..).mp (colsOn_idem ..)

variable {A}

open scoped Classical in
theorem Rows.colsOn {a} (h : A.Rows a) : (A.colsOn s).Rows a :=
  fun _ _ p => h ((colsOn_ne_zero_iff ..).mp p).2

open scoped Classical in
theorem Cols.colsOn {b} (h : A.Cols b) : (A.colsOn s).Cols b :=
  fun _ _ p => h ((colsOn_ne_zero_iff ..).mp p).2

open scoped Classical in
theorem EntriesIn.colsOn {S : Type} [SetLike S ℍ] [ZeroMemClass S ℍ] {U : S}
    (h : A.EntriesIn U) : (A.colsOn s).EntriesIn U := by
  intro i j
  rw [colsOn_apply]
  split
  · exact h _ _
  · exact zero_mem _

open scoped Classical in
theorem Cols.colsOn_eq_filter {t : Finset κ} (h : A.Cols t)
    [DecidablePred (· ∈ s)] :
    A.colsOn s = A.colsOn (t.filter (· ∈ s)) := by
  rw [Finset.coe_filter]
  change _ = A.colsOn (↑t ∩ s)
  rw [← colsOn_colsOn, (colsOn_eq_self_coe ..).mpr h]

end

section

variable (s : Set ι) (t : Set κ) (A : QMat ι κ)

open scoped Classical in
@[simp] theorem adj_rowsOn : (A.rowsOn s).adj = A.adj.colsOn s := by
  refine ext fun i j => ?_
  by_cases h : j ∈ s <;> simp [rowsOn_apply, colsOn_apply, h]

open scoped Classical in
@[simp] theorem adj_colsOn : (A.colsOn t).adj = A.adj.rowsOn t := by
  rw [← adj_eq_iff, adj_rowsOn, adj_adj, adj_adj]

open scoped Classical in
theorem colsOn_rowsOn :
    (A.rowsOn s).colsOn t = (A.colsOn t).rowsOn s := by
  refine ext fun i j => ?_
  by_cases h : j ∈ t <;> simp [rowsOn_apply, colsOn_apply, h]

open scoped Classical in
theorem rowsOn_coe (u : Finset ι) : A.rowsOn u = diagId u * A :=
  ext fun i j => by rw [rowsOn_apply, diagId_mul_apply]; simp

open scoped Classical in
theorem colsOn_coe (v : Finset κ) : A.colsOn v = A * diagId v :=
  ext fun i j => by rw [colsOn_apply, mul_diagId_apply]; simp

open scoped Classical in
theorem rowsOn_mul (B : QMat κ γ) :
    (A * B).rowsOn s = A.rowsOn s * B := by
  refine ext fun i j => ?_
  by_cases h : i ∈ s <;> simp [mul_apply, rowsOn_apply, h]

open scoped Classical in
theorem colsOn_mul (B : QMat κ γ) (u : Set γ) :
    (A * B).colsOn u = A * B.colsOn u := by
  rw [← adj_eq_iff, adj_colsOn, adj_mul, rowsOn_mul, adj_mul, adj_colsOn]

open scoped Classical in
theorem mul_rowsOn (B : QMat κ γ) :
    A * B.rowsOn t = A.colsOn t * B := by
  refine ext fun i j => ?_
  rw [mul_apply, mul_apply]
  congr 1
  ext1 k
  by_cases h : k ∈ t <;> simp [rowsOn_apply, colsOn_apply, h]

open scoped Classical in
theorem tr_rowsOn (B : QMat ι ι) :
    (B.rowsOn s).tr = (B.colsOn s).tr := by
  simp [tr, rowsOn_apply, colsOn_apply]

end

end OAI.NumberTheory.BSD.RADCOM.QMat
