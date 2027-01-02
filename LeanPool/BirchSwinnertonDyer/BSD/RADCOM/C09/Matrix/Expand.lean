/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Block

/-! # Spreading a matrix block along the fibres of a map -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C09

open Filter
open scoped Quaternion Topology

variable {J K L : Type}

open scoped Classical in
/-- The number of elements in the fibre of `f` over `j`. -/
def fiberSize (f : L → J) (j : J) : ℕ := Nat.card {l // f l = j}

open scoped Classical in
/-- The inverse square root of the size of the fibre of `f` over `j`. -/
def amplitude (f : L → J) (j : J) : ℝ := (Real.sqrt (fiberSize f j : ℝ))⁻¹

open scoped Classical in
@[simp] theorem fiberSize_fst (j : J) :
    fiberSize (Prod.fst : J × L → J) j = Nat.card L :=
  Nat.card_congr
    { toFun := fun l => l.val.2
      invFun := fun l => ⟨(j, l), rfl⟩
      left_inv := by rintro ⟨⟨_, _⟩, rfl⟩; rfl
      right_inv := by intro; rfl }

open scoped Classical in
@[simp] theorem amplitude_fst (j : J) :
    amplitude (Prod.fst : J × L → J) j = (Real.sqrt (Nat.card L : ℝ))⁻¹ := by
  rw [amplitude, fiberSize_fst]

variable [Finite J] [Finite L]

open scoped Classical in
/-- The matrix of `f` with each column normalised by the inverse square root of its fibre size. -/
def sprMap (f : L → J) : QMat L J :=
  QMat.select f * (HMat.diag (amplitude f)).mat

open scoped Classical in
/-- The spread of `A` along `f`: `a⁻¹ • 1` plus the push of `A - 1` through `sprMap f`. -/
def sprBlock (a : ℕ) (f : L → J) (A : HMat J) : HMat L :=
  (a : ℝ)⁻¹ • 1 + (A - 1).push (sprMap f)

open scoped Classical in
/-- Expand spread indices. Individuals (`K`) unchanged. -/
def expandMat (a : ℕ) (f : L → J) (D : HMat (J ⊕ K)) : HMat (L ⊕ K) :=
  HMat.block (sprBlock a f D.ul) (sprMap f * D.ur) D.lr

variable (a : ℕ) (f : L → J) (D : HMat (J ⊕ K))

open scoped Classical in
@[simp] theorem ul_expandMat :
    (expandMat a f D).ul = sprBlock a f D.ul := by simp [expandMat]

open scoped Classical in
@[simp] theorem ur_expandMat :
    (expandMat a f D).ur = sprMap f * D.ur := by simp [expandMat]

open scoped Classical in
@[simp] theorem lr_expandMat :
    (expandMat a f D).lr = D.lr := by simp [expandMat]

open scoped Classical in
theorem sprMap_apply [DecidableEq J] (l : L) (j : J) :
    sprMap f l j = if f l = j then (amplitude f (f l) : ℍ) else 0 := by
  let := Fintype.ofFinite J
  simp [sprMap, QMat.mul_apply, QMat.select_apply, QMat.diag_apply,
    finsum_eq_sum_of_fintype, ite_mul]
  split <;> simp_all

open scoped Classical in
theorem sprMap_mul_apply (B : QMat J K) (l : L) (k : K) :
    (sprMap f * B) l k = amplitude f (f l) • B (f l) k := by
  let := Fintype.ofFinite J
  simp [QMat.mul_apply, sprMap_apply, finsum_eq_sum_of_fintype, ite_mul,
    Quaternion.coe_mul_eq_smul]

open scoped Classical in
theorem mul_sprMap_adj_apply (B : QMat K J) (k : K) (l : L) :
    (B * (sprMap f).adj) k l = amplitude f (f l) • B k (f l) := by
  apply star_injective
  rw [← QMat.adj_apply, QMat.adj_mul, QMat.adj_adj, sprMap_mul_apply, QMat.adj_apply]
  simp

open scoped Classical in
theorem push_sprMap_apply (A : HMat J) (l l' : L) :
    A.push (sprMap f) l l' =
      (amplitude f (f l) * amplitude f (f l')) • A (f l) (f l') := by
  rw [HMat.mat_push, mul_sprMap_adj_apply, sprMap_mul_apply, mul_comm, mul_smul]

open scoped Classical in
theorem sprMap_fst :
    sprMap (Prod.fst : J × L → J) =
      (Real.sqrt (Nat.card L : ℝ))⁻¹ • QMat.select Prod.fst := by
  ext l j : 1
  rw [sprMap_apply, QMat.smul_apply, QMat.select_apply, amplitude_fst]
  split <;> simp [← Quaternion.coe_mul_eq_smul]

open scoped Classical in
theorem sprBlock_apply (A : HMat J) (l l' : L) :
    sprBlock a f A l l' = (a : ℝ)⁻¹ • (1 : QMat L L) l l' +
      (amplitude f (f l) * amplitude f (f l')) •
        (A (f l) (f l') - (1 : QMat J J) (f l) (f l')) := by
  rw [sprBlock, HMat.mat_add, QMat.add_apply, push_sprMap_apply]; rfl

open scoped Classical in
theorem expandMat_inl_inl (l l' : L) :
    expandMat a f D (.inl l) (.inl l') =
      (a : ℝ)⁻¹ • (1 : QMat L L) l l' +
      (amplitude f (f l) * amplitude f (f l')) •
        (D (.inl (f l)) (.inl (f l')) - (1 : QMat J J) (f l) (f l')) :=
  sprBlock_apply a f D.ul l l'

open scoped Classical in
theorem expandMat_inl_inr (l : L) (k : K) :
    expandMat a f D (.inl l) (.inr k) =
      amplitude f (f l) • D (.inl (f l)) (.inr k) :=
  sprMap_mul_apply f D.ur l k

open scoped Classical in
theorem expandMat_inr_inl (k : K) (l : L) :
    expandMat a f D (.inr k) (.inl l) =
      amplitude f (f l) • D (.inr k) (.inl (f l)) := by
  rw [← HMat.star_apply, expandMat_inl_inr]
  simp [HMat.star_apply]

open scoped Classical in
theorem expandMat_inr_inr (k k' : K) :
    expandMat a f D (.inr k) (.inr k') = D (.inr k) (.inr k') := rfl

end OAI.NumberTheory.BSD.RADCOM.C09
