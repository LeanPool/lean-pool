/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-! A62U5-004, DRE7 §3. Alternative to grouping the Leibniz expansion:
symmetrize one independent cell-rotation and its inverse, then use row
multilinearity to keep a prescribed support. Handles the coincident positive
and negative characters at denominator two. -/

@[expose] public section


namespace A62U5.RoundTwo
open Matrix
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

/-- Forget which of the two copies contains the row index. -/
abbrev ix (i : I ⊕ I) : I := Sum.elim id id i

/-- Only one independent automorphism per selected diagonal cell is needed.
It fixes the phase, and fixes every other sampled cell. -/
structure Rotates (U : Matrix (I ⊕ I) I K) (z : K) : Prop where
  nonzero : z ≠ 0
  nontrivial : z ≠ 1
  atCell : ∀ i, ∃ σ : K ≃+* K, σ z = z ∧
    σ (U i (ix i)) = z * U i (ix i) ∧
    ∀ t k, (t ≠ i ∨ k ≠ ix i) → σ (U t k) = U t k

/-- Matrix after filtering selected rows down to the matching pair of columns. -/
def masked (U : Matrix (I ⊕ I) I K) (s : Finset (I ⊕ I)) : Matrix (I ⊕ I) (I ⊕ I) K :=
  fun t c => if t ∈ s ∧ ix c ≠ ix t then 0 else
    Sum.elim (fun k => U t k) (fun k => (U t k)⁻¹) c

private theorem inverse_rules {z x : K} {σ : K ≃+* K} (hz : z ≠ 0)
    (fixz : σ z = z) (rot : σ x = z * x) : σ.symm x = z⁻¹*x := by
  apply σ.injective
  simp [fixz, rot, hz]

private theorem symWeight_ne {z : K} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    z + z⁻¹ - 2 ≠ 0 := by
  intro h
  have he : (z - 1)^2 = 0 := by
    field_simp [h0] at h
    linear_combination h
  exact h1 (sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp he))

private theorem masked_insert_singular (U : Matrix (I ⊕ I) I K) {z : K}
    (hrot : Rotates U z) (s : Finset (I ⊕ I)) (i : I ⊕ I) (hi : i ∉ s)
    (hzdet : (masked U s).det = 0) : (masked U (insert i s)).det = 0 := by
  obtain ⟨σ, fixz, rot, fixed⟩ := hrot.atCell i
  have invrot := inverse_rules hrot.nonzero fixz rot
  have invfixed (t k) (h : t ≠ i ∨ k ≠ ix i) : σ.symm (U t k) = U t k := by
    apply σ.injective
    simpa using (fixed t k h).symm
  let M := masked U s
  let newRow := (masked U (insert i s)) i
  let r₁ : (I ⊕ I) → K := fun c => σ (M i c)
  let r₂ : (I ⊕ I) → K := fun c => σ.symm (M i c)
  have maprows (ρ : K ≃+* K) (hρ : ∀ t k, t ≠ i → ρ (U t k) = U t k) :
      M.map ρ = M.updateRow i (fun c => ρ (M i c)) := by
    ext t c
    by_cases ht : t = i
    · subst t; simp
    · cases c with
      | inl k => by_cases hm : t ∈ s ∧ k ≠ ix t <;> simp [M, masked, ht, hm, hρ t k ht]
      | inr k => by_cases hm : t ∈ s ∧ k ≠ ix t <;> simp [M, masked, ht, hm, hρ t k ht]
  have d₁ : (M.updateRow i r₁).det = 0 := by
    rw [← maprows σ (fun t k ht => fixed t k (Or.inl ht))]
    exact (σ.map_det M).symm.trans (by rw [show M.det = 0 from hzdet, map_zero])
  have d₂ : (M.updateRow i r₂).det = 0 := by
    rw [← maprows σ.symm (fun t k ht => invfixed t k (Or.inl ht))]
    exact (σ.symm.map_det M).symm.trans (by rw [show M.det = 0 from hzdet, map_zero])
  have rowEq : (z+z⁻¹-2) • newRow = r₁ + r₂ + (-2 : K) • M i := by
    funext c
    cases c with
    | inl k =>
      by_cases hk : k = ix i
      · subst k
        simp [newRow, M, r₁, r₂, masked, hi, ix, rot, invrot, sub_mul, add_mul]; ring
      · simp [newRow, M, r₁, r₂, masked, hi, ix, hk, fixed i k (Or.inr hk),
          invfixed i k (Or.inr hk)]; ring
    | inr k =>
      by_cases hk : k = ix i
      · subst k
        simp [newRow, M, r₁, r₂, masked, hi, ix, rot, invrot]; ring
      · simp [newRow, M, r₁, r₂, masked, hi, ix, hk, fixed i k (Or.inr hk),
          invfixed i k (Or.inr hk)]; ring
  have scalar : (z+z⁻¹-2) * (M.updateRow i newRow).det = 0 := by
    rw [← det_updateRow_smul, rowEq, det_updateRow_add, det_updateRow_add,
        det_updateRow_smul, updateRow_eq_self, d₁, d₂, hzdet]; ring
  have hup : M.updateRow i newRow = masked U (insert i s) := by
    ext t c
    by_cases ht : t = i
    · subst t; simp [newRow]
    · simp [M, masked, ht]
  rw [← hup]
  exact (mul_eq_zero.mp scalar).resolve_left (symWeight_ne hrot.nonzero hrot.nontrivial)

private theorem paired_terminal_nonsingular (U : Matrix (I ⊕ I) I K)
    (hp : ∀ k, U (.inl k) k * (U (.inr k) k)⁻¹ ≠ U (.inr k) k * (U (.inl k) k)⁻¹) :
    (masked U Finset.univ).det ≠ 0 := by
  intro hd
  obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  apply hv
  have row (t : I ⊕ I) : U t (ix t) * v (.inl (ix t)) + (U t (ix t))⁻¹ * v (.inr (ix t)) = 0 := by
    have he := congrFun hmv t
    simp only [mulVec, dotProduct, masked, Finset.mem_univ, ix, ne_eq, true_and, ite_not,
      ite_mul, zero_mul, Fintype.sum_sum_type, Sum.elim_inl, id_eq, Sum.elim_inr,
      Pi.zero_apply] at he
    change (∑ j, if j = ix t then U t j * v (.inl j) else 0) +
      (∑ j, if j = ix t then (U t j)⁻¹ * v (.inr j) else 0) = 0 at he
    rw [Fintype.sum_ite_eq' (ix t) (fun a => U t a * v (.inl a)),
        Fintype.sum_ite_eq' (ix t) (fun a => (U t a)⁻¹ * v (.inr a))] at he
    exact he
  have pair (k : I) : v (.inl k) = 0 ∧ v (.inr k) = 0 := by
    let a := U (.inl k) k
    let b := U (.inr k) k
    have hl : a * v (.inl k) + a⁻¹ * v (.inr k) = 0 := row (.inl k)
    have hr : b * v (.inl k) + b⁻¹ * v (.inr k) = 0 := row (.inr k)
    have hn : a*b⁻¹-b*a⁻¹ ≠ 0 := sub_ne_zero.mpr (hp k)
    constructor
    · apply (mul_eq_zero.mp ?_).resolve_left hn
      linear_combination b⁻¹*hl-a⁻¹*hr
    · apply (mul_eq_zero.mp ?_).resolve_left hn
      linear_combination a*hr-b*hl
  funext t
  cases t with
  | inl k => exact (pair k).1
  | inr k => exact (pair k).2

/-- Full paired determinant, for arbitrary dimension and characteristic, from
genuine field rotations on the target cells. No determinant or independence
of permutation terms is a hypothesis. At q=2 take z=-1 in characteristic zero. -/
theorem paired_det_ne_zero (U : Matrix (I ⊕ I) I K) {z : K} (hrot : Rotates U z)
    (hp : ∀ k, U (.inl k) k * (U (.inr k) k)⁻¹ ≠ U (.inr k) k * (U (.inl k) k)⁻¹) :
    (fromCols U (fun t k => (U t k)⁻¹)).det ≠ 0 := by
  intro hd
  have base : (masked U ∅).det = 0 := by
    convert hd using 2
    ext t c
    cases c <;> rfl
  have every (s : Finset (I ⊕ I)) : (masked U s).det = 0 := by
    induction s using Finset.induction_on with
    | empty => exact base
    | insert i s hi ih => exact masked_insert_singular U hrot s i hi ih
  exact paired_terminal_nonsingular U hp (every _)

end A62U5.RoundTwo
