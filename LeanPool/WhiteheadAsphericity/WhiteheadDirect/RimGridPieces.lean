/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RimGridClock

/-!
# Equal closed subintervals of the rim path

The index permutation rotates by one. The final marked parameter is
identified with zero by the rim path, and these are its only distinct
parameters with equal images.
-/

@[expose] public section

open Set Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.RimGrid
open Period

variable {n : ℕ}

private theorem rotate (i : Fin n) :
    (finRotate n i).val = i.val + 1 ∨ (i.val + 1 = n ∧ (finRotate n i).val = 0) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    rw [finRotate_apply,Fin.val_add_one]
    split
    · next e => rw [e,Fin.val_last]; exact .inr ⟨rfl,rfl⟩
    · exact .inl rfl

private theorem next_of_succ {i j : Fin n} (e : i.val + 1 = j.val) :
    finRotate n i = j := by
  have := rotate i
  apply Fin.ext
  omega

private theorem next_of_last {i j : Fin n} (e : i.val + 1 = n) (z : j.val = 0) :
    finRotate n i = j := by
  have := rotate i
  apply Fin.ext
  omega

/-- Rescale the unit interval to a specified segment of the uniform subdivision. -/
def mark (i : Fin n) : C(I,I) where
  toFun t := ⟨((i.val : ℝ) + (t : ℝ)) / n,by
    have pos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
    have bound : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    exact ⟨by have := t.property.1; positivity,(div_le_iff₀ pos).mpr (by linarith [t.property.2])⟩⟩
  continuous_toFun := by fun_prop

theorem mark_mul (i : Fin n) (t : I) :
    (mark i t : ℝ) * n = (i.val : ℝ) + (t : ℝ) := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  exact div_mul_cancel₀ _ pos.ne'

private theorem mark_eq (i : Fin n) (s t : I) :
    mark i s = t ↔ (i.val : ℝ) + (s : ℝ) = (t : ℝ) * n := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  rw [← mark_mul,mul_left_inj' pos.ne',Subtype.ext_iff]

theorem join (i : Fin n) :
    clock (mark i 1) = clock (mark (finRotate n i) 0) := by
  rcases rotate i with e|⟨e,z⟩
  · apply congrArg clock
    rw [mark_eq,mark_mul,e]
    simp
  · have a : mark i 1 = 1 := by
      rw [mark_eq,Set.Icc.coe_one,one_mul]
      exact_mod_cast e
    have b : mark (finRotate n i) 0 = 0 := by rw [mark_eq,z]; simp
    rw [a,b,clock_join]

private theorem end_unique {i j : Fin n} {s t : I}
    (hi : mark i s = 1) (hj : mark j t = 0) :
    finRotate n i = j ∧ s = 1 ∧ t = 0 := by
  rw [mark_eq,Set.Icc.coe_one,one_mul] at hi
  rw [mark_eq,Set.Icc.coe_zero,zero_mul] at hj
  have bound : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have h₁ : i.val + 1 = n := by
    exact_mod_cast (show (i.val : ℝ) + 1 = n by linarith [s.property.2])
  have h₀ : j.val = 0 := by
    exact_mod_cast (show (j.val : ℝ) = 0 by linarith [t.property.1,Nat.cast_nonneg (α := ℝ) j.val])
  refine ⟨next_of_last h₁ h₀,Subtype.ext ?_,Subtype.ext ?_⟩
  · rw [Set.Icc.coe_one]
    linarith [s.property.2]
  · rw [h₀,Nat.cast_zero,zero_add] at hj
    exact hj

private theorem adj {i j : Fin n} {s t : I} (ij : i.val < j.val)
    (e : (i.val : ℝ) + (s : ℝ) = (j.val : ℝ) + (t : ℝ)) :
    finRotate n i = j ∧ s = 1 ∧ t = 0 := by
  have bound : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast ij
  have h : (i.val : ℝ) + 1 = j.val := by linarith [s.property.2,t.property.1]
  refine ⟨next_of_succ (by exact_mod_cast h),Subtype.ext ?_,Subtype.ext ?_⟩
  · rw [Set.Icc.coe_one]
    linarith [s.property.2,t.property.1]
  · rw [Set.Icc.coe_zero]
    linarith [s.property.2,t.property.1]

theorem arc_unique (i j : Fin n) (s t : I)
    (e : clock (mark i s) = clock (mark j t)) :
    (i = j ∧ s = t) ∨ (finRotate n i = j ∧ s = 1 ∧ t = 0) ∨
      (finRotate n j = i ∧ t = 1 ∧ s = 0) := by
  rcases clock_unique e with eq|⟨h₁,h₀⟩|⟨h₁,h₀⟩
  · rw [mark_eq,mark_mul] at eq
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact .inr (.inl (adj h eq))
    · obtain rfl := Fin.ext h
      exact .inl ⟨rfl,Subtype.ext (add_left_cancel eq)⟩
    · exact .inr (.inr (adj h eq.symm))
  · exact .inr (.inl (end_unique h₁ h₀))
  · exact .inr (.inr (end_unique h₁ h₀))

theorem arc_onto (hn : 3 ≤ n) (z : S) :
    ∃ (i : Fin n) (s : I), clock (mark i s) = z := by
  obtain ⟨t,rfl⟩ := clock_onto z
  by_cases ht : t = 1
  · let i : Fin n := ⟨0,by omega⟩
    have e : mark i 0 = 0 := by simp [mark_eq,i]
    exact ⟨i,0,by rw [e,ht,clock_join]⟩
  have pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let r := (t : ℝ) * n
  have nn : 0 ≤ r := mul_nonneg t.property.1 pos.le
  have small : r < n := mul_lt_of_lt_one_left pos (unitInterval.lt_one_iff_ne_one.mpr ht)
  let i : Fin n := ⟨⌊r⌋₊,(Nat.floor_lt nn).mpr small⟩
  let s : I := ⟨r - ⌊r⌋₊,sub_nonneg.mpr (Nat.floor_le nn),
    by linarith [Nat.lt_floor_add_one r]⟩
  refine ⟨i,s,congrArg clock ((mark_eq _ _ _).mpr ?_)⟩
  exact add_sub_cancel _ _

/-- Subdivide the rim by at least three equally spaced parameter segments. -/
def uniform (hn : 3 ≤ n) : RimGrid n where
  next := finRotate n
  apart i h := by have := rotate i; omega
  apart2 i h := by have := rotate i; have := rotate (finRotate n i); omega
  arc i := clock.comp (mark i)
  joins := join
  onto := arc_onto hn
  unique := arc_unique

theorem mark_close (i : Fin n) (s t : I) {δ : ℝ} (h : 1 < (n : ℝ) * δ) :
    dist (mark i s) (mark i t) < δ := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  rw [Subtype.dist_eq,Real.dist_eq,abs_lt]
  constructor <;> apply (mul_lt_mul_iff_left₀ pos).mp <;>
    linarith [mark_mul i s,mark_mul i t,s.property.1,s.property.2,t.property.1,t.property.2]

end WhiteheadDirect.RimGrid
