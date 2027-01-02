/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Ukulele.Carry

/-! # Digesting matrices with bounded row height -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Uke

open Real VF.Forge Module
variable {I K : Type} [Field K] [NumberField K] [Fintype I]
open scoped Classical in
local notation "M" => Matrix I I K

open scoped Classical in
/-- The height bound built from the logarithms of `card I`, the degree of `K`, `k.cost` and `r`,
plus `2`. -/
def rate (I : Type) (k : Kit K) (r : ℕ) :=
  log (Nat.card I) + (log (finrank ℚ K) + k.cost + log r) + 2

open scoped Classical in
/-- Short representative: near the infimum of height on the congruence
class, can't save much by reducing modulo the radix then applying S instead
of radix. -/
theorem digest_for [Nonempty I] (k : Kit K) {r : ℕ} (p : 0 < r) (l : 4 ≤ log r)
    {S : M} (s : Integral S) (f : rowHt S ≤ 0) {A : M} (a : Integral A) :
    ∃ T : M, Carries (spring r S) A T ∧ Integral T ∧ rowHt T ≤ rate I k r := by
  let H := { h | ∃ T : M, Carries (spring r S) A T ∧ Integral T ∧ rowHt T = h }
  have ne : H.Nonempty := ⟨_,A,by rfl,a,rfl⟩
  have bb : BddBelow H := ⟨0,fun _ ⟨T,_,_,e⟩ => (rowHt_nonneg T).trans e.le⟩
  obtain ⟨_,⟨T,d,t,rfl⟩,b⟩ := exists_lt_of_csInf_lt ne (show sInf H < sInf H+1 by simp)
  refine ⟨T,d,t,?_⟩
  obtain ⟨U,V,e,u,v,x,y⟩ := Lump.lump k r p T t
  have e' : T - (U + S * V) = spring r S * V := by
    rw [spring,e,sub_mul,smul_mul_assoc,one_mul]; abel
  have m : sInf H ≤ rowHt (U + S*V) :=
    csInf_le bb ⟨_,d.trans ⟨_,v,e'⟩, u.add (s.mul v),rfl⟩
  have m₁ := rowHt_add U (S*V)
  have m₂ := rowHt_mul S V
  have m₃ := rowHt_nonneg U
  unfold rate
  grind

open scoped Classical in
/-- A chosen integral matrix `T` carried to `A` by `spring r S` with row height at most `rate I k
r`. -/
def digest (k : Kit K) (r : ℕ) (S A : M) : M :=
  Classical.epsilon fun T =>
    Carries (spring r S) A T ∧ Integral T ∧ rowHt T ≤ rate I k r

open scoped Classical in
theorem digest_spec [Nonempty I] (k : Kit K) {r : ℕ} (p : 0 < r) (l : 4 ≤ log r)
    {S : M} (s : Integral S) (f : rowHt S ≤ 0) {A : M} (a : Integral A) :
    Carries (spring r S) A (digest k r S A) ∧ Integral (digest k r S A) ∧
      rowHt (digest k r S A) ≤ rate I k r :=
  Classical.epsilon_spec (digest_for k p l s f a)

open scoped Classical in
/-- Fresh choice respecting support. -/
theorem digest_along [Nonempty I] (k : Kit K) {r : ℕ} (p : 0 < r) (l : 4 ≤ log r)
    {S : M} (s : Integral S) (f : rowHt S ≤ 0) {A : M} (a : Integral A)
    (e : I → I → Prop) (stable : ∀ i t j, S i t ≠ 0 → (e i j ↔ e t j))
    (support : ∀ i j, ¬e i j → A i j = 0) :
    ∃ T : M, Carries (spring r S) A T ∧ Integral T ∧ rowHt T ≤ rate I k r ∧
      ∀ i j, ¬e i j → T i j = 0 := by
  obtain ⟨T,⟨C,c,h⟩,t,u⟩ := digest_for k p l s f a
  let crop (X : M) := Matrix.of fun i j => if e i j then X i j else 0
  have ok {X} (x : Integral X) : Integral (crop X) := by
    intro i j
    simp only [crop,Matrix.of_apply]; split
    · exact x i j
    · exact isIntegral_zero
  refine ⟨crop T,⟨crop C,ok c,?_⟩,ok t,le_trans ?_ u,fun i j h => by simp [crop,h]⟩
  · ext i j
    calc
      _ = crop (A - T) i j := by
        by_cases g : e i j
        · simp [crop,g]
        · simp [crop,g,support i j g]
      _ = _ := by
        rw [h]
        simp only [Matrix.mul_apply,crop,Matrix.of_apply,Finset.ite_sum_zero]
        refine Finset.sum_congr rfl fun t _ => ?_
        rcases eq_or_ne i t with rfl|ne
        · split <;> simp
        rcases eq_or_ne (S i t) 0 with h|h
        · simp [spring,h,ne]
        rw [stable _ _ _ h]
        split <;> simp
  · refine rowHt_le.mpr ⟨rowHt_nonneg _,fun i j =>
      le_trans (Finset.sum_le_sum ?_) (le_rowHt T i j)⟩
    intro t _
    simp only [crop,Matrix.of_apply]
    split <;> simp

end OAI.NumberTheory.RankCircuits.Square.Uke
