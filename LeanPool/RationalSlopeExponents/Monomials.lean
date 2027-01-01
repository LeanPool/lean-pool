/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.EvalArithmetic
public import LeanPool.RationalSlopeExponents.Total

/-! The coefficient convention for multivariate polynomials.
No condition on algebraic relations among the evaluation points is needed. -/

@[expose] public section

open Finset
noncomputable section
namespace Slopes.Projections

/-- Multi-indices of length k and total degree at most d, represented by lists. -/
noncomputable def indices : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | k + 1, d => (range (d + 1)).biUnion fun i ↦ (indices k (d - i)).image (List.cons i)

theorem mem_indices {k d : ℕ} {a : List ℕ} :
    a ∈ indices k d ↔ a.length = k ∧ a.sum ≤ d := by
  induction k generalizing d a with
  | zero => cases a <;> simp [indices]
  | succ k ih =>
    cases a with
    | nil => simp [indices]
    | cons i a =>
      simp only [indices, mem_biUnion, mem_range, mem_image, List.cons.injEq,
        List.length_cons, List.sum_cons, Nat.succ.injEq]
      constructor
      · rintro ⟨j, hj, t, ht, rfl, rfl⟩
        obtain ⟨h₁, h₂⟩ := ih.mp ht
        exact ⟨h₁, by omega⟩
      · rintro ⟨ha, hs⟩
        exact ⟨i, by omega, a, ih.mpr ⟨ha, by omega⟩, rfl, rfl⟩

/-- The value of a multivariate monomial at the list R of rational inputs. -/
def monoValue (R : List ℚ) (a : List ℕ) : ℚ := (List.zipWith (· ^ ·) R a).prod

/-- Evaluate an integer-coefficient polynomial of bounded total degree at R. -/
def evaluate (R : List ℚ) (d : ℕ) (c : List ℕ → ℤ) : ℚ :=
  ∑ a ∈ indices R.length d, monoValue R a * (c a : ℚ)

/-- Representation of x by a polynomial of degree at most d and coefficient bound 2^h. -/
def Represents (R : List ℚ) (d h : ℕ) (x : ℚ) : Prop :=
  ∃ c : List ℕ → ℤ, (∀ a ∈ indices R.length d, |c a| ≤ 2 ^ h) ∧ evaluate R d c = x

lemma expand (r : ℚ) (R : List ℚ) (d : ℕ) (c : List ℕ → ℤ) :
    evaluate (r :: R) d c =
    ∑ i ∈ range (d + 1), r ^ i * evaluate R (d - i) (fun a ↦ c (i :: a)) := by
  have hp : (↑(range (d + 1)) : Set ℕ).PairwiseDisjoint
      (fun i ↦ (indices R.length (d - i)).image (List.cons i)) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨b, _, rfl⟩ := mem_image.mp ha
    obtain ⟨b', _, he⟩ := mem_image.mp hb
    exact hij (List.cons.inj he).1.symm
  simp only [evaluate, List.length_cons, indices, sum_biUnion hp]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_image (fun _ _ _ _ e ↦ (List.cons.inj e).2), mul_sum]
  exact sum_congr rfl (fun a _ ↦ by simp [monoValue, List.zipWith, mul_assoc])

theorem eval_iff {R : List ℚ} {d h : ℕ} {x : ℚ} :
    Eval R d h x ↔ Represents R d h x := by
  induction R generalizing d x with
  | nil =>
    rw [Eval]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨fun _ ↦ a, fun _ _ ↦ ha, by simp [evaluate, indices, monoValue]⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c [], hc [] (by simp [indices]), by simp [evaluate, indices, monoValue]⟩
  | cons r R ih =>
    rw [Eval]
    constructor
    · rintro ⟨t, y, ht, hy, rfl⟩
      let z (i : ℕ) := if i < t then y i else 0
      have hz (i : ℕ) : Represents R (d - i) h (z i) := by
        apply ih.mp
        unfold z
        split
        · exact hy i (by assumption)
        · exact Interpolation.zero_eval ..
      choose g hg eq using hz
      let c : List ℕ → ℤ
        | [] => 0
        | i :: a => g i a
      refine ⟨c, ?_, ?_⟩
      · rintro (_|⟨i, a⟩) ha
        · simp [indices] at ha
        obtain ⟨h₁, h₂⟩ := mem_indices.mp ha
        simp only [List.length_cons, List.sum_cons] at h₁ h₂
        exact hg i a (mem_indices.mpr ⟨by omega, by omega⟩)
      · rw [expand,
        ← sum_subset (range_mono ht) (f := fun i ↦ r ^ i * evaluate R (d - i) (fun a ↦ c (i :: a)))]
        · refine sum_congr rfl fun i hi ↦ ?_
          change r ^ i * evaluate R (d - i) (g i) = _
          rw [eq]
          simp [z, mem_range.mp hi]
        · intro i _ hn
          change r ^ i * evaluate R (d - i) (g i) = 0
          rw [eq]
          simp [z, mt mem_range.mpr hn]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨d + 1, fun i ↦ evaluate R (d - i) (fun a ↦ c (i :: a)), le_rfl, ?_,
        (expand r R d c).symm⟩
      intro i hi
      refine ih.mpr ⟨fun a ↦ c (i :: a), ?_, rfl⟩
      intro a ha
      obtain ⟨h₁, h₂⟩ := mem_indices.mp ha
      exact hc _ (mem_indices.mpr (by simp only [List.length_cons, List.sum_cons]; omega))

/-- An output represented as a ratio of two degree- and height-bounded polynomial values. -/
def QuotientAt (R : List ℚ) (s : ℚ) (d : ℕ) : Prop :=
  ∃ x y, Represents R d d x ∧ Represents R d d y ∧ y ≠ 0 ∧ s = x / y

theorem quotient_iff {R : List ℚ} {s : ℚ} {d : ℕ} :
    QuotientAt R s d ↔ Ratio R s d := by
  simp only [QuotientAt, Ratio, eval_iff]

/-- The least positive degree and coefficient-height bound admitting a rational representation. -/
def LeastComplexity (R : List ℚ) (s : ℚ) (D : ℕ) : Prop :=
  IsLeast {d : ℕ | 0 < d ∧ QuotientAt R s d} D

theorem least_iff {R : List ℚ} {s : ℚ} {D : ℕ} :
    LeastComplexity R s D ↔ Total.PositiveComplexity R s D := by
  constructor
  · rintro ⟨⟨hp, hc⟩, hm⟩
    exact ⟨hp, quotient_iff.mp hc, fun d hd hlt hr ↦
      (not_le.mpr hlt) (hm (show d ∈ _ from ⟨hd, quotient_iff.mpr hr⟩))⟩
  · rintro ⟨hp, hc, hm⟩
    exact ⟨⟨hp, quotient_iff.mpr hc⟩, fun d hd ↦
      le_of_not_gt (fun h ↦ hm d hd.1 h (quotient_iff.mp hd.2))⟩

theorem least_exists (R : List ℚ) (s : ℚ) : ∃ D, LeastComplexity R s D := by
  exact (Total.complexity_exists R s).imp (fun _ h ↦ least_iff.mpr h)

end Slopes.Projections
