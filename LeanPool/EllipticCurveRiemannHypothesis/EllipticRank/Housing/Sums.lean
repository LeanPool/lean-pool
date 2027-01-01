/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.Ratio
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Identities for finite sums -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing

namespace FS

variable {ι κ : Type*} [Finite ι] [Finite κ]

open scoped Classical in
theorem const (r : ℝ) : ∑ᶠ _ : ι, r = Nat.card ι * r := by
  cases nonempty_fintype ι
  simp [finsum_eq_sum_of_fintype,Nat.card_eq_fintype_card]

open scoped Classical in
theorem prod (f : ι × κ → ℝ) : ∑ᶠ i, f i = ∑ᶠ i, ∑ᶠ j, f (i,j) := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  simp [finsum_eq_sum_of_fintype,Fintype.sum_prod_type]

open scoped Classical in
theorem sigma {J : ι → Type*} [∀ i, Finite (J i)]
    (f : Sigma J → ℝ) : ∑ᶠ i, f i = ∑ᶠ i, ∑ᶠ j, f ⟨i,j⟩ := by
  cases nonempty_fintype ι
  let (i : ι) := Fintype.ofFinite (J i)
  simp [finsum_eq_sum_of_fintype,Fintype.sum_sigma]

open scoped Classical in
theorem comm (f : ι → κ → ℝ) : ∑ᶠ i, ∑ᶠ j, f i j = ∑ᶠ j, ∑ᶠ i, f i j := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  simp only [finsum_eq_sum_of_fintype]
  exact Finset.sum_comm

variable {f g : ι → ℝ}

open scoped Classical in
theorem le (h : ∀ i, f i ≤ g i) : ∑ᶠ i, f i ≤ ∑ᶠ i, g i := by
  cases nonempty_fintype ι
  simp only [finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun i _ => h i

open scoped Classical in
theorem nonneg (h : ∀ i, 0 ≤ f i) : 0 ≤ ∑ᶠ i, f i := by simpa using le h

open scoped Classical in
theorem single_le (h : ∀ i, 0 ≤ f i) (i : ι) : f i ≤ ∑ᶠ i, f i := by
  cases nonempty_fintype ι
  rw [finsum_eq_sum_of_fintype]
  exact Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)

end FS

variable {ι : Type*} [Finite ι] {f g : ι → ℝ} {a : ℝ}

open scoped Classical in
theorem Up.fsum (h : ∀ i, Up a (f i) (g i)) :
    Up a (∑ᶠ i, f i) (∑ᶠ i, g i) := by
  cases nonempty_fintype ι
  simp only [finsum_eq_sum_of_fintype]
  exact Up.sum (fun i _ => h i)

open scoped Classical in
theorem Close.fsum (h : ∀ i, Close a (f i) (g i)) :
    Close a (∑ᶠ i, f i) (∑ᶠ i, g i) :=
  ⟨Up.fsum fun i => (h i).up, Up.fsum fun i => (h i).down⟩

end OAI.NumberTheory.EllipticRank.Housing
