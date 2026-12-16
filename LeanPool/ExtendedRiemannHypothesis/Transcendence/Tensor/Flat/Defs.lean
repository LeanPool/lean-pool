/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.SensorTwo.FlatSpec
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Ordinary flat prices for arithmetic transfer in EP

These definitions are for Paper 3 ("EP", e and π) transfer results,
also Paper 4's specialized transfer. For ordinary flat prices we use
`SensorTwo.FlatTest` (also applicable in Paper 1). As we'll detail
separately, these are exactly ordinary flat prices: the direct sum convention
with common formats is harmless by zero-padding; the axioms force all normalizations.
`FTP` is an upper bound on price, i.e., the supremum of log prices.
We use it at nonempty finite layouts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

open scoped Classical in
/-- Uniform bound on the flat test evaluations of the given tensor. -/
def FTP {X : Type} (L : Layout Plane X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∀ v : SensorTwo.FlatTest, v.ρ L T ≤ (2 : ℝ) ^ p

open scoped Classical in
/-- Gaussian mean width in the normalization of EP. -/
def width (S : Finset Plane) : ℝ :=
  if h : S.Nonempty then Real.sqrt (2 * Real.pi) *
    (∫ g, S.sup' h (fun x => ⟪g, x⟫) ∂stdGaussian Plane)
  else 0

open scoped Classical in
/-- One shared label, nonempty finite support, size ≥ 2 as in EP. -/
structure Label where
  /-- Finite set of sites sharing the label. -/
  S : Finset Plane
  nonempty : S.Nonempty
  /-- Cardinality of the alphabet at those sites. -/
  size : ℕ
  two : 2 ≤ size

namespace Label

variable (l : Label)

open scoped Classical in
instance : NeZero l.size := ⟨(lt_of_lt_of_le (by decide) l.two).ne'⟩

open scoped Classical in
/-- Assignments of alphabet indices to the sites in the label. -/
abbrev Index := ↥l.S → Fin l.size

open scoped Classical in
/-- Layout in which the label is shared by all its sites. -/
def layout : Layout Plane l.Index :=
  Layout.shared Subtype.val _

open scoped Classical in
/-- Integer indicator tensor equating the alphabet indices at all sites. -/
def tensor : l.Index → ℤ :=
  shared _ _ _

open scoped Classical in
/-- Width cost of sharing the alphabet across the sites. -/
def cost : ℝ :=
  width l.S * Real.logb 2 l.size

end Label

open scoped Classical in
/-- Product of finitely many shared labels (possibly overlapping).
E.g., use `t.Y` for the entries; `t.cost` for price (justified separately).
Open `Classical` for `Fintype t.Index` as needed. -/
structure Target where
  /-- Number of labels in the product. -/
  n : ℕ
  /-- Label assigned to each product position. -/
  label : Fin n → Label

namespace Target

variable (t : Target)

open scoped Classical in
/-- Product type of the individual label indices. -/
abbrev Index := ∀ i, (t.label i).Index

open scoped Classical in
/-- Product layout for the sequence of labels. -/
def layout : Layout Plane t.Index :=
  Layout.pi fun i => (t.label i).layout

open scoped Classical in
/-- Product of the integer equality tensors for the labels. -/
def Y : t.Index → ℤ :=
  tpi fun i => (t.label i).tensor

open scoped Classical in
/-- Total width cost of all labels. -/
def cost : ℝ := ∑ i, (t.label i).cost

open scoped Classical in
/-- Union of the sites used by the labels. -/
def support : Finset Plane :=
  Finset.univ.biUnion (fun i => (t.label i).S)

end Target

open scoped Classical in
lemma Target.Y_entry (t : Target) (x : t.Index) : t.Y x = 0 ∨ t.Y x = 1 := by
  unfold Target.Y tpi
  by_cases h : ∃ i, (t.label i).tensor (x i) = 0
  · obtain ⟨i, hi⟩ := h
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  refine Or.inr (Finset.prod_eq_one fun i _ => ?_)
  have hi : (t.label i).tensor (x i) ≠ 0 := fun he => h ⟨i, he⟩
  unfold Label.tensor shared at *
  dsimp only
  split at hi
  · exact ite_eq_left ‹_›
  · exact (hi rfl).elim

open scoped Classical in
lemma FTP.mono {X : Type} {L : Layout Plane X} {T : X → ℂ} {p q : ℝ}
    (h : FTP L T p) (hp : p ≤ q) : FTP L T q :=
  fun v => (h v).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp)

end OAI.NumberTheory.Transcendence.Tensor.Flat
