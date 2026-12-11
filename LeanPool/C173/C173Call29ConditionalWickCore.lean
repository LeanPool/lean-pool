/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call17WickSlots
public import Mathlib.Topology.Algebra.Monoid

/-! # Translation-polynomial and centered-probe bridges for conditional Wick

These lemmas are deterministic. They leave the Gaussian exponential tilt and
differentiation of actual expectations as the explicit analytic interfaces. -/

@[expose] public section
namespace C173.Call29

open C173.Call17 (chooseOne)
open Lean.Grind

variable {L A : Type} [Lean.Grind.CommRing A]

/-- Ordered occurrence product; repeated labels remain separate factors. -/
def occurrenceProduct (x : L → A) : List L → A
  | [] => 1
  | a :: as => x a * occurrenceProduct x as

/-- Concatenate occurrence blocks by multiplying their products. -/
theorem occurrenceProduct_append (x : L → A) (xs ys : List L) :
    occurrenceProduct x (xs ++ ys) = occurrenceProduct x xs * occurrenceProduct x ys := by
  induction xs with
  | nil => simp only [List.nil_append, occurrenceProduct]; grind
  | cons i xs ih => simp only [List.cons_append, occurrenceProduct, ih]; grind

/-- Relabel the occurrences by composing the factors with the label map. -/
theorem occurrenceProduct_map {J : Type} (x : J → A) (f : L → J) (xs : List L) :
    occurrenceProduct x (xs.map f) = occurrenceProduct (fun i ↦ x (f i)) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons, occurrenceProduct, ih]

/-- An occurrence product of continuous factors is continuous. -/
theorem continuous_occurrenceProduct {X : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [ContinuousMul A] {x : L → X → A} (hx : ∀ i, Continuous (x i)) (xs : List L) :
    Continuous (fun y ↦ occurrenceProduct (fun i ↦ x i y) xs) := by
  induction xs with
  | nil => exact continuous_const
  | cons i xs ih => exact (hx i).mul ih

/-- Recursive Taylor coefficient of first order in a common shift variable. -/
def shiftLinear (x c : L → A) : List L → A
  | [] => 0
  | a :: as => c a * occurrenceProduct x as + x a * shiftLinear x c as

/-- The exact quadratic-and-higher remainder after Taylor expansion of the
occurrence product in a common scalar shift variable. -/
def shiftRemainder (x c : L → A) (t : A) : List L → A
  | [] => 0
  | a :: as => c a * shiftLinear x c as +
      (x a + t*c a)*shiftRemainder x c t as

/-- Exact finite first-order Taylor decomposition, over any commutative
ring, with no smoothness assumptions and no division by the shift. -/
theorem translation_product_exact (x c : L → A) (t : A) (xs : List L) :
    occurrenceProduct (fun a => x a+t*c a) xs =
      occurrenceProduct x xs + t*shiftLinear x c xs + t^2*shiftRemainder x c t xs := by
  induction xs with
  | nil => simp only [occurrenceProduct,shiftLinear,shiftRemainder]; grind
  | cons a as ih => simp only [occurrenceProduct,shiftLinear,shiftRemainder,ih]; grind

private theorem sum_occurrence_mul (s : List A) (x : A) :
    (s.map (fun a => x*a)).sum = x*s.sum := by
  induction s with
  | nil => simp only [List.map_nil,List.sum_nil]; grind
  | cons a as ih => simp only [List.map_cons,List.sum_cons,ih]; grind

/-- The shift coefficient is exactly the call-17 single-deletion sum.
Equal output pairs occur with their correct multiplicity. -/
theorem shift_linear_chooseOne (x c : L → A) (xs : List L) :
    shiftLinear x c xs = ((chooseOne xs).map
      (fun p => c p.1 * occurrenceProduct x p.2)).sum := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [shiftLinear,chooseOne,List.map_cons,List.sum_cons,List.map_map,
      Function.comp_def,occurrenceProduct]
    rw [ih]
    have hh : (fun p : L × List L => c p.1*(x a*occurrenceProduct x p.2)) =
        fun p => x a*(c p.1*occurrenceProduct x p.2) := by
      funext p
      grind
    rw [hh]
    have hsum := sum_occurrence_mul
      ((chooseOne as).map (fun p => c p.1 * occurrenceProduct x p.2)) (x a)
    simp only [List.map_map,Function.comp_def] at hsum
    rw [hsum]

/-- Removing the internal pairing of two copies of one centered probe
leaves exactly two distinct choices of observation occurrences. This is
the recurrence for the centered-square factors in the two-bump test. -/
theorem centered_probe_square (mu : L → A) (cov : L → L → A) (M : List L → A)
    (hrec : ∀ a as, M (a :: as) = mu a * M as +
      ((chooseOne as).map (fun p => cov a p.1 * M p.2)).sum)
    (probe : L) (hmu : mu probe = 0) (xs : List L) :
    M (probe :: probe :: xs) - cov probe probe * M xs =
      ((chooseOne xs).map (fun p => cov probe p.1 *
        ((chooseOne p.2).map (fun q => cov probe q.1 * M q.2)).sum)).sum := by
  have hp (ys : List L) :
      M (probe :: ys) = ((chooseOne ys).map
        (fun p => cov probe p.1 * M p.2)).sum := by
    rw [hrec,hmu]
    grind
  rw [hp (probe :: xs)]
  simp only [chooseOne,List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
  simp only [hp]
  grind

/-- Choices from two successive blocks either delete an occurrence
in the first block or delete one in the second. -/
theorem chooseOne_append (xs ys : List L) :
    chooseOne (xs ++ ys) =
      ((chooseOne xs).map (fun p => (p.1,p.2 ++ ys))) ++
      ((chooseOne ys).map (fun p => (p.1,xs ++ p.2))) := by
  induction xs with
  | nil => simp [chooseOne]
  | cons a as ih =>
    simp [chooseOne,ih,List.map_append,List.map_map,Function.comp_def]

private theorem chooseOne_label_mem (xs : List L) (p : L × List L) (h : p ∈ chooseOne xs) :
    p.1 ∈ xs := by
  induction xs generalizing p with
  | nil => simp [chooseOne] at h
  | cons a as ih =>
    simp only [chooseOne,List.mem_cons,List.mem_map] at h
    rcases h with he | ⟨q,hq,e⟩
    · subst p
      simp
    · subst p
      exact List.mem_cons.mpr (.inr (ih q hq))

private theorem mapped_sum_zero {B : Type} (f : B → A) (xs : List B)
    (h : ∀ b ∈ xs, f b = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons,h a (by simp),ih (fun b hb => h b (by simp [hb]))]
    grind

private theorem sum_append_ring (xs ys : List A) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp only [List.nil_append,List.sum_nil]; grind
  | cons a xs ih => simp only [List.cons_append,List.sum_cons,ih]; grind

/-- A centered probe orthogonal to all remaining probes must match an
observation occurrence. Iterating gives the four-bump injection rule. -/
theorem orthogonal_first_probe_choices (mu : L → A) (cov : L → L → A) (M : List L → A)
    (hrec : ∀ a as, M (a :: as) = mu a * M as +
      ((chooseOne as).map (fun p => cov a p.1 * M p.2)).sum)
    (probe : L) (otherProbes xs : List L) (hmu : mu probe = 0)
    (horth : ∀ u ∈ otherProbes, cov probe u = 0) :
    M (probe :: (otherProbes ++ xs)) =
      ((chooseOne xs).map (fun p => cov probe p.1 * M (otherProbes ++ p.2))).sum := by
  rw [hrec,hmu,chooseOne_append]
  simp only [List.map_append,List.map_map,Function.comp_def]
  have hz : ((chooseOne otherProbes).map
      (fun p => cov probe p.1 * M (p.2 ++ xs))).sum = 0 := by
    apply mapped_sum_zero
    intro p hp
    rw [horth p.1 (chooseOne_label_mem otherProbes p hp)]
    grind
  rw [sum_append_ring,hz]
  grind

end C173.Call29
