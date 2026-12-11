/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call41SiteBoxes
public import LeanPool.C173.C173Call29ConditionalWickCore

/-! The actual ordered power of the quartic sum is exactly the literal
site/occurrence enumeration consumed by native static Wick. -/

@[expose] public section
namespace C173.StaticEq30

open Call05 (verts)
open Call29 (occurrenceProduct)
open Call35 (quarticCenters nativeSites selectedCov staticWickNative sumRows)
open Call41 (boxes consSite)
open Lean.Grind

variable {R : Type} [CommRing R]

/-- Unscaled physical sum of fourth powers in the exact frozen 16 sites. -/
def quarticSiteSum (x : Nat → R) : R :=
  sumRows (fun i ↦ (x i)^4) verts

private theorem occurrenceProduct_append {L : Type} (x : L → R) (xs ys : List L) :
    occurrenceProduct x (xs ++ ys) = occurrenceProduct x xs * occurrenceProduct x ys := by
  induction xs with
  | nil => simp only [List.nil_append, occurrenceProduct]; grind
  | cons a as ih => simp only [List.cons_append, occurrenceProduct, ih]; grind

private theorem occurrenceProduct_map {L J : Type} (x : J → R) (f : L → J) (xs : List L) :
    occurrenceProduct x (xs.map f) = occurrenceProduct (fun i ↦ x (f i)) xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, occurrenceProduct, ih]

private theorem occurrenceProduct_replicate {L : Type} (x : L → R) (i : L) (n : Nat) :
    occurrenceProduct x (List.replicate n i) = (x i)^n := by
  induction n with
  | zero => simp only [List.replicate_zero, occurrenceProduct]; grind
  | succ n ih => simp only [List.replicate_succ, occurrenceProduct, ih]; grind

private theorem quarticCenters_succ (n : Nat) :
    quarticCenters (n+1) = List.replicate 4 0 ++ (quarticCenters n).map Fin.succ := by
  simp only [quarticCenters, List.finRange_succ, List.flatMap_cons, List.flatMap_map,
    List.map_flatMap, List.map_replicate]

private theorem sumRows_mul (v : A → R) (xs : List A) (c : R) :
    sumRows (fun i ↦ c * v i) xs = c * sumRows v xs := by
  induction xs with
  | nil => simp only [sumRows, List.map_nil, List.sum_nil]; grind
  | cons a as ih =>
    change c * v a + sumRows (fun i ↦ c * v i) as = c * (v a + sumRows v as)
    rw [ih]
    grind

private theorem sumRows_mul_right (v : A → R) (xs : List A) (c : R) :
    sumRows (fun i ↦ v i * c) xs = sumRows v xs * c := by
  rw [CommSemiring.mul_comm]
  have h : (fun i ↦ v i * c) = (fun i ↦ c * v i) :=
    funext fun i ↦ CommSemiring.mul_comm _ _
  rw [h, sumRows_mul]

private theorem sumRows_append (v : A → R) (xs ys : List A) :
    sumRows v (xs ++ ys) = sumRows v xs + sumRows v ys := by
  induction xs with
  | nil => simp only [sumRows, List.nil_append, List.map_nil, List.sum_nil]; grind
  | cons a as ih =>
    change v a + sumRows v (as ++ ys) = (v a + sumRows v as) + sumRows v ys
    rw [ih]
    grind

private theorem sumRows_flatMap (v : A → R) (xs : List B) (f : B → List A) :
    sumRows v (xs.flatMap f) = sumRows (fun y ↦ sumRows v (f y)) xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons, sumRows_append, ih]
    rfl

/-- Exact occurrence expansion of every power of the physical quartic site
sum. This works for the original ordered independent site choices, so it
does not divide by any multiplicity from repeated site or center labels. -/
theorem quarticSiteSum_power_eq_occurrences (x : Nat → R) (n : Nat) :
    (quarticSiteSum x)^n = sumRows
      (fun f ↦ occurrenceProduct (fun i ↦ x (f i)) (quarticCenters n)) (nativeSites n) := by
  induction n with
  | zero =>
    rw [Call41.nativeSites_eq_boxes]
    change (quarticSiteSum x)^0 = 1 + 0
    grind
  | succ n ih =>
    rw [Call41.nativeSites_eq_boxes] at ih ⊢
    rw [boxes, sumRows_flatMap]
    have h (j : Nat) :
        sumRows (fun f ↦ occurrenceProduct (fun i ↦ x (f i)) (quarticCenters (n+1)))
          ((boxes n (fun _ ↦ verts)).map (consSite j)) =
            (x j)^4 * (quarticSiteSum x)^n := by
      simp only [sumRows, List.map_map, Function.comp_def, quarticCenters_succ,
        occurrenceProduct_append, occurrenceProduct_map, occurrenceProduct_replicate]
      change sumRows (fun f : Fin n → Nat ↦ (x j)^4 *
        occurrenceProduct (fun i ↦ x (f i)) (quarticCenters n)) _ = _
      rw [sumRows_mul, ← ih]
    have he : (fun j ↦ sumRows (fun f ↦ occurrenceProduct
        (fun i ↦ x (f i)) (quarticCenters (n+1)))
        ((boxes n (fun _ ↦ verts)).map (consSite j))) =
      (fun j ↦ (x j)^4 * (quarticSiteSum x)^n) := funext h
    rw [he, sumRows_mul_right]
    change (quarticSiteSum x)^(n+1) = quarticSiteSum x * (quarticSiteSum x)^n
    grind

/-- Compare one given literal conditional moment per assignment with the
exact frozen covariance selection. This is the finite graph-independent
contraction around the native integral; the donor proves its premise. -/
theorem sum_occurrence_moments_eq_staticWickNative (adj : Nat → Nat → Bool)
    (n : Nat) (m u b c : R) (moment : (Fin n → Nat) → R)
    (h : ∀ f ∈ nativeSites n, moment f =
      Call17.wickFuel (fun _ ↦ m) (fun i j ↦ selectedCov adj f u b c .identity i j +
        selectedCov adj f u b c .adjacency i j + selectedCov adj f u b c .free i j)
        (quarticCenters n).length (quarticCenters n)) :
    sumRows moment (nativeSites n) = staticWickNative adj n m u b c := by
  exact congrArg List.sum (List.map_congr_left h)

/-- Every actual native assignment takes its values in the 16-site table. -/
theorem native_site_mem {n : Nat} {f : Fin n → Nat} (hf : f ∈ nativeSites n) (i : Fin n) :
    f i < 16 := by
  rw [Call41.nativeSites_eq_boxes, Call41.mem_boxes] at hf
  exact List.mem_range.1 (hf i)

end C173.StaticEq30
