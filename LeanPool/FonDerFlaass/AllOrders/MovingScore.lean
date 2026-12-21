/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.MinBoundary
public import LeanPool.FonDerFlaass.MultipleOfThree.CoordRound

/-!
# Integer interpolation for the core score

Make d copies of every vertex. In the first k layers reassign the label of
y to x. A side is the preimage of a set of labels. For any arc or adjacency
indicator the mixed second difference vanishes, because x and y have no
edge between them. Thus the normalized score is affine in k.
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section
namespace FonDerFlaassV2

variable {V : Type} {x y : V} {k d : ℕ}

open scoped Classical in
/-- Side defined by its labels in the copied endpoint. -/
def copiedSet (S : Finset V) (x y : V) (A : Finset V) :=
  S.filter (fun v => coordCopy x y v ∈ A)

open scoped Classical in
/-- Side defined by its labels at the intermediate step. -/
def movingSet (S : Finset V) (x y : V) (k d : ℕ) (A : Finset V) :=
  (S ×ˢ range d).filter (fun z => movingLabel x y k z ∈ A)

open scoped Classical in
theorem moving_sum (S : Finset V) (x y : V) (hk : k ≤ d) (f : V → ℤ) :
    (∑ z ∈ S ×ˢ range d, f (movingLabel x y k z)) =
      segment k d (∑ u ∈ S, f u) (∑ u ∈ S, f (coordCopy x y u)) := by
  have hsub : range k ⊆ range d := range_mono hk
  rw [sum_product, sum_comm, ← sum_sdiff hsub]
  have h1 : (∑ i ∈ range d \ range k, ∑ u ∈ S, f (movingLabel x y k (u, i))) =
      ∑ _i ∈ range d \ range k, ∑ u ∈ S, f u := by
    refine sum_congr rfl fun i hi => ?_
    have h : ¬ i < k := by simpa using (mem_sdiff.mp hi).2
    simp [movingLabel, h]
  have h2 : (∑ i ∈ range k, ∑ u ∈ S, f (movingLabel x y k (u, i))) =
      ∑ _i ∈ range k, ∑ u ∈ S, f (coordCopy x y u) := by
    refine sum_congr rfl fun i hi => ?_
    simp [movingLabel, mem_range.mp hi]
  rw [h1, h2, sum_const, sum_const, card_sdiff_of_subset hsub, card_range, card_range]
  simp [segment, Nat.cast_sub hk]

open scoped Classical in
private theorem moving_sum2 (S : Finset V) (hk : k ≤ d) (f : V → V → ℤ)
    (hxy : f x x + f y y = f x y + f y x) :
    (∑ u ∈ S ×ˢ range d, ∑ v ∈ S ×ˢ range d,
      f (movingLabel x y k u) (movingLabel x y k v)) =
      (d : ℤ) * segment k d (∑ u ∈ S, ∑ v ∈ S, f u v)
        (∑ u ∈ S, ∑ v ∈ S, f (coordCopy x y u) (coordCopy x y v)) := by
  let g := coordCopy x y
  have hmix : (∑ u ∈ S, ∑ v ∈ S, f (g u) (g v)) + (∑ u ∈ S, ∑ v ∈ S, f u v) =
      (∑ u ∈ S, ∑ v ∈ S, f (g u) v) + (∑ u ∈ S, ∑ v ∈ S, f u (g v)) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases hu : u = y <;> by_cases hv : v = y <;> simp [g, coordCopy, hu, hv, hxy, add_comm]
  let F (u : V) := segment k d (∑ v ∈ S, f u v) (∑ v ∈ S, f u (g v))
  have hrow (u : V × ℕ) : (∑ v ∈ S ×ˢ range d,
      f (movingLabel x y k u) (movingLabel x y k v)) = F (movingLabel x y k u) :=
    moving_sum S x y hk (f (movingLabel x y k u))
  simp_rw [hrow]
  rw [moving_sum S x y hk F]
  have ht := congrArg (fun z : ℤ => ((d : ℤ) - k) * k * z) hmix
  simp only [F, g, segment, sum_add_distrib, ← mul_sum] at ht ⊢
  linarith only [ht]

open scoped Classical in
private theorem sum_filter_pair {W : Type} (P : Finset W) (g : W → V)
    (A B : Finset V) (f : V → V → ℤ) :
    (∑ u ∈ P.filter (fun u => g u ∈ A), ∑ v ∈ P.filter (fun v => g v ∈ B), f (g u) (g v)) =
      ∑ u ∈ P, ∑ v ∈ P, if g u ∈ A ∧ g v ∈ B then f (g u) (g v) else 0 := by
  rw [sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : g u ∈ A <;> simp [h, sum_filter]

open scoped Classical in
private theorem moving_pairs (S A B : Finset V) (hA : A ⊆ S) (hB : B ⊆ S) (hk : k ≤ d)
    (R : V → V → Prop) (hx : ¬ R x x) (hy : ¬ R y y) (hxy : ¬ R x y) (hyx : ¬ R y x) :
    (∑ u ∈ movingSet S x y k d A, ∑ v ∈ movingSet S x y k d B,
        Fdf.bit (R (movingLabel x y k u) (movingLabel x y k v))) =
      (d : ℤ) * segment k d (∑ u ∈ A, ∑ v ∈ B, Fdf.bit (R u v))
        (∑ u ∈ copiedSet S x y A, ∑ v ∈ copiedSet S x y B,
          Fdf.bit (R (coordCopy x y u) (coordCopy x y v))) := by
  have h0 := sum_filter_pair S id A B (fun u v => Fdf.bit (R u v))
  have h1 : S.filter (fun i => id i ∈ A) = A := by
    ext i
    simp only [mem_filter, id_eq, and_iff_right_of_imp (fun h => hA h)]
  have h2 : S.filter (fun i => id i ∈ B) = B := by
    ext i
    simp only [mem_filter, id_eq, and_iff_right_of_imp (fun h => hB h)]
  rw [h1, h2] at h0
  simp only [id_eq] at h0
  unfold movingSet copiedSet
  rw [sum_filter_pair _ (movingLabel x y k) A B (fun u v => Fdf.bit (R u v)),
      sum_filter_pair _ (coordCopy x y) A B (fun u v => Fdf.bit (R u v)), h0]
  apply moving_sum2 S hk (fun u v => if u ∈ A ∧ v ∈ B then Fdf.bit (R u v) else 0)
  simp [Fdf.bit, hx, hy, hxy, hyx]

open scoped Classical in
theorem moving_card (S A : Finset V) (hA : A ⊆ S) (x y : V) (hk : k ≤ d) :
    ((movingSet S x y k d A).card : ℤ) =
      segment k d A.card (copiedSet S x y A).card := by
  have hh := moving_sum S x y hk (fun u => if u ∈ A then 1 else 0)
  simpa [movingSet, copiedSet, inter_eq_right.mpr hA] using hh

open scoped Classical in
theorem moving_score {G : V → V → Prop} (ho : oriented G) (S A B : Finset V)
    (hA : A ⊆ S) (hB : B ⊆ S) (hn : ¬ adj G x y) (hk : k ≤ d) (t : ℤ) :
    score (movingGraph G x y k) (movingSet S x y k d A) (movingSet S x y k d B)
        (t * d) =
      (d : ℤ) * segment k d (score G A B t)
        (score (coordRemap G (coordCopy x y)) (copiedSet S x y A) (copiedSet S x y B) t) := by
  have h1 := moving_pairs S A B hA hB hk (adj G) ((adj_symm0 ho).1 x)
    ((adj_symm0 ho).1 y) hn (fun h => hn h.symm)
  have h2 := moving_pairs S A A hA hA hk G (ho.1 x) (ho.1 y)
    (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))
  have h3 := moving_pairs S B B hB hB hk G (ho.1 x) (ho.1 y)
    (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))
  simp only [score_linear, links, arcs, deg, adj, movingGraph, coordRemap] at h1 ⊢
  rw [h1, h2, h3, moving_card S A hA _ _ hk, moving_card S B hB _ _ hk]
  unfold segment
  ring

end FonDerFlaassV2
