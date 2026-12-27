/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Basic

/-! Costs charged to an ordered edge. Each private pair has its own set
of excluded vertices. The cost is computed at the worst such set. -/

@[expose] public section

noncomputable section
open Finset
namespace Apex

variable {n : ℕ}

open scoped Classical in
/-- Private pairs that complete the specified apex and two centres to an edge. -/
def fibre (G : Host n) (a x y : Fin n) : Finset (Pair n) :=
  univ.filter (E G a x y)

open scoped Classical in
/-- The private pairs in the fibre that avoid the excluded vertices. -/
def avail (G : Host n) (a x y : Fin n) (S : Finset (Fin n)) : Finset (Pair n) :=
  (fibre G a x y).filter (Fresh S)

open scoped Classical in
/-- Total cube-root weight among the available private pairs. -/
def capacity (G : Host n) (a x y : Fin n) (S : Finset (Fin n)) : ℝ :=
  ∑ p ∈ avail G a x y S, rootWt G x y p

open scoped Classical in
theorem capacity_min_exists (G : Host n) (k : ℕ) (a x y : Fin n) :
    ∃ U : Finset (Fin n), U.card ≤ k ∧
      ∀ S : Finset (Fin n), S.card ≤ k → capacity G a x y U ≤ capacity G a x y S := by
  let F := univ.filter fun S : Finset (Fin n) => S.card ≤ k
  obtain ⟨U, hU, hu⟩ := exists_min_image F (capacity G a x y)
    ⟨∅,mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
  exact ⟨U, (mem_filter.mp hU).2, fun v hv => hu v (mem_filter.mpr ⟨mem_univ _, hv⟩)⟩

open scoped Classical in
/-- An exclusion set of size at most the budget minimizing the remaining capacity. -/
def worst (G : Host n) (k : ℕ) (a x y : Fin n) : Finset (Fin n) :=
  (capacity_min_exists G k a x y).choose

open scoped Classical in
/-- Smallest capacity obtainable by excluding at most the allotted number of vertices. -/
def C (G : Host n) (k : ℕ) (a x y : Fin n) : ℝ := capacity G a x y (worst G k a x y)

open scoped Classical in
theorem worst_card (G : Host n) (k : ℕ) (a x y : Fin n) : (worst G k a x y).card ≤ k :=
  (capacity_min_exists G k a x y).choose_spec.1

open scoped Classical in
theorem C_le (G : Host n) (k : ℕ) (a x y : Fin n) (S : Finset (Fin n)) (hs : S.card ≤ k) :
    C G k a x y ≤ capacity G a x y S := (capacity_min_exists G k a x y).choose_spec.2 S hs

open scoped Classical in
/-- The normalized charge assigned to an apex and centre pair in the weighted bound. -/
def fee (G : Host n) (X : ℝ) (a x y : Fin n) : ℝ :=
  (B G x y / n + 2 * (X / (n : ℝ) ^ 3)) / (3 * D G a x y)

open scoped Classical in
/-- The fraction of the normalized fibre weight charged to this available private pair. -/
def toll (G : Host n) (k : ℕ) (a x y z w : Fin n) : ℝ :=
  if Fresh (worst G k a x y) (z, w) then
    rootWt G x y (z, w) * D G a x y / C G k a x y else 0

open scoped Classical in
/-- Indicator that the worst exclusion set removes this private pair. -/
def miss (G : Host n) (k : ℕ) (a x y z w : Fin n) : ℝ :=
  if Fresh (worst G k a x y) (z, w) then 0 else 1

open scoped Classical in
/-- Total exclusion penalty over the three rows at their respective budgets. -/
def loss (G : Host n) (j : ℕ) (a x y z w : Fin n) : ℝ :=
  miss G j a x y z w + miss G (3 * j) a x z y w + miss G (5 * j) a y z x w

open scoped Classical in
/-- Triangle score divided by the common-apex count for its fixed vertices. -/
def unitScore (G : Host n) (j : ℕ) (a x y z : Fin n) : ℝ := score G j a x y z / L G a x y z

open scoped Classical in
/-- A real-valued charge on ordered five-tuples of host vertices. -/
abbrev Cost (n : ℕ) := Fin n → Fin n → Fin n → Fin n → Fin n → ℝ

open scoped Classical in
/-- Total charge over the ordered edges of the host. -/
def bill (G : Host n) (f : Cost n) : ℝ :=
  ∑ a, ∑ x, ∑ y, ∑ z, ∑ w, edge G a x y z w * f a x y z w

open scoped Classical in
/-- Edge charge combining the exclusion penalties and the weighted row charges. -/
def price (G : Host n) (j : ℕ) (X : ℝ) (a x y z w : Fin n) : ℝ :=
  (n : ℝ) ^ 7 / X ^ 2 * unitScore G j a x y z +
  fee G X a x y + fee G X a x z + fee G X a y z +
  toll G j a x y z w + toll G (3 * j) a x z y w + toll G (5 * j) a y z x w

open scoped Classical in
theorem D_pos {G : Host n} {a x y : Fin n} {p : Pair n} (he : E G a x y p) :
    0 < D G a x y := by
  rw [D_card]
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, he⟩⟩)

open scoped Classical in
theorem B_pos {G : Host n} {a x y : Fin n} {p : Pair n} (he : E G a x y p) :
    0 < B G x y :=
  (D_pos he).trans_le (single_le_sum (f := fun u => D G u x y)
    (fun u _ => D_nonneg G u x y) (mem_univ a))

open scoped Classical in
theorem L_pos {G : Host n} {a x y : Fin n} {p : Pair n} (he : E G a x y p) :
    0 < L G x y p.1 p.2 := by
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun u => edge G u x y p.1 p.2)
    (fun u _ => edge_nonneg ..) (mem_univ a))
  simpa only [edge, Prod.mk.eta, ite_eq_left he] using (zero_lt_one : (0 : ℝ) < 1)

open scoped Classical in
theorem L_rotate (G : Host n) (x y z w : Fin n) : L G x y z w = L G w x y z := by
  rw [L_sum G w x y z]
  exact sum_congr rfl fun a _ => edge_swap G a x y z w

open scoped Classical in
theorem C_nonneg (G : Host n) (k : ℕ) (a x y : Fin n) : 0 ≤ C G k a x y :=
  sum_nonneg fun _ _ => rootWt_nonneg ..

open scoped Classical in
theorem fee_nonneg (G : Host n) {X : ℝ} (hx : 0 ≤ X) (a x y : Fin n) : 0 ≤ fee G X a x y := by
  have := B_nonneg G x y
  have := D_nonneg G a x y
  unfold fee
  positivity

open scoped Classical in
theorem score_nonneg (G : Host n) (j : ℕ) (a x y z : Fin n) : 0 ≤ score G j a x y z :=
  sum_nonneg fun _ _ => mul_nonneg (leaf_nonneg ..) (sum_nonneg fun _ _ =>
    mul_nonneg (leaf_nonneg ..) (sum_nonneg fun _ _ => leaf_nonneg ..))

open scoped Classical in
theorem toll_nonneg (G : Host n) (k : ℕ) (a x y z w : Fin n) : 0 ≤ toll G k a x y z w := by
  unfold toll
  split
  · exact div_nonneg (mul_nonneg (rootWt_nonneg ..) (D_nonneg ..)) (C_nonneg ..)
  · exact le_rfl

open scoped Classical in
theorem miss_nonneg (G : Host n) (k : ℕ) (a x y z w : Fin n) : 0 ≤ miss G k a x y z w := by
  unfold miss
  split <;> norm_num

open scoped Classical in
theorem loss_nonneg (G : Host n) (j : ℕ) (a x y z w : Fin n) : 0 ≤ loss G j a x y z w :=
  add_nonneg (add_nonneg (miss_nonneg ..) (miss_nonneg ..)) (miss_nonneg ..)

end Apex
