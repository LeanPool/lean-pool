/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.Distance42.HighSupport
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Four weight-28 messages in the presence of a high word

If five such messages existed, their column sums r would have first
and second moments 140 and 500. The ten positions off the high word
all have r = 4. Thus the sum of the messages is zero or the high word.
Both possibilities contradict the moments modulo eight.
-/

@[expose] public section
namespace FlatGap
open Finset FlatMoments HighSupport

namespace FourBound
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
  (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2)) (B : Finset V)

open scoped Classical in
/-- Number of messages in the chosen set with a one at the specified position. -/
private def r (j : Fin 42) := (B.filter fun y => i j y ≠ 0).card

open scoped Classical in
private theorem parity (j : Fin 42) :
    i j (∑ y ∈ B, y) = 0 ↔ 2 ∣ r i B j := by
  have cast : (r i B j : ZMod 2) = i j (∑ y ∈ B, y) := by
    rw [r, card_filter, Nat.cast_sum, map_sum]
    exact sum_congr rfl fun y _ =>
      (by decide : ∀ z : ZMod 2, ((if z ≠ 0 then 1 else 0 : ℕ) : ZMod 2) = z) _
  rw [← cast, ZMod.natCast_eq_zero_iff]

open scoped Classical in
private theorem distance (hw : ∀ v, v ≠ 0 → 20 ≤ weight i v)
    (u : V) (hu : 32 ≤ weight i u) (y z : V)
    (hy : weight i y = 28) (hz : weight i z = 28) (ne : y ≠ z) :
    weight i (y + z) = 20 := by
  obtain ⟨h, dy, _⟩ := pair i hw u hu y z hy hz ne
  have dz := (pair i hw u hu z y hz hy ne.symm).2.1
  have first := hw (y + z) (fun e => ne (eq_of_add_zero e))
  have second : 20 ≤ weight i (y + z + u) := by
    apply hw
    intro e
    have same : y + u = z := by
      rw [← eq_of_add_zero e, ← add_assoc, ← two_smul (ZMod 2),
        show (2 : ZMod 2) = 0 by decide, zero_smul, zero_add]
    have row := double i u y
    rw [same] at row
    omega
  have d := triple i u y z
  omega

open scoped Classical in
private theorem first (size : B.card = 5) (rows : ∀ y ∈ B, weight i y = 28) :
    ∑ j, r i B j = 140 := by
  simp only [r, card_filter]
  rw [sum_comm]
  simp only [← card_filter]
  change (∑ y ∈ B, weight i y) = 140
  rw [sum_const_nat rows, size]

open scoped Classical in
private theorem second (size : B.card = 5) (rows : ∀ y ∈ B, weight i y = 28)
    (dist : ∀ y ∈ B, ∀ z ∈ B, y ≠ z → weight i (y + z) = 20) :
    ∑ j, r i B j * r i B j = 500 := by
  let bit (y : V) (j : Fin 42) : ℕ := if i j y ≠ 0 then 1 else 0
  have single (y : V) : (∑ j, bit y j) = weight i y := (card_filter _ _).symm
  have joint (y : V) (hy : y ∈ B) (z : V) (hz : z ∈ B) :
      (∑ j, bit y j * bit z j) = 18 + if z = y then 10 else 0 := by
    by_cases eq : z = y
    · subst z
      have e (j : Fin 42) : bit y j * bit y j = bit y j := by simp [bit]
      simp only [e, single, rows y hy, ite_true]
    have e (j : Fin 42) :
        bit (y + z) j + 2 * (bit y j * bit z j) = bit y j + bit z j := by
      unfold bit
      rw [map_add]
      exact (by decide : ∀ p q : ZMod 2,
        (if p + q ≠ 0 then 1 else 0 : ℕ) +
          2 * ((if p ≠ 0 then 1 else 0) * (if q ≠ 0 then 1 else 0)) =
          (if p ≠ 0 then 1 else 0) + (if q ≠ 0 then 1 else 0)) _ _
    have h := sum_congr (s₁ := univ) rfl (fun j _ => e j)
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, single, single, single,
      rows y hy, rows z hz, dist y hy z hz (Ne.symm eq)] at h
    rw [ite_eq_right eq]
    omega
  have row (y : V) (hy : y ∈ B) : (∑ j, ∑ z ∈ B, bit y j * bit z j) = 100 := by
    rw [sum_comm, sum_congr rfl (joint y hy), sum_add_distrib]
    simp [hy, size]
  have col (j : Fin 42) : r i B j * r i B j = ∑ y ∈ B, ∑ z ∈ B, bit y j * bit z j := by
    simp only [r, card_filter, bit]
    rw [sum_mul]
    simp only [mul_sum]
  simp_rw [col]
  rw [sum_comm, sum_const_nat row, size]

open scoped Classical in
private theorem outside (hw : ∀ v, v ≠ 0 → 20 ≤ weight i v)
    (u : V) (hu : 32 ≤ weight i u) (size : B.card = 5) (rows : ∀ y ∈ B, weight i y = 28) :
    weight i u = 32 ∧ ∀ j, i j u = 0 → r i B j = 4 := by
  have each (y : V) (hy : y ∈ B) : weight i u = 32 ∧ (zeros i u y).card = 2 := by
    obtain ⟨z,hz,hne⟩ := exists_mem_ne (by omega : 1 < B.card) y
    have h := pair i hw u hu y z (rows y hy) (rows z hz) hne.symm
    exact ⟨h.1,h.2.1⟩
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < B.card)
  have h32 := (each _ hv).1
  have disj : (B : Set V).PairwiseDisjoint (zeros i u) := by
    intro y hy z hz hne
    exact (pair i hw u hu y z (rows y hy) (rows z hz) hne).2.2
  let T := univ.filter fun j => i j u = 0
  have tot := card_filter_add_card_filter_not (s := univ) (fun j => i j u = 0)
  rw [card_univ,Fintype.card_fin] at tot
  change T.card + weight i u = 42 at tot
  have cover : B.biUnion (zeros i u) = T := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨y,_,h⟩ := mem_biUnion.mp hj
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
    · rw [card_biUnion disj, sum_const_nat (fun y hy => (each y hy).2)]
      omega
  refine ⟨h32,?_⟩
  intro j hj
  have inside : j ∈ B.biUnion (zeros i u) := by
    rw [cover]
    exact mem_filter.mpr ⟨mem_univ _,hj⟩
  obtain ⟨y,hy,hjy⟩ := mem_biUnion.mp inside
  have one : (B.filter fun z => i j z = 0).card = 1 := by
    apply card_eq_one.mpr
    refine ⟨y,?_⟩
    ext z
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hz,hz0⟩
      by_contra ne
      exact disjoint_left.mp (disj hz hy ne) (mem_filter.mpr ⟨mem_univ _,hj,hz0⟩) hjy
    · rintro rfl
      exact ⟨hy,(mem_filter.mp hjy).2.2⟩
  have both := card_filter_add_card_filter_not (s := B) (fun z => i j z = 0)
  change _ + r i B j = B.card at both
  omega

open scoped Classical in
private theorem total (hw : ∀ v, v ≠ 0 → 20 ≤ weight i v) (u : V)
    (h32 : weight i u = 32) (off : ∀ j, i j u = 0 → r i B j = 4) :
    (∑ y ∈ B, y) = 0 ∨ (∑ y ∈ B, y) = u := by
  let s := ∑ y ∈ B, y
  change s = 0 ∨ s = u
  by_contra! h
  have y := hw s h.1
  have z := hw (s+u) (fun e => h.2 (eq_of_add_zero e))
  have d := double i u s
  have offS : zeros i u s = univ.filter (fun j => i j u = 0) := by
    ext j
    simp only [zeros,mem_filter,mem_univ,true_and,and_iff_left_iff_imp]
    intro hj
    exact (parity i B j).mpr (by rw [off j hj]; decide)
  rw [offS] at d
  have tot := card_filter_add_card_filter_not (s := univ) (fun j => i j u = 0)
  rw [card_univ,Fintype.card_fin] at tot
  change _ + weight i u = 42 at tot
  omega

end FourBound

open scoped Classical in
open FourBound in
/-- A high word bounds the number of weight-28 messages by four in every dimension. -/
theorem high_weight_four {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2))
    (hw : ∀ v, v ≠ 0 → 20 ≤ weight i v) (u : V) (hu : 32 ≤ weight i u) :
    count i 28 ≤ 4 := by
  let B := univ.filter fun y => weight i y = 28
  change B.card ≤ 4
  have hb : B.card ≤ 5 := high_weight_bound i hw u hu
  by_contra! bad
  have size : B.card = 5 := by omega
  have rows : ∀ y ∈ B, weight i y = 28 := fun y hy => (mem_filter.mp hy).2
  obtain ⟨h32,off⟩ := outside i B hw u hu size rows
  have h1 := FourBound.first i B size rows
  have h2 := second i B size rows fun y hy z hz => distance i hw u hu y z (rows y hy) (rows z hz)
  have le (j : Fin 42) : r i B j ≤ 5 := (card_filter_le _ _).trans size.le
  rcases total i B hw u h32 off with h|h
  · have div : 8 ∣ ∑ j, (r i B j * r i B j + 6 * r i B j) := by
      apply dvd_sum
      intro j _
      have he := (parity i B j).mp (by rw [h,map_zero])
      have := le j
      rcases (show r i B j = 0 ∨ r i B j = 2 ∨ r i B j = 4 by omega) with e|e|e <;>
        rw [e] <;> decide
    rw [sum_add_distrib,← mul_sum,h1,h2] at div
    omega
  · have div : 8 ∣ ∑ j, (r i B j * r i B j + 7 * (if i j u ≠ 0 then 1 else 0)) := by
      apply dvd_sum
      intro j _
      by_cases hz : i j u = 0
      · rw [off j hz,ite_eq_right (not_not.mpr hz)]
        decide
      have odd : ¬2 ∣ r i B j := fun e => hz (by rw [← h]; exact (parity i B j).mpr e)
      have := le j
      rw [ite_eq_left hz]
      rcases (show r i B j = 1 ∨ r i B j = 3 ∨ r i B j = 5 by omega) with e|e|e <;>
        rw [e] <;> decide
    rw [sum_add_distrib,← mul_sum,← card_filter,h2] at div
    change 8 ∣ 500 + 7 * weight i u at div
    omega

end FlatGap
