/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.Nesting
public import LeanPool.FonDerFlaass.MultipleOfThree.CoreParity
public import LeanPool.FonDerFlaass.MultipleOfThree.CoreZ

/-!
# Quadratic local stability and rigidity around balanced tripartitions

For any oriented graph `G` (without assuming absence of induced directed four-cycles) and any
balanced
tripartition `p`, comparing the shadow of `G` with the complete tripartite
shadow of `p` yields an exact quadratic perturbation bound in the vertex edit
degrees. In particular, if every vertex disagrees with `p` on strictly fewer
than `N - 2⌈N / 3⌉` pairs, attaining the sharp FDF bound forces the entire shadow
of `G` to equal the complete tripartite graph of `p` (`local_rigidity`).
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

variable {N : ℕ}

open scoped Classical in
/-- Symmetric disagreements between the shadow of `G` and the complete tripartite
graph of `p`. -/
def edits (G : Fin N → Fin N → Prop) (p : Fin N → Fin 3) (u v : Fin N) : Prop :=
  adj G u v ↔ p u = p v

open scoped Classical in
private def missingEdits (G : Fin N → Fin N → Prop) (p : Fin N → Fin 3) (u v : Fin N) : Prop :=
  ¬adj G u v ∧ p u ≠ p v

open scoped Classical in
private def rainbow (i j k : Fin 3) : Prop := i ≠ j ∧ i ≠ k ∧ j ≠ k

open scoped Classical in
private def follows3 (i j : Fin 3) : Prop := j.val = (i.val + 1) % 3

open scoped Classical in
private theorem follows3_trichotomy (i j : Fin 3) :
    (follows3 i j ∨ follows3 j i ↔ i ≠ j) ∧ (follows3 i j → ¬follows3 j i) := by
  unfold follows3; omega

open scoped Classical in
private def refCycle (p : Fin N → Fin 3) (u v : Fin N) : Prop :=
  follows3 (p u) (p v)

open scoped Classical in
private theorem refCycle_shadow (p : Fin N → Fin 3) : Tripartite (refCycle p) p := by
  intro u v
  exact (follows3_trichotomy (p u) (p v)).1

open scoped Classical in
private theorem refCycle_oriented (p : Fin N → Fin 3) : oriented (refCycle p) := by
  constructor
  · intro u h
    exact (refCycle_shadow p u u).mp (Or.inl h) rfl
  · intro u v
    exact (follows3_trichotomy (p u) (p v)).2

open scoped Classical in
private theorem edit_cell (i j k : Fin 3) (a b c : Prop) :
    coreOddBit (a ↔ i = j) (b ↔ i = k) (c ↔ j = k) ≤
      coreOddBit a b c - coreOddBit (i ≠ j) (i ≠ k) (j ≠ k) +
      2 * (bit (¬a ∧ i ≠ j) * bit (rainbow i j k) +
           bit (¬b ∧ i ≠ k) * bit (rainbow i k j) +
           bit (¬c ∧ j ≠ k) * bit (rainbow j k i)) := by
  by_cases h : i = j
  · subst j
    by_cases h : i = k <;> simp [rainbow, coreOddBit, bit, h] <;> split_ifs <;> grind only
  by_cases h' : i = k
  · subst k
    simp [rainbow, coreOddBit, bit, h, Ne.symm h]
    split_ifs <;> grind only
  by_cases h'' : j = k
  · subst k
    simp [rainbow, coreOddBit, bit, h]
    split_ifs <;> grind only
  simp [rainbow, coreOddBit, bit, h, h', h'', Ne.symm h, Ne.symm h', Ne.symm h'']
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> norm_num [ha, hb, hc]

open scoped Classical in
private theorem rainbow_bound {p : Fin N → Fin 3} {L : ℤ}
    (hp : ∀ i, ((univ.filter fun u => p u = i).card : ℤ) ≤ L) (i j : Fin 3) :
    ∑ w, bit (rainbow i j (p w)) ≤ L := by
  by_cases h : i = j
  · subst j
    have hh := hp 0
    simp [bit, rainbow]; omega
  have hex : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, ∀ d : Fin 3, d ≠ a → d ≠ b → d = c := by
    decide
  obtain ⟨c, hc⟩ := hex i j h
  calc
    _ ≤ ∑ w, if p w = c then (1 : ℤ) else 0 := by
      apply sum_le_sum
      intro w _
      by_cases hr : rainbow i j (p w)
      · simp only [bit, ite_true, hc _ hr.2.1.symm hr.2.2.symm]
        split <;> norm_num
      · simp only [bit, hr, ite_false]; split <;> norm_num
    _ ≤ L := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact hp c

open scoped Classical in
private theorem edits_odd {G H : Fin N → Fin N → Prop} {p : Fin N → Fin 3} {L : ℤ}
    (hp : ∀ i, ((univ.filter fun u => p u = i).card : ℤ) ≤ L) (ht : Tripartite H p) :
    coreOdd6 (edits G p) univ ≤ coreOdd6 (adj G) univ - coreOdd6 (adj H) univ +
      6 * L * arcs (missingEdits G p) univ := by
  let T (u v w : Fin N) := bit (missingEdits G p u v) * bit (rainbow (p u) (p v) (p w))
  have h0 : (∑ u, ∑ v, ∑ w, T u v w) ≤ L * arcs (missingEdits G p) univ := by
    unfold arcs deg
    rw [mul_sum]
    apply sum_le_sum
    intro u _
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    dsimp [T]
    rw [← mul_sum, mul_comm L]
    exact mul_le_mul_of_nonneg_left (rainbow_bound hp _ _) (bit_nonneg _)
  have h1 : (∑ u, ∑ v, ∑ w, T u w v) = ∑ u, ∑ v, ∑ w, T u v w :=
    sum_congr rfl fun _ _ => sum_comm
  have h2 : (∑ u, ∑ v, ∑ w, T v w u) = ∑ u, ∑ v, ∑ w, T u v w := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have h3 (u v w : Fin N) :
      coreOddBit (edits G p u v) (edits G p u w) (edits G p v w) ≤
        coreOddBit (adj G u v) (adj G u w) (adj G v w) -
        coreOddBit (adj H u v) (adj H u w) (adj H v w) +
        2 * (T u v w + T u w v + T v w u) := by
    rw [propext (ht u v), propext (ht u w), propext (ht v w)]
    exact edit_cell _ _ _ _ _ _
  have hl := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun v _ =>
    sum_le_sum (s := univ) fun w _ => h3 u v w
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hl
  unfold coreOdd6
  linarith only [hl, h0, h1, h2]

open scoped Classical in
private theorem change_arcs {G H : Fin N → Fin N → Prop} {p : Fin N → Fin 3}
    (ht : Tripartite H p) :
    arcs (adj G) univ - arcs (adj H) univ =
      arcs (edits G p) univ - 2 * arcs (missingEdits G p) univ ∧
      arcs (missingEdits G p) univ ≤ arcs (edits G p) univ := by
  unfold arcs deg
  constructor
  · simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [propext (ht u v)]
    by_cases h : adj G u v <;> by_cases he : p u = p v <;>
      norm_num [edits, missingEdits, bit, h, he]
  · refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    by_cases h : adj G u v <;> by_cases he : p u = p v <;>
      norm_num [edits, missingEdits, bit, h, he]

open scoped Classical in
private theorem shadow_parity (G : Fin N → Fin N → Prop) (ho : oriented G) :
    2 * shadow3 G univ (high N) = 3 * center N * arcs (adj G) univ -
      coreOdd6 (adj G) univ - 12 * high N * center N ^ 2 := by
  rw [coreOdd6_eq (adj_symm0 ho), shadow3, h3, core_adj_arcs ho, card_univ, Fintype.card_fin]
  unfold center
  ring

open scoped Classical in
theorem general_perturbation {G H : Fin N → Fin N → Prop} {p : Fin N → Fin 3} {L : ℤ}
    (ho : oriented G) (hor : oriented H) (ht : Tripartite H p)
    (hp : ∀ i, ((univ.filter fun u => p u = i).card : ℤ) ≤ L) (hl : center N ≤ L) :
    shadow3 G univ (high N) + 3 * (high N + center N - L) * arcs (edits G p) univ +
      2 * tri6 (edits G p) univ ≤ shadow3 H univ (high N) + 3 * squares (edits G p) univ := by
  have hs : symm0 (edits G p) := by
    constructor
    · intro u he
      exact (adj_symm0 ho).1 u (he.mpr rfl)
    · intro u v h
      unfold edits adj at *
      exact or_comm.trans (h.trans eq_comm)
  have hodd := edits_odd (G := G) hp ht
  rw [coreOdd6_eq hs, card_univ, Fintype.card_fin] at hodd
  obtain ⟨he, hle⟩ := change_arcs (G := G) ht
  have h1 := congrArg (fun z : ℤ => center N * z) he
  have h2 := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hl)
  have h3 := shadow_parity G ho
  have h4 := shadow_parity H hor
  have heq : (N : ℤ) * arcs (edits G p) univ =
      (center N + 2 * high N) * arcs (edits G p) univ := by unfold center; ring
  linarith only [hodd, h1, h2, h3, h4, heq]

open scoped Classical in
/-- Quadratic stability bound around any balanced tripartition `p`, valid
without the induced directed four-cycle-free hypothesis. -/
theorem perturbation {G : Fin N → Fin N → Prop} {p : Fin N → Fin 3}
    (ho : oriented G) (hp : Balanced p) :
    3 * (2 * ((FDF N G).card : ℤ) + deficit G univ (high N) + center N * arcs (edits G p) univ) +
      2 * tri6 (edits G p) univ ≤ 3 * ((fdfExactBound2 N : ℤ) + squares (edits G p) univ) := by
  let H := refCycle p
  have hor : oriented H := refCycle_oriented p
  have ht : Tripartite H p := refCycle_shadow p
  have hh (i : Fin 3) : ((univ.filter fun u => p u = i).card : ℤ) ≤ high N := by
    rw [hp]
    have h := partSize_range N i
    omega
  have hl : center N ≤ high N := by unfold center high; omega
  have h := general_perturbation ho hor ht hh hl
  rw [show high N + center N - high N = center N by ring] at h
  linarith only [h, reduction_high H hor, reduction_high G ho, balanced_gap hor hp ht]

open scoped Classical in
/-- Every oriented graph whose edit degrees relative to some balanced
tripartition are at most `N - 2⌈N / 3⌉` satisfies the sharp bound without
needing absence of induced directed four-cycles. -/
theorem fdf_exact_near_balanced {G : Fin N → Fin N → Prop} {p : Fin N → Fin 3}
    (ho : oriented G) (hp : Balanced p)
    (hd : ∀ v, deg (edits G p) univ v ≤ center N) :
    2 * (FDF N G).card ≤ fdfExactBound2 N := by
  have hsq : squares (edits G p) univ ≤ center N * arcs (edits G p) univ := by
    unfold arcs squares
    rw [mul_sum]
    exact sum_le_sum fun v _ => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hd v) (deg_nonneg ..)
  have ht : 0 ≤ tri6 (edits G p) univ := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (bit_nonneg _) (bit_nonneg _)) (bit_nonneg _)
  have h := perturbation ho hp
  have hd0 := deficit_nonneg G univ (high N)
  omega

open scoped Classical in
/-- Local shadow rigidity: if every vertex disagrees with a balanced
tripartition `p` on strictly fewer than `N - 2⌈N / 3⌉` pairs, then equality forces
the entire shadow of `G` to equal the complete tripartite graph of `p`. -/
theorem local_rigidity {G : Fin N → Fin N → Prop} {p : Fin N → Fin 3}
    (ho : oriented G) (hp : Balanced p)
    (hd : ∀ v, deg (edits G p) univ v < center N)
    (he : 2 * (FDF N G).card = fdfExactBound2 N) : Tripartite G p := by
  have hsq : squares (edits G p) univ ≤ (center N - 1) * arcs (edits G p) univ := by
    unfold arcs squares
    rw [mul_sum]
    exact sum_le_sum fun v _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        (show deg (edits G p) univ v ≤ center N - 1 by have hv := hd v; omega)
        (deg_nonneg ..)
  have ht : 0 ≤ tri6 (edits G p) univ := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (bit_nonneg _) (bit_nonneg _)) (bit_nonneg _)
  have hh : 2 * ((FDF N G).card : ℤ) = fdfExactBound2 N := by omega
  have hz : arcs (edits G p) univ ≤ 0 := by
    linarith only [hh, perturbation ho hp, hsq, ht, deficit_nonneg G univ (high N)]
  intro u v
  have hv : bit (edits G p u v) ≤ deg (edits G p) univ u :=
    single_le_sum (f := fun z => bit (edits G p u z)) (fun _ _ => bit_nonneg _) (mem_univ v)
  have hu : deg (edits G p) univ u ≤ arcs (edits G p) univ :=
    single_le_sum (f := deg (edits G p) univ) (fun _ _ => deg_nonneg ..) (mem_univ u)
  have hn : ¬ edits G p u v := by
    intro h
    simpa [bit, h] using hv.trans (hu.trans hz)
  unfold edits at hn
  by_cases ha : adj G u v
  · simpa [ha] using hn
  · simpa [ha] using hn

end FonDerFlaassV2
