/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic

/-!
# Discrete circulation on a triangulated rectangle

Labels `0, 1, 2, 3` form a cycle: opposite labels are incompatible.
The oriented flow from label `0` to label `1` has zero circulation on
any compatible triangle, hence around any rectangle triangulated along
its increasing diagonal. If the left, right, bottom, and top sides exclude
labels `2, 0, 3, 1`, respectively, telescoping the boundary flow contradicts
this identity. No positivity of either side length is needed.
-/

@[expose] public section
namespace AhlbergHoffman.Strict.Improvement.HexBoardAux

/-- Opposite labels may not occur at adjacent vertices. -/
def Compatible (a b : Fin 4) : Prop :=
  (a = 0 → b ≠ 2) ∧ (a = 2 → b ≠ 0) ∧
  (a = 1 → b ≠ 3) ∧ (a = 3 → b ≠ 1)

/-- An oriented flow supported on the edge between labels zero and one. -/
def flow (a b : Fin 4) : ℤ :=
  if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

lemma triangle (a b c : Fin 4) (hab : Compatible a b)
    (hbc : Compatible b c) (hac : Compatible a c) :
    flow a b + flow b c = flow a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [Compatible, flow] at *

lemma square (a b c d : Fin 4) (hab : Compatible a b)
    (hbd : Compatible b d) (hac : Compatible a c)
    (hcd : Compatible c d) (had : Compatible a d) :
    flow a b + flow b d = flow a c + flow c d := by
  rw [triangle a b d hab hbd had, triangle a c d hac hcd had]

lemma bottom (a b : Fin 4) (h : Compatible a b) (ha : a ≠ 3) (hb : b ≠ 3) :
    flow a b = (if a = 0 then 1 else 0) - (if b = 0 then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> norm_num [Compatible, flow] at *

lemma left (a b : Fin 4) (h : Compatible a b) (ha : a ≠ 2) (hb : b ≠ 2) :
    flow a b = (if b = 1 then 1 else 0) - (if a = 1 then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> norm_num [Compatible, flow] at *

lemma right (a b : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) : flow a b = 0 := by
  simp only [flow, ha, hb, false_and, and_false, ite_false]

lemma top (a b : Fin 4) (ha : a ≠ 1) (hb : b ≠ 1) : flow a b = 0 := by
  simp only [flow, ha, hb, false_and, and_false, ite_false]

/-- Summing a closed discrete one-form around a rectangle gives zero. -/
lemma circulation (H V : ℕ → ℕ → ℤ) (m n : ℕ)
    (h : ∀ i < m, ∀ j < n, H i j + V (i + 1) j = V i j + H i (j + 1)) :
    (∑ i ∈ Finset.range m, H i 0) + (∑ j ∈ Finset.range n, V m j) =
      (∑ j ∈ Finset.range n, V 0 j) + (∑ i ∈ Finset.range m, H i n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := ih (fun i hi j hj => h i hi j (by omega))
    have row : (∑ i ∈ Finset.range m, H i n) + V m n =
        V 0 n + (∑ i ∈ Finset.range m, H i (n + 1)) := by
      clear hn ih
      induction m with
      | zero => simp
      | succ m ih =>
        have hm := ih (fun i hi j hj => h i (by omega) j hj)
        have cell := h m (by omega) n (by omega)
        simp only [Finset.sum_range_succ]
        omega
    simp only [Finset.sum_range_succ]
    omega

lemma telescope (f : ℕ → ℤ) (m : ℕ) :
    (∑ i ∈ Finset.range m, (f i - f (i + 1))) = f 0 - f m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; omega

/-- The four boundary conditions cannot coexist with compatibility on every triangle. -/
theorem boundary_impossible (m n : ℕ) (g : ℕ → ℕ → Fin 4)
    (hh : ∀ i < m, ∀ j ≤ n, Compatible (g i j) (g (i + 1) j))
    (hv : ∀ i ≤ m, ∀ j < n, Compatible (g i j) (g i (j + 1)))
    (hd : ∀ i < m, ∀ j < n, Compatible (g i j) (g (i + 1) (j + 1)))
    (hl : ∀ j ≤ n, g 0 j ≠ 2) (hr : ∀ j ≤ n, g m j ≠ 0)
    (hb : ∀ i ≤ m, g i 0 ≠ 3) (ht : ∀ i ≤ m, g i n ≠ 1) : False := by
  have circ := circulation (fun i j => flow (g i j) (g (i + 1) j))
    (fun i j => flow (g i j) (g i (j + 1))) m n
    (fun i hi j hj => square _ _ _ _ (hh i hi j (by omega))
      (hv (i + 1) (by omega) j hj) (hv i (by omega) j hj)
      (hh i hi (j + 1) (by omega)) (hd i hi j hj))
  have bs : (∑ i ∈ Finset.range m, flow (g i 0) (g (i + 1) 0)) =
      (if g 0 0 = 0 then 1 else 0) - (if g m 0 = 0 then 1 else 0) := by
    calc
      _ = ∑ i ∈ Finset.range m,
          ((if g i 0 = 0 then 1 else 0 : ℤ) - (if g (i + 1) 0 = 0 then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have him := Finset.mem_range.mp hi
        exact bottom _ _ (hh i him 0 (by omega)) (hb i (by omega))
          (hb (i + 1) (by omega))
      _ = _ := telescope _ m
  have ls : (∑ j ∈ Finset.range n, flow (g 0 j) (g 0 (j + 1))) =
      (if g 0 n = 1 then 1 else 0) - (if g 0 0 = 1 then 1 else 0) := by
    calc
      _ = - ∑ j ∈ Finset.range n,
          ((if g 0 j = 1 then 1 else 0 : ℤ) - (if g 0 (j + 1) = 1 then 1 else 0)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        have hjn := Finset.mem_range.mp hj
        rw [left _ _ (hv 0 (by omega) j hjn) (hl j (by omega))
          (hl (j + 1) (by omega))]
        ring
      _ = _ := by rw [telescope]; ring
  have rs : (∑ j ∈ Finset.range n, flow (g m j) (g m (j + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjn := Finset.mem_range.mp hj
    exact right _ _ (hr j (by omega)) (hr (j + 1) (by omega))
  have ts : (∑ i ∈ Finset.range m, flow (g i n) (g (i + 1) n)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have him := Finset.mem_range.mp hi
    exact top _ _ (ht i (by omega)) (ht (i + 1) (by omega))
  rw [bs, ls, rs, ts] at circ
  simp only [hr 0 (by omega), ht 0 (by omega), ite_false, sub_zero,
    zero_sub, add_zero] at circ
  have h0 := hl 0 (by omega)
  have h3 := hb 0 (by omega)
  generalize g 0 0 = k at *
  fin_cases k <;> norm_num at *

end AhlbergHoffman.Strict.Improvement.HexBoardAux
