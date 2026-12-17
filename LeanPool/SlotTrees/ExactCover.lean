/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Bins
public import Mathlib.Data.Fintype.BigOperators

/-!
# Exact demand versus covering

The paper uses all feasible configurations with unit demand equalities.
The alternative covering model can also be restricted to maximal patterns.
All results here apply to both BP and CS, without a bound on bin cardinality.
-/
@[expose] public section

namespace SlotTree.Bins
open Finset
noncomputable section

variable {I : Type} [Fintype I] {C : ℕ} {w : I → ℕ} {M : Model}

open scoped Classical in
theorem Allowed.mono {p q : I → ℕ} (h : Allowed M C w p) (le : q ≤ p) :
    Allowed M C w q :=
  ⟨(sum_le_sum fun i _ => Nat.mul_le_mul_right (w i) (le i)).trans h.1,
    fun bp i => (le i).trans (h.2 bp i)⟩

open scoped Classical in
/-- Fractional costs with lower bounds on coverage, for a given column family. -/
def CoverCosts (P : (I → ℕ) → Prop) : Set ℝ :=
  {z | ∃ (B : Type) (_ : Fintype B) (p : B → I → ℕ) (x : B → ℝ),
    (∀ b, P (p b)) ∧ (∀ b, 0 ≤ x b) ∧
    (∀ i, 1 ≤ ∑ b, x b * (p b i : ℝ)) ∧ ∑ b, x b = z}

open scoped Classical in
/-- Make demand exact on a growing set of labels. If coverage of i is c,
keep a fraction 1/c of each column and erase i in the remaining fraction.
All other coverages, and the total cost, stay unchanged. -/
private theorem trim {z : ℝ} (hz : z ∈ CoverCosts (Allowed M C w)) (s : Finset I) :
    ∃ (B : Type) (_ : Fintype B) (p : B → I → ℕ) (x : B → ℝ),
      (∀ b, Allowed M C w (p b)) ∧ (∀ b, 0 ≤ x b) ∧
      (∀ i, 1 ≤ ∑ b, x b * (p b i : ℝ)) ∧ (∑ b, x b = z) ∧
      ∀ i ∈ s, ∑ b, x b * (p b i : ℝ) = 1 := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨B, hB, p, x, hp, hx, hs, hc⟩ := hz
    exact ⟨B, hB, p, x, hp, hx, hs, hc, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨B, hB, p, x, hp, hx, hs, hc, he⟩ := ih
    let c := ∑ b, x b * (p b i : ℝ)
    have hc1 : 1 ≤ c := hs i
    have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc1
    let a := 1 / c
    have ha : 0 ≤ a := div_nonneg zero_le_one hc0.le
    have hb : 0 ≤ 1 - a := sub_nonneg.mpr ((div_le_iff₀ hc0).mpr (by simpa using hc1))
    let q : B ⊕ B → I → ℕ := Sum.elim p (fun b j => if j = i then 0 else p b j)
    let y : B ⊕ B → ℝ := Sum.elim (fun b => a * x b) (fun b => (1 - a) * x b)
    have cov (j : I) : (∑ b, y b * (q b j : ℝ)) =
        if j = i then 1 else ∑ b, x b * (p b j : ℝ) := by
      rw [Fintype.sum_sum_type]
      by_cases hj : j = i
      · subst j
        simp only [q, y, Sum.elim_inl, Sum.elim_inr, ite_true, Nat.cast_zero,
          mul_zero, sum_const_zero, add_zero, mul_assoc, ← mul_sum]
        exact one_div_mul_cancel hc0.ne'
      · simp only [q, y, Sum.elim_inl, Sum.elim_inr, ite_eq_right hj, mul_assoc, ← mul_sum]
        ring
    refine ⟨B ⊕ B, inferInstance, q, y, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (b|b)
      · exact hp b
      · apply (hp b).mono
        intro j
        by_cases hj : j = i <;> simp [q, hj]
    · rintro (b|b)
      · exact mul_nonneg ha (hx b)
      · exact mul_nonneg hb (hx b)
    · intro j
      rw [cov]
      split
      · exact le_rfl
      · exact hs j
    · rw [Fintype.sum_sum_type]
      simp only [y, Sum.elim_inl, Sum.elim_inr, ← mul_sum, hc]
      ring
    · intro j hj
      rw [cov]
      split
      · rfl
      · exact he j ((mem_insert.mp hj).resolve_left ‹j ≠ i›)

open scoped Classical in
/-- Including the empty pattern allows even the attainable costs to agree. -/
theorem costs_eq_cover (M : Model) (C : ℕ) (w : I → ℕ) :
    Costs M C w = CoverCosts (Allowed M C w) := by
  ext z
  constructor
  · rintro ⟨B, hB, p, x, hp, hx, hs, hc⟩
    exact ⟨B, hB, p, x, hp, hx, fun i => (hs i).ge, hc⟩
  · intro hz
    obtain ⟨B, hB, p, x, hp, hx, _, hc, he⟩ := trim hz univ
    exact ⟨B, hB, p, x, hp, hx, fun i => he i (mem_univ i), hc⟩

open scoped Classical in
/-- Integer multiplicities are expanded into a list of d configurations.
This corresponds to one column per bin, including any empty bins. -/
def Covers (P : (I → ℕ) → Prop) (d : ℕ) :=
  ∃ p : Fin d → I → ℕ, (∀ b, P (p b)) ∧ ∀ i, 1 ≤ ∑ b, p b i

open scoped Classical in
/-- An exact integral cover by the given number of allowed patterns. -/
def Partitions (P : (I → ℕ) → Prop) (d : ℕ) :=
  ∃ p : Fin d → I → ℕ, (∀ b, P (p b)) ∧ ∀ i, ∑ b, p b i = 1

variable {d : ℕ}

open scoped Classical in
theorem Packs.partition (h : Packs C w d) (M : Model) :
    Partitions (Allowed M C w) d := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun b i => if f i = b then 1 else 0, ?_, ?_⟩
  · intro b
    constructor
    · apply le_trans _ (hf b)
      apply sum_le_sum
      intro i _
      by_cases hi : f i = b <;> simp [hi]
    · intro _ i
      by_cases hi : f i = b <;> simp [hi]
  · intro i
    simp

open scoped Classical in
omit [Fintype I] in
theorem Partitions.cover {P : (I → ℕ) → Prop} (h : Partitions P d) : Covers P d := by
  obtain ⟨p, hp, he⟩ := h
  exact ⟨p, hp, fun i => (he i).ge⟩

open scoped Classical in
/-- Select just one bin containing each physical item and discard all other copies. -/
theorem Covers.pack (h : Covers (Allowed M C w) d) : Packs C w d := by
  obtain ⟨p, hp, hs⟩ := h
  have pick (i : I) : ∃ b, 0 < p b i := by
    by_contra! h
    have empty : ∑ b, p b i = 0 := sum_eq_zero fun b _ => Nat.eq_zero_of_le_zero (h b)
    have := hs i
    omega
  let f := fun i => Classical.choose (pick i)
  refine ⟨f, fun b => le_trans ?_ (hp b).1⟩
  apply sum_le_sum
  intro i _
  split
  · rename_i hi
    have hpos : 1 ≤ p b i := hi ▸ Classical.choose_spec (pick i)
    simpa using Nat.mul_le_mul_right (w i) hpos
  · exact Nat.zero_le _

open scoped Classical in
theorem packs_iff_cover (M : Model) : Packs C w d ↔ Covers (Allowed M C w) d :=
  ⟨fun h => (h.partition M).cover, Covers.pack⟩

open scoped Classical in
theorem packs_iff_partition (M : Model) : Packs C w d ↔ Partitions (Allowed M C w) d :=
  ⟨fun h => h.partition M, fun h => h.cover.pack⟩

open scoped Classical in
/-- Among extensions of p, minimize the unused capacity. As all weights
are positive, this gives a coordinatewise maximal pattern in the same model. -/
theorem Allowed.extend {p : I → ℕ} (h : Allowed M C w p) (pos : ∀ i, 0 < w i) :
    ∃ q, p ≤ q ∧ Maximal (Allowed M C w) q := by
  let load (q : I → ℕ) := ∑ i, q i * w i
  let R (r : ℕ) := ∃ q, p ≤ q ∧ Allowed M C w q ∧ C - load q = r
  have hr : ∃ r, R r := ⟨_, p, le_rfl, h, rfl⟩
  obtain ⟨q, hpq, hq, hmin⟩ := Nat.find_spec hr
  refine ⟨q, hpq, hq, ?_⟩
  intro u hu hqu i
  by_contra! hi
  have bigger : load q < load u :=
    sum_lt_sum (fun j _ => Nat.mul_le_mul_right (w j) (hqu j))
      ⟨i, mem_univ i, Nat.mul_lt_mul_of_pos_right hi (pos i)⟩
  have bound : load u ≤ C := hu.1
  have best : Nat.find hr ≤ C - load u :=
    Nat.find_min' hr ⟨u, hpq.trans hqu, hu, rfl⟩
  omega

open scoped Classical in
/-- In the inequality formulation every fractional column may be extended
independently, without changing its coefficient. -/
theorem costs_eq_maximal (M : Model) (C : ℕ) (pos : ∀ i, 0 < w i) :
    Costs M C w = CoverCosts (Maximal (Allowed M C w)) := by
  rw [costs_eq_cover]
  ext z
  constructor
  · rintro ⟨B, hB, p, x, hp, hx, hs, hc⟩
    choose q hle hq using fun b => (hp b).extend pos
    refine ⟨B, hB, q, x, hq, hx, fun i => (hs i).trans ?_, hc⟩
    apply sum_le_sum
    intro b _
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hle b i)) (hx b)
  · rintro ⟨B, hB, p, x, hp, hx, hs, hc⟩
    exact ⟨B, hB, p, x, fun b => (hp b).1, hx, hs, hc⟩

open scoped Classical in
/-- The same restriction is valid for integral covers, not generally
for partitions. -/
theorem packs_iff_maximal (M : Model) (pos : ∀ i, 0 < w i) :
    Packs C w d ↔ Covers (Maximal (Allowed M C w)) d := by
  rw [packs_iff_cover M]
  constructor
  · rintro ⟨p, hp, hs⟩
    choose q hle hq using fun b => (hp b).extend pos
    exact ⟨q, hq, fun i => (hs i).trans (sum_le_sum fun b _ => hle b i)⟩
  · rintro ⟨p, hp, hs⟩
    exact ⟨p, fun b => (hp b).1, hs⟩

end
end SlotTree.Bins
