/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200AEP

/-! # Constructed, carry-robust maximal inner code for the true thermal law -/

@[expose] public section

namespace C200.Coding
open Real Finset U3
noncomputable section

/-- One finite-table L¹ error controls the probability error of an entire raw
bad event. The bound is not charged separately for different potential rivals. -/
theorem event_perturb {X : Type*} [Fintype X] (p q : X → ℝ) (E : X → Prop) [DecidablePred E] :
    (∑ x, if E x then p x else 0) ≤ (∑ x, if E x then q x else 0) + ∑ x, |q x - p x| :=
  by
  rw [← sum_add_distrib]; apply sum_le_sum; intro x _
  by_cases h : E x <;> simp only [h, ↓reduceIte] <;>
    linarith [abs_nonneg (q x - p x), neg_abs_le (q x - p x)]

/-- The screened inner code evaluated under the actual, jointly correlated
thermal report law. Each of its m retained messages has the same quantitative
error guarantee, and its accepted index is unique for every allowed carry.
The table's L¹ approximation is charged twice, independently of code size. -/
theorem actual_maximal_inner {R k : ℕ} {u T : Fin R → ℝ} (hT : ∀ i, 0 < T i) {blank : Fin R}
    {read : Fin (k + 1) → Fin R} {B : ℝ} (P : TypicalParams u T blank read B) (t : ℕ)
    (q : Bundle (t * P.n) k → ℚ) (hq : ∀ z, 0 ≤ q z) (hn : ∑ z, q z = 1) (J m : ℕ)
    (hm : 0 < m) (g₁ g₂ : G (t * P.n)) :
    let L := t * P.n
    let p := fun z => (directLaw R (k + 1) L u T (shared blank read) z).toReal
    let D := ∑ z, |(q z : ℝ) - p z|
    let cap := ⌈Real.exp ((L : ℝ) * B)⌉₊
    let A := fun s => topList cap (fun a => q (packReports s a))
    let H := vectorWindow k J g₁ g₂
    let W := rivalTable q A H
    let c := scannedBook L W (2 * m)
    let keep := retained W c ((2 * (m : ℚ) - 1) * (∑ z, W z) / (Fintype.card (G L) : ℚ))
    m ≤ keep.card ∧
      ∀ i ∈ keep,
        (∑ z, if rawBad c A H i z then p z else 0) ≤
            rhoLeft P ^ t + rhoRight P ^ t + 2 * D +
              2 * (2 * (m : ℝ) - 1) * (cap * (4 * J + 1) ^ (2 * (k + 1)) : ℕ) /
                (Fintype.card (G L) : ℝ) ∧
          ∀ v,
            ¬rawBad c A H i v →
              ∀ h ∈ H,
                univ.filter (fun z => c z ∈ hits A H (diagonal (c i) + v + h)) = { i } :=
  by
  let L := t * P.n
  let p := fun z => (directLaw R (k + 1) L u T (shared blank read) z).toReal
  let D := ∑ z, |(q z : ℝ) - p z|
  let cap := ⌈Real.exp ((L : ℝ) * B)⌉₊
  let Q := fun (s : Side L k) (a : G L) => q (packReports s a)
  let A := fun s => topList cap (Q s)
  let H := vectorWindow k J g₁ g₂
  let W := rivalTable q A H
  let c := scannedBook L W (2 * m)
  obtain ⟨size, each⟩ := inner_code q hq hn A cap (fun s => top_card cap (Q s)) J m hm g₁ g₂
  refine ⟨size, ?_⟩
  intro i hi
  obtain ⟨risk, det⟩ := each i hi
  refine ⟨?_, det⟩
  let E := rawBad c A H i
  have transfer := event_perturb p (fun z => (q z : ℝ)) E
  let miss := ∑ z, if z 0 ∉ A (differences z) then q z else 0
  have eq : (miss : ℝ) = missedTable (fun s a => (Q s a : ℝ)) A :=
    by
    dsimp only [miss]
    rw [Rat.cast_sum]
    rw [report_test_coords (fun z => ((if z 0 ∉ A (differences z) then q z else 0 : ℚ) : ℝ))]
    unfold missedTable
    apply sum_congr rfl; intro s _
    apply sum_congr rfl; intro a _
    have dif : differences (packReports s a) = s := by
      funext i
      simp [differences, packReports]
    rw [dif]
    have hd : packReports s a 0 = a := by simp [packReports]
    rw [hd]
    by_cases h : a ∈ A s <;> simp [Q, h]
  have top := actual_top_miss hT P t Q (fun s a => hq (packReports s a))
  have norm : (∑ s, ∑ a, |(Q s a : ℝ) - jointTable L u T blank read s a|) = D := by
    symm
    exact report_test_coords _
  change missedTable (fun s a => (Q s a : ℝ)) A ≤ rhoLeft P ^ t + rhoRight P ^ t + _ at top
  rw [norm, ← eq] at top
  let C :=
    2 * (2 * (m : ℚ) - 1) * (cap * (4 * J + 1) ^ (2 * (k + 1)) : ℕ) / (Fintype.card (G L) : ℚ)
  change (∑ z, if E z then q z else 0) ≤ miss + C at risk
  have rr := (Rat.cast_le (K := ℝ)).mpr risk
  rw [Rat.cast_sum, Rat.cast_add] at rr
  have ce :
    (C : ℝ) =
      2 * (2 * (m : ℝ) - 1) * (cap * (4 * J + 1) ^ (2 * (k + 1)) : ℕ) /
        (Fintype.card (G L) : ℝ) :=
    by dsimp [C]; push_cast; rfl
  rw [ce] at rr
  have cast_event (z : Bundle L k) :
    ((if E z then q z else 0 : ℚ) : ℝ) = if E z then (q z : ℝ) else 0 := by split <;> simp
  simp only [cast_event] at rr
  change (∑ z, if E z then p z else 0) ≤ (∑ z, if E z then (q z : ℝ) else 0) + D at transfer
  change (∑ z, if E z then p z else 0) ≤ rhoLeft P ^ t + rhoRight P ^ t + 2 * D + _
  linarith only [transfer, top, rr]
end
end C200.Coding
