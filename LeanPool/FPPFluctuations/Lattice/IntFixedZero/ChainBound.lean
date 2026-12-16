/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntChain.Event
public import LeanPool.FPPFluctuations.Lattice.IntFixedZero.PairEvents
public import Mathlib.MeasureTheory.Constructions.Pi
import LeanPool.FPPFluctuations.Lattice.IntFixedZero.Counting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring

/-! Product probabilities and the finite union bound for closed-cell chains. -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace FPPLattice

private def pairedLayers {m : ℕ} (E : Fin (m * 2) → intEpiSpace)
    (j : Fin m) : intEpiSpace × intEpiSpace :=
  (E (intFixedPairIndex j 0), E (intFixedPairIndex j 1))

private def unpairedLayers {m : ℕ} (F : Fin m → intEpiSpace × intEpiSpace)
    (i : Fin (m * 2)) : intEpiSpace :=
  if (finProdFinEquiv.symm i).2 = (0 : Fin 2) then (F (finProdFinEquiv.symm i).1).1
  else (F (finProdFinEquiv.symm i).1).2

private theorem unpaired_at_left {m : ℕ} (F : Fin m → intEpiSpace × intEpiSpace) (j : Fin m) :
    unpairedLayers F (intFixedPairIndex j 0) = (F j).1 := by
  simp only [unpairedLayers, intFixedPairIndex, Equiv.symm_apply_apply, ite_true]

private theorem unpaired_at_right {m : ℕ} (F : Fin m → intEpiSpace × intEpiSpace) (j : Fin m) :
    unpairedLayers F (intFixedPairIndex j 1) = (F j).2 := by
  simp only [unpairedLayers, intFixedPairIndex, Equiv.symm_apply_apply, show (1 : Fin 2) ≠ 0 by
    decide, ite_false]

private theorem measurable_pairedLayers (m : ℕ) :
    Measurable (pairedLayers (m := m)) :=
  Measurable.of_eval fun j => (measurable_pi_apply (intFixedPairIndex j 0)).prodMk
    (measurable_pi_apply (intFixedPairIndex j 1))

private theorem measurable_unpairedLayers (m : ℕ) :
    Measurable (unpairedLayers (m := m)) := by
  apply Measurable.of_eval
  intro i
  by_cases h : (finProdFinEquiv.symm i).2 = (0 : Fin 2)
  · simpa only [unpairedLayers, ite_eq_left h, Function.comp_def] using measurable_fst.comp
      (measurable_pi_apply ((finProdFinEquiv (m := m) (n := 2)).symm i).1)
  · simpa only [unpairedLayers, ite_eq_right h, Function.comp_def] using measurable_snd.comp
      (measurable_pi_apply ((finProdFinEquiv (m := m) (n := 2)).symm i).1)

private theorem measure_map_unpairedLayers (P : Measure intEpiSpace) [IsProbabilityMeasure P]
    (m : ℕ) :
    (Measure.pi (fun _ : Fin m => P.prod P)).map unpairedLayers =
      Measure.pi (fun _ : Fin (m * 2) => P) := by
  symm
  apply Measure.pi_eq
  intro S hS
  have heq : unpairedLayers ⁻¹' (univ.pi S) =
      univ.pi (fun j => S (intFixedPairIndex j 0) ×ˢ S (intFixedPairIndex j 1)) := by
    ext F
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h j
      exact ⟨by simpa only [unpaired_at_left] using h (intFixedPairIndex j 0),
        by simpa only [unpaired_at_right] using h (intFixedPairIndex j 1)⟩
    · intro h i
      obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective i
      change unpairedLayers F (intFixedPairIndex j b) ∈ S (intFixedPairIndex j b)
      exact Fin.forall_fin_two (p := fun b =>
        unpairedLayers F (intFixedPairIndex j b) ∈ S (intFixedPairIndex j b)) |>.mpr
        ⟨by simpa only [unpaired_at_left] using (h j).1,
        by simpa only [unpaired_at_right] using (h j).2⟩ b
  rw [Measure.map_apply (measurable_unpairedLayers m)
    (MeasurableSet.pi countable_univ fun i _ => hS i), heq, Measure.pi_pi]
  simp_rw [Measure.prod_prod]
  calc
    _ = ∏ j : Fin m, ∏ b : Fin 2, P (S (intFixedPairIndex j b)) := by
      simp only [Fin.prod_univ_two]
    _ = ∏ p : Fin m × Fin 2, P (S (finProdFinEquiv p)) := by
      rw [Fintype.prod_prod_type]
      rfl
    _ = _ := finProdFinEquiv.prod_comp fun i => P (S i)

private theorem measure_map_pairedLayers (P : Measure intEpiSpace) [IsProbabilityMeasure P]
    (m : ℕ) :
    (Measure.pi (fun _ : Fin (m * 2) => P)).map pairedLayers =
      Measure.pi (fun _ : Fin m => P.prod P) := by
  rw [← measure_map_unpairedLayers P m,
    Measure.map_map (measurable_pairedLayers m) (measurable_unpairedLayers m)]
  have heq : pairedLayers ∘ unpairedLayers = (id : (Fin m → _) → _) := by
    funext F j
    exact Prod.ext (unpaired_at_left F j) (unpaired_at_right F j)
  rw [heq, Measure.map_id]

private def pairCellEvent {m : ℕ} (a : Fin (m * 2 + 1) → ℤ) (γ δ : ℝ) (j : Fin m) :
    Set (intEpiSpace × intEpiSpace) :=
  intFixedPairEvent (a (intFixedPairIndex j 0).castSucc) (a (intFixedPairIndex j 0).succ)
    (a (intFixedPairIndex j 1).succ) γ δ

private noncomputable def pairCylinder {m : ℕ} (a : Fin (m * 2 + 1) → ℤ)
    (γ δ : ℝ) (s : Finset (Fin m)) : Set (Fin (m * 2) → intEpiSpace) :=
  by
    classical
    exact pairedLayers ⁻¹' (univ.pi fun j => if j ∈ s then pairCellEvent a γ δ j else univ)

private theorem measure_pairCylinder (P : Measure intEpiSpace) [IsProbabilityMeasure P]
    {m : ℕ} (a : Fin (m * 2 + 1) → ℤ) (γ δ : ℝ) (s : Finset (Fin m)) :
    Measure.pi (fun _ : Fin (m * 2) => P) (pairCylinder a γ δ s) =
      ∏ j ∈ s, P.prod P (pairCellEvent a γ δ j) := by
  classical
  have hbox : MeasurableSet (univ.pi fun j => if j ∈ s then pairCellEvent a γ δ j else univ) := by
    apply MeasurableSet.pi countable_univ
    intro j _
    by_cases hj : j ∈ s
    · simpa only [ite_eq_left hj, pairCellEvent] using
        (int_isClosed_fixedPairEvent _ _ _ γ δ).measurableSet
    · simp only [ite_eq_right hj, MeasurableSet.univ]
  unfold pairCylinder
  rw [← Measure.map_apply (measurable_pairedLayers m) hbox, measure_map_pairedLayers, Measure.pi_pi]
  calc
    _ = ∏ j : Fin m, if j ∈ s then P.prod P (pairCellEvent a γ δ j) else 1 := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j ∈ s
      · simp only [ite_eq_left hj]
      · simp only [ite_eq_right hj, measure_univ]
    _ = _ := by rw [← Finset.prod_filter]; simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem mem_pairCylinder_of_cells {m : ℕ}
    (a : Fin (m * 2 + 1) → ℤ) (x : Fin (m * 2 + 1) → ℝ)
    (z : Fin (m * 2) → ℝ) (E : Fin (m * 2) → intEpiSpace) (γ δ : ℝ)
    (s : Finset (Fin m)) (hcells : intEpiChainInCells a x)
    (hstep : ∀ i, 0 ≤ z i ∧ intEpiReach (E i) (x i.castSucc) (x i.succ)
      (z i + γ * (x i.succ - x i.castSucc)))
    (hs : ∀ j ∈ s, z (intFixedPairIndex j 0) ≤ δ ∧ z (intFixedPairIndex j 1) ≤ δ) :
    E ∈ pairCylinder a γ δ s := by
  classical
  simp only [pairCylinder, mem_preimage, mem_univ_pi]
  intro j
  by_cases hj : j ∈ s
  · rw [ite_eq_left hj]
    let i := intFixedPairIndex j 0
    let l := intFixedPairIndex j 1
    have ha : i.succ = l.castSucc := int_fixed_pairIndex_adjacent j
    have hh := hs j hj
    refine ⟨x i.castSucc, hcells i.castSucc, x i.succ, hcells i.succ,
      x l.succ, hcells l.succ, z i, ⟨(hstep i).1, hh.1⟩, z l, ⟨(hstep l).1, hh.2⟩,
      (hstep i).2, ?_⟩
    rw [ha]
    exact (hstep l).2
  · rw [ite_eq_right hj]
    exact mem_univ _

private theorem measure_pairCylinder_le (P : Measure intEpiSpace) [IsProbabilityMeasure P]
    {m n B : ℕ} (a : Fin (m * 2 + 1) → ℤ) {γ δ : ℝ} {η : ℝ≥0∞}
    (hη : η ≤ 1) (s : Finset (Fin m)) (hcard : n ≤ s.card)
    (hb : ∀ j ∈ s, intFixedPairBounded a B j)
    (hsmall : ∀ u v w : ℤ, (v - u).natAbs ≤ B → (w - v).natAbs ≤ B →
      P.prod P (intFixedPairEvent u v w γ δ) ≤ η) :
    Measure.pi (fun _ : Fin (m * 2) => P) (pairCylinder a γ δ s) ≤ η ^ n := by
  rw [measure_pairCylinder]
  calc
    _ ≤ ∏ _j ∈ s, η := Finset.prod_le_prod fun j hj => by
      have h := hb j hj
      apply hsmall _ _ _ h.1
      rw [int_fixed_pairIndex_adjacent]
      exact h.2
    _ = η ^ s.card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right_of_le_one' hη hcard

private noncomputable def qualifiedCylinder {n B : ℕ} (a : Fin ((2 * n) * 2 + 1) → ℤ)
    (γ δ : ℝ) (s : Finset (Fin (2 * n))) : Set (Fin ((2 * n) * 2) → intEpiSpace) :=
  by
    classical
    exact if n ≤ s.card ∧ ∀ j ∈ s, intFixedPairBounded a B j then pairCylinder a γ δ s else ∅

private theorem measure_qualifiedCylinder_le (P : Measure intEpiSpace) [IsProbabilityMeasure P]
    {n B : ℕ} (a : Fin ((2 * n) * 2 + 1) → ℤ) {γ δ : ℝ} {η : ℝ≥0∞}
    (hη : η ≤ 1) (s : Finset (Fin (2 * n)))
    (hsmall : ∀ u v w : ℤ, (v - u).natAbs ≤ B → (w - v).natAbs ≤ B →
      P.prod P (intFixedPairEvent u v w γ δ) ≤ η) :
    Measure.pi (fun _ : Fin ((2 * n) * 2) => P) (qualifiedCylinder (B := B) a γ δ s) ≤ η ^ n := by
  classical
  by_cases h : n ≤ s.card ∧ ∀ j ∈ s, intFixedPairBounded a B j
  · rw [qualifiedCylinder, ite_eq_left h]
    exact measure_pairCylinder_le P a hη s h.1 h.2 hsmall
  · rw [qualifiedCylinder, ite_eq_right h, measure_empty]
    exact zero_le

/-- At length `4n`, the chain event is covered by one cylinder per list and subset of pairs.
Its probability is bounded by the (n)-th power of a constant times the two-layer bound. -/
theorem int_fixed_measure_chain_le (P : Measure intEpiSpace) [IsProbabilityMeasure P]
    {n M B : ℕ} (hn : 0 < n) (hM : 1 ≤ M) {γ A D δ : ℝ} {η : ℝ≥0∞}
    (hDM : D ≤ M) (hB : 0 < (B : ℝ)) (hBD : 6 * D ≤ B) (hδ : 0 < δ)
    (hcost : A * Real.sqrt ((2 * n) * 2 : ℕ) ≤ δ * n / 3)
    (hη : η ≤ 1)
    (hsmall : ∀ u v w : ℤ, (v - u).natAbs ≤ B → (w - v).natAbs ≤ B →
      P.prod P (intFixedPairEvent u v w γ δ) ≤ η) :
    Measure.pi (fun _ : Fin ((2 * n) * 2) => P) (intEpiChainEvent ((2 * n) * 2) γ A D) ≤
      ((2 : ℝ≥0∞) ^ ((M + 3) * 4) * η) ^ n := by
  classical
  let k := (2 * n) * 2
  let labels := intFixedLabelLists k M
  let Q := Measure.pi (fun _ : Fin k => P)
  have hk : 0 < k := by dsimp [k]; omega
  have hlabels := int_fixed_labelLists_encard_le hk hM
  have hfinite : labels.Finite := finite_of_encard_le_coe hlabels
  let := hfinite.fintype
  let I := labels × Finset (Fin (2 * n))
  let C (p : I) := qualifiedCylinder (B := B) p.1.val γ δ p.2
  have hcover : intEpiChainEvent k γ A D ⊆ ⋃ p : I, C p := by
    rintro E ⟨x, z, a, _, _, ha, hcells, hvar, hstep, hsum⟩
    have hv : intVariation a ≤ M * k := by
      have h := hvar.trans (mul_le_mul_of_nonneg_right hDM (Nat.cast_nonneg k))
      exact_mod_cast h
    obtain ⟨s, hs, hgood⟩ := int_fixed_exists_good_pairs a z hB hBD hδ hvar
      (fun i => (hstep i).1) (hsum.trans hcost)
    have hqual : n ≤ s.card ∧ ∀ j ∈ s, intFixedPairBounded a B j :=
      ⟨hs, fun j hj => (hgood j hj).1⟩
    refine mem_iUnion.mpr ⟨(⟨a, ha, hv⟩, s), ?_⟩
    change E ∈ qualifiedCylinder (B := B) a γ δ s
    rw [qualifiedCylinder, ite_eq_left hqual]
    exact mem_pairCylinder_of_cells a x z E γ δ s hcells hstep (fun j hj => (hgood j hj).2)
  have hc : Fintype.card labels ≤ 2 ^ ((M + 2) * k) := by
    rw [← ENat.natCast_le_natCast, ← ENat.card_eq_coe_fintype_card, ENat.card_coe_set_eq]
    exact hlabels
  have hcard : Fintype.card I ≤ 2 ^ ((M + 3) * k) := by
    change Fintype.card (labels × Finset (Fin (2 * n))) ≤ _
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
      show (M + 3) * k = (M + 2) * k + k by ring, pow_add]
    exact Nat.mul_le_mul hc (Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega))
  change Q (intEpiChainEvent k γ A D) ≤ _
  calc
    _ ≤ Q (⋃ p : I, C p) := measure_mono hcover
    _ ≤ ∑ p : I, Q (C p) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _p : I, η ^ n := Finset.sum_le_sum fun p _ =>
      measure_qualifiedCylinder_le P p.1.val hη p.2 hsmall
    _ = (Fintype.card I : ℝ≥0∞) * η ^ n := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ (2 : ℝ≥0∞) ^ ((M + 3) * k) * η ^ n := by
      gcongr
      exact_mod_cast hcard
    _ = _ := by
      rw [mul_pow, ← pow_mul, show (M + 3) * k = ((M + 3) * 4) * n by dsimp [k]; ring]

end FPPLattice
