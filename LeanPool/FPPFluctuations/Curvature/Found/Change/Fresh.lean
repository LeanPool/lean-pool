/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Fresh
public import Mathlib.Probability.UniformOn
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Independent subsequences of the fresh uniforms and uniform selection from a finite list
(pl:3854, pl:4499, pl:4922). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private theorem found_sum_uniforms {α β : Type*} :
    MeasurePreserving
      (fun q : (α → unitInterval) × (β → unitInterval) => Sum.elim q.1 q.2)
      ((Measure.infinitePi fun _ : α => volume).prod (Measure.infinitePi fun _ : β => volume))
      (Measure.infinitePi fun _ : α ⊕ β => volume) := by
  classical
  have hm : Measurable (fun q : (α → unitInterval) × (β → unitInterval) => Sum.elim q.1 q.2) :=
    Measurable.of_eval fun i => Sum.rec (fun a => measurable_fst.eval (a := a))
      (fun b => measurable_snd.eval (a := b)) i
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have hpre :
      (fun q : (α → unitInterval) × (β → unitInterval) => Sum.elim q.1 q.2) ⁻¹'
        ((s : Set (α ⊕ β)).pi t) =
        ((s.toLeft : Set α).pi fun a => t (.inl a)) ×ˢ
          ((s.toRight : Set β).pi fun b => t (.inr b)) := by
    ext ⟨f, g⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, prodMk_mem_set_prod_eq,
      Finset.mem_toLeft, Finset.mem_toRight]
    exact ⟨fun h => ⟨fun a => h (.inl a), fun b => h (.inr b)⟩,
      fun ⟨hl, hr⟩ i => Sum.rec (motive := fun i => i ∈ s → Sum.elim f g i ∈ t i) hl hr i⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet ht), hpre, Measure.prod_prod,
    Measure.infinitePi_pi _ (s := s.toLeft) (fun i hi => ht (.inl i) (Finset.mem_toLeft.mp hi)),
    Measure.infinitePi_pi _ (s := s.toRight) (fun i hi => ht (.inr i) (Finset.mem_toRight.mp hi)),
    Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]

private theorem found_split_uniforms {α β : Type*} (e : α ⊕ β ≃ ℕ) :
    MeasurePreserving
      (fun u : Fresh => ((fun a => u (e (.inl a))), (fun b => u (e (.inr b)))))
      freshLaw
      ((Measure.infinitePi fun _ : α => volume).prod (Measure.infinitePi fun _ : β => volume)) := by
  let reindex := MeasurableEquiv.piCongrLeft (fun _ : ℕ => unitInterval) e
  have hReindex : MeasurePreserving reindex
      (Measure.infinitePi fun _ : α ⊕ β => volume) freshLaw :=
    ⟨reindex.measurable, Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => volume) e⟩
  have h := hReindex.comp (found_sum_uniforms (α := α) (β := β))
  let split (u : Fresh) : (α → unitInterval) × (β → unitInterval) :=
    (fun a => u (e (.inl a)), fun b => u (e (.inr b)))
  have hs : Measurable split :=
    (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
      (Measurable.of_eval fun _ => measurable_pi_apply _)
  refine ⟨hs, ?_⟩
  rw [← h.map_eq, Measure.map_map hs h.measurable]
  have hinv : split ∘ (reindex ∘ fun q => Sum.elim q.1 q.2) = id := by
    funext ⟨f, g⟩
    apply Prod.ext <;> funext i <;>
      simp [split, reindex, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [hinv, Measure.map_id]

theorem measurePreserving_freshEven_freshOdd :
    MeasurePreserving (fun u : Fresh => (freshEven u, freshOdd u)) freshLaw
      (freshLaw.prod freshLaw) := by
  change MeasurePreserving (fun u : Fresh => ((fun n => u (2 * n)), (fun n => u (2 * n + 1))))
    freshLaw (freshLaw.prod freshLaw)
  simpa only [Equiv.natSumNatEquivNat_apply, Sum.elim_inl, Sum.elim_inr, freshLaw] using
    found_split_uniforms Equiv.natSumNatEquivNat

private theorem found_measurePreserving_freshHead_freshTail :
    MeasurePreserving (fun u : Fresh => (u 0, freshTail u)) freshLaw
      ((volume : Measure unitInterval).prod freshLaw) := by
  let e : PUnit.{1} ⊕ ℕ ≃ ℕ := (Equiv.sumComm PUnit ℕ).trans Equiv.natEquivNatSumPUnit.symm
  have h := found_split_uniforms e
  have hEval :=
    measurePreserving_eval_infinitePi (fun _ : PUnit.{1} => (volume : Measure unitInterval))
    PUnit.unit
  have hm := hEval.measurable.prodMap (measurable_id (α := Fresh))
  have hMap : MeasurePreserving (Prod.map (fun v : PUnit.{1} → unitInterval => v PUnit.unit) id)
      ((Measure.infinitePi fun _ : PUnit => volume).prod freshLaw)
      ((volume : Measure unitInterval).prod freshLaw) := by
    refine ⟨hm, ?_⟩
    rw [← Measure.map_prod_map _ _ hEval.measurable measurable_id, hEval.map_eq, Measure.map_id]
  exact hMap.comp h

private theorem found_measurable_freshIndex (k : ℕ) [NeZero k] :
    Measurable (freshIndex k) := by
  let truncate (n : ℕ) : Fin k := ⟨min n (k - 1), by have := NeZero.pos k; omega⟩
  exact (measurable_of_countable truncate).comp
    ((measurable_subtypeVal.mul_const (k : ℝ)).nat_floor)

private theorem found_freshIndex_eq_iff (k : ℕ) [NeZero k] (j : Fin k)
    (s : unitInterval) (hs : s ≠ 1) :
    freshIndex k s = j ↔ (j : ℝ) / k ≤ (s : ℝ) ∧ (s : ℝ) < ((j : ℝ) + 1) / k := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hs' : (s : ℝ) < 1 :=
    lt_of_le_of_ne s.property.2 (fun h => hs (Subtype.ext h))
  have hs0 : 0 ≤ (s : ℝ) * k := mul_nonneg s.property.1 hk.le
  have hfloor : ⌊(s : ℝ) * k⌋₊ < k :=
    (Nat.floor_lt hs0).2 (by simpa only [one_mul] using mul_lt_mul_of_pos_right hs' hk)
  rw [← Fin.val_inj]
  change min ⌊(s : ℝ) * k⌋₊ (k - 1) = j.val ↔ _
  rw [min_eq_left (by omega), le_antisymm_iff, and_comm,
    Nat.le_floor_iff hs0, ← Nat.lt_succ_iff, Nat.floor_lt hs0, Nat.cast_succ,
    div_le_iff₀ hk, lt_div_iff₀ hk]

private theorem found_freshIndex_singleton (k : ℕ) [NeZero k] (j : Fin k) :
    (volume : Measure unitInterval) (freshIndex k ⁻¹' {j}) = 1 / (k : ℝ≥0∞) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hj : (j : ℝ) + 1 ≤ k := by exact_mod_cast j.isLt
  let a : unitInterval := ⟨(j : ℝ) / k, div_nonneg (Nat.cast_nonneg _) hk.le,
    (div_le_one hk).2 (by linarith)⟩
  let b : unitInterval := ⟨((j : ℝ) + 1) / k,
    div_nonneg (by positivity) hk.le, (div_le_one hk).2 hj⟩
  have hAE : (freshIndex k ⁻¹' {j}) =ᵐ[(volume : Measure unitInterval)] Ico a b := by
    filter_upwards [(volume : Measure unitInterval).ae_ne (1 : unitInterval)] with s hs
    exact found_freshIndex_eq_iff k j s hs
  rw [measure_congr hAE, unitInterval.volume_Ico]
  change ENNReal.ofReal (((j : ℝ) + 1) / k - (j : ℝ) / k) = _
  rw [← sub_div, add_sub_cancel_left, ENNReal.ofReal_div_of_pos hk]
  simp

private theorem found_measurePreserving_freshIndex (k : ℕ) [NeZero k] :
    MeasurePreserving (freshIndex k) (volume : Measure unitInterval)
      (uniformOn (Set.univ : Set (Fin k))) := by
  refine ⟨found_measurable_freshIndex k, Measure.ext_of_singleton fun j => ?_⟩
  rw [Measure.map_apply (found_measurable_freshIndex k) (measurableSet_singleton j),
    found_freshIndex_singleton, uniformOn_univ, Measure.count_singleton, Fintype.card_fin]

theorem measurePreserving_freshIndex_freshTail (k : ℕ) [NeZero k] :
    MeasurePreserving (fun u : Fresh => (freshIndex k (u 0), freshTail u)) freshLaw
      ((uniformOn (Set.univ : Set (Fin k))).prod freshLaw) := by
  have h := found_measurePreserving_freshIndex k
  have hMap : MeasurePreserving (Prod.map (freshIndex k) (id : Fresh → Fresh))
      ((volume : Measure unitInterval).prod freshLaw)
      ((uniformOn (Set.univ : Set (Fin k))).prod freshLaw) := by
    refine ⟨h.measurable.prodMap measurable_id, ?_⟩
    rw [← Measure.map_prod_map _ _ h.measurable measurable_id, h.map_eq, Measure.map_id]
  exact hMap.comp found_measurePreserving_freshHead_freshTail

end FPPCurvature
