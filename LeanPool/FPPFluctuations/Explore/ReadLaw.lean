/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Explore.Defs
public import Mathlib.Probability.ProductMeasure
import LeanPool.FPPFluctuations.Explore.Product

/-! The values gathered by a predictable reading rule have the i.i.d. law.

Attach an independent buffer indexed by time. At each step exchange the selected array coordinate
with the next buffer coordinate. The completed buffer entries record the values read so far. -/

public section

namespace FPPFluctuations.Explore

open MeasureTheory Filter Set

variable {I Ξ : Type*} [MeasurableSpace Ξ]

private def readBuffer (x : I ⊕ ℕ → Ξ) (k : ℕ) : Fin k → Ξ :=
  fun l => x (Sum.inr l.val)

private def readSwap (R : ReadingRule I Ξ) (k : ℕ) (x : I ⊕ ℕ → Ξ) : (I ⊕ ℕ) × (I ⊕ ℕ) :=
  (Sum.inl (R.next k (readBuffer x k)), Sum.inr k)

private noncomputable def readStages (R : ReadingRule I Ξ) :
    ℕ → (I ⊕ ℕ → Ξ) → I ⊕ ℕ → Ξ
  | 0, x => x
  | k + 1, x =>
    let y := readStages R k x
    let p := readSwap R k y
    swapArray p.1 p.2 y

private theorem measurePreserving_readStages [Countable I]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (R : ReadingRule I Ξ) (k : ℕ) :
    MeasurePreserving (readStages R k)
      (Measure.infinitePi fun _ : I ⊕ ℕ => ν) (Measure.infinitePi fun _ : I ⊕ ℕ => ν) := by
  induction k with
  | zero => exact MeasurePreserving.id _
  | succ k ih =>
    have hc (p : (I ⊕ ℕ) × (I ⊕ ℕ)) : MeasurableSet {x | readSwap R k x = p} := by
      have hm : Measurable (fun x : I ⊕ ℕ → Ξ => readBuffer x k) :=
        measurable_pi_iff.mpr fun l => measurable_pi_apply (Sum.inr l.val)
      rcases p with ⟨i | i, j | j⟩
      · simpa only [readSwap, Prod.mk.injEq, Sum.inr_ne_inl, and_false, ofPred_false] using
          (MeasurableSet.empty : MeasurableSet (∅ : Set (I ⊕ ℕ → Ξ)))
      · by_cases hj : k = j
        · simpa only [readSwap, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, hj, and_true] using
            (show MeasurableSet {x | R.next k (readBuffer x k) = i} from
              hm (R.measurableSet_next k i))
        · simpa only [readSwap, Prod.mk.injEq, Sum.inr.injEq, hj, and_false, ofPred_false] using
            (MeasurableSet.empty : MeasurableSet (∅ : Set (I ⊕ ℕ → Ξ)))
      · simpa only [readSwap, Prod.mk.injEq, Sum.inl_ne_inr, false_and, ofPred_false] using
          (MeasurableSet.empty : MeasurableSet (∅ : Set (I ⊕ ℕ → Ξ)))
      · simpa only [readSwap, Prod.mk.injEq, Sum.inl_ne_inr, false_and, ofPred_false] using
          (MeasurableSet.empty : MeasurableSet (∅ : Set (I ⊕ ℕ → Ξ)))
    have hfix (x : I ⊕ ℕ → Ξ) :
        readSwap R k (swapArray (readSwap R k x).1 (readSwap R k x).2 x) =
          readSwap R k x := by
      have hbuf : readBuffer (swapArray (readSwap R k x).1 (readSwap R k x).2 x) k =
          readBuffer x k := by
        funext l
        exact swapArray_apply_of_ne x Sum.inr_ne_inl
          (fun h => l.isLt.ne (Sum.inr.inj h))
      exact congrArg (fun v => (Sum.inl (R.next k v), Sum.inr k)) hbuf
    exact (measurePreserving_array_adaptive_swap ν (readSwap R k) hc hfix).comp ih

private theorem readStages_agree (R : ReadingRule I Ξ) (x : I ⊕ ℕ → Ξ) (k : ℕ) :
    (∀ l < k, readStages R k x (Sum.inr l) = readValues R (fun i => x (Sum.inl i)) l) ∧
    (∀ i, (∀ l < k, i ≠ readIndex R (fun i => x (Sum.inl i)) l) →
      readStages R k x (Sum.inl i) = x (Sum.inl i)) := by
  let W : I → Ξ := fun i => x (Sum.inl i)
  induction k with
  | zero =>
    exact ⟨fun l hl => (Nat.not_lt_zero l hl).elim, fun _ _ => rfl⟩
  | succ k ih =>
    have hbuf : readBuffer (readStages R k x) k = readPrefix R W k :=
      funext fun l => ih.1 l l.isLt
    have hp : readSwap R k (readStages R k x) = (Sum.inl (readIndex R W k), Sum.inr k) := by
      unfold readSwap readIndex
      rw [hbuf]
    constructor
    · intro l hl
      rw [readStages]
      dsimp only
      rw [hp]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hlt | rfl
      · rw [swapArray_apply_of_ne _ Sum.inr_ne_inl (fun h => hlt.ne (Sum.inr.inj h))]
        exact ih.1 l hlt
      · rw [swapArray_apply_right, ih.2 _ (fun j hj => readIndex_ne_of_lt R W hj)]
        exact (readValues_eq R W l).symm
    · intro i hi
      rw [readStages]
      dsimp only
      rw [hp, swapArray_apply_of_ne _ (fun h => hi k (Nat.lt_succ_self k) (Sum.inl.inj h))
        Sum.inl_ne_inr]
      exact ih.2 i (fun l hl => hi l (hl.trans (Nat.lt_succ_self k)))

theorem map_readValues [Countable I] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (R : ReadingRule I Ξ) :
    (Measure.infinitePi fun _ : I => ν).map (readValues R) = Measure.infinitePi fun _ : ℕ => ν := by
  let μ := Measure.infinitePi fun _ : I ⊕ ℕ => ν
  let old : (I ⊕ ℕ → Ξ) → I → Ξ := fun x i => x (Sum.inl i)
  let buffer : (I ⊕ ℕ → Ξ) → ℕ → Ξ := fun x l => x (Sum.inr l)
  have hold : MeasurePreserving old μ (Measure.infinitePi fun _ : I => ν) :=
    measurePreserving_array_project ν Sum.inl Sum.inl_injective
  have hbuffer : MeasurePreserving buffer μ (Measure.infinitePi fun _ : ℕ => ν) :=
    measurePreserving_array_project ν Sum.inr Sum.inr_injective
  have hg := measurePreserving_array_of_stabilizes μ ν
    (fun n => buffer ∘ readStages R n) (readValues R ∘ old)
    (fun n => hbuffer.comp (measurePreserving_readStages ν R n))
    (fun x l => (eventually_gt_atTop l).mono fun n hn => (readStages_agree R x n).1 l hn)
  rw [← hold.map_eq, Measure.map_map (measurable_readValues R) hold.measurable]
  exact hg.map_eq

end FPPFluctuations.Explore
