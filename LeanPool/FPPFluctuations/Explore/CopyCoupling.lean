/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Explore.Defs
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import LeanPool.FPPFluctuations.Explore.Product

/-! A copy coupling by predictable swaps between old and prospective new coordinates.

At a fresh destination, exchange the selected old coordinate with the corresponding coordinate in
a working copy of the prospective new array. At a repeated destination, retain the original value
at the selected old coordinate. The new marginal is the initial prospective array. -/

public section

namespace FPPFluctuations.Explore

open MeasureTheory Set Filter

noncomputable section

variable {I Ξ : Type*} [MeasurableSpace Ξ]

private def oldPart (x : I ⊕ I → Ξ) (i : I) : Ξ := x (Sum.inl i)

private def newPart (x : I ⊕ I → Ξ) (i : I) : Ξ := x (Sum.inr i)

private theorem measurable_oldPart : Measurable (oldPart (I := I) (Ξ := Ξ)) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (Sum.inl i)

variable (R : ReadingRule I Ξ) (D : (k : ℕ) → (Fin k → Ξ) → I)

private def destination (W : I → Ξ) (k : ℕ) : I := D k (readPrefix R W k)

private def freshDestination (W : I → Ξ) (k : ℕ) : Prop :=
  ∀ l < k, destination R D W l ≠ destination R D W k

private noncomputable def copyChoice (k : ℕ) (x : I ⊕ I → Ξ) : (I ⊕ I) × (I ⊕ I) := by
  classical
  exact
    let a := Sum.inl (readIndex R (oldPart x) k)
    (a, if freshDestination R D (oldPart x) k
      then Sum.inr (destination R D (oldPart x) k) else a)

private def copyStep (k : ℕ) (x : I ⊕ I → Ξ) : I ⊕ I → Ξ :=
  swapArray (copyChoice R D k x).1 (copyChoice R D k x).2 x

private def copyStages : ℕ → (I ⊕ I → Ξ) → I ⊕ I → Ξ
  | 0, x => x
  | k + 1, x => copyStep R D k (copyStages k x)

private theorem copyStep_apply_old_of_ne (k : ℕ) (x : I ⊕ I → Ξ) {i : I}
    (hi : i ≠ readIndex R (oldPart x) k) :
    oldPart (copyStep R D k x) i = oldPart x i := by
  classical
  unfold copyStep copyChoice oldPart
  dsimp only
  split_ifs
  · exact swapArray_apply_of_ne x (fun h => hi (Sum.inl.inj h)) Sum.inl_ne_inr
  · exact swapArray_apply_of_ne x (fun h => hi (Sum.inl.inj h)) (fun h => hi (Sum.inl.inj h))

private theorem copyStep_apply_new_of_ne (k : ℕ) (x : I ⊕ I → Ξ) {i : I}
    (hi : i ≠ destination R D (oldPart x) k) :
    newPart (copyStep R D k x) i = newPart x i := by
  classical
  unfold copyStep copyChoice newPart
  dsimp only
  split_ifs
  · exact swapArray_apply_of_ne x Sum.inr_ne_inl (fun h => hi (Sum.inr.inj h))
  · exact swapArray_apply_of_ne x Sum.inr_ne_inl Sum.inr_ne_inl

private theorem copyStep_apply_old_of_fresh (k : ℕ) (x : I ⊕ I → Ξ)
    (h : freshDestination R D (oldPart x) k) :
    oldPart (copyStep R D k x) (readIndex R (oldPart x) k) =
      newPart x (destination R D (oldPart x) k) := by
  unfold copyStep copyChoice oldPart newPart at *
  dsimp only
  rw [ite_eq_left h, swapArray_apply_left]

/-- Performing a swap leaves the history used to choose it unchanged. -/
private theorem readPrefix_copyStep (x : I ⊕ I → Ξ) {l k : ℕ} (hl : l ≤ k) :
    readPrefix R (oldPart (copyStep R D k x)) l = readPrefix R (oldPart x) l := by
  apply readPrefix_congr
  intro j hj
  exact copyStep_apply_old_of_ne R D k x
    (Ne.symm (readIndex_ne_of_lt R (oldPart x) (hj.trans_le hl)))

private theorem copyChoice_copyStep (x : I ⊕ I → Ξ) (k : ℕ) :
    copyChoice R D k (copyStep R D k x) = copyChoice R D k x := by
  classical
  have hd (l : ℕ) (hl : l ≤ k) :
      destination R D (oldPart (copyStep R D k x)) l = destination R D (oldPart x) l :=
    congrArg (D l) (readPrefix_copyStep R D x hl)
  have hf : freshDestination R D (oldPart (copyStep R D k x)) k =
      freshDestination R D (oldPart x) k := by
    unfold freshDestination
    simp only [hd k le_rfl]
    exact propext (forall_congr' fun l => forall_congr' fun hl => by rw [hd l hl.le])
  unfold copyChoice
  dsimp only
  rw [hf, hd k le_rfl]
  exact congrArg (fun v =>
      (Sum.inl (R.next k v), if freshDestination R D (oldPart x) k
        then Sum.inr (destination R D (oldPart x) k) else Sum.inl (R.next k v)))
    (readPrefix_copyStep R D x le_rfl)

private theorem measurableSet_destination [Countable I]
    (hD : ∀ k i, MeasurableSet {v : Fin k → Ξ | D k v = i}) (k : ℕ) (i : I) :
    MeasurableSet {W | destination R D W k = i} :=
  measurable_readPrefix R k (hD k i)

private theorem measurableSet_freshDestination [Countable I]
    (hD : ∀ k i, MeasurableSet {v : Fin k → Ξ | D k v = i}) (k : ℕ) :
    MeasurableSet {W | freshDestination R D W k} := by
  let _ : MeasurableSpace I := ⊤
  have hd (l : ℕ) : Measurable (fun W => destination R D W l) :=
    measurable_to_countable' (measurableSet_destination R D hD l)
  have he : {W | freshDestination R D W k} =
      ⋂ l : Fin k, {W | destination R D W l ≠ destination R D W k} := by
    ext W
    simp only [mem_iInter, mem_ofPred_eq, freshDestination, Fin.forall_iff]
  rw [he]
  exact MeasurableSet.iInter fun l => (measurableSet_eq_fun (hd l) (hd k)).compl

private theorem measurableSet_copyChoice [Countable I]
    (hD : ∀ k i, MeasurableSet {v : Fin k → Ξ | D k v = i}) (k : ℕ) (p : (I ⊕ I) × (I ⊕ I)) :
    MeasurableSet {x | copyChoice R D k x = p} := by
  classical
  let _ : MeasurableSpace I := ⊤
  have ho : Measurable (fun x : I ⊕ I → Ξ => readIndex R (oldPart x) k) :=
    (measurable_to_countable' (measurableSet_readIndex R k)).comp measurable_oldPart
  have hd : Measurable (fun x : I ⊕ I → Ξ => destination R D (oldPart x) k) :=
    (measurable_to_countable' (measurableSet_destination R D hD k)).comp measurable_oldPart
  have hf : MeasurableSet {x | freshDestination R D (oldPart x) k} :=
    measurable_oldPart (measurableSet_freshDestination R D hD k)
  have hleft := (measurable_inl : Measurable (Sum.inl : I → I ⊕ I)).comp ho
  have hright := (measurable_inr : Measurable (Sum.inr : I → I ⊕ I)).comp hd
  have hm : Measurable (copyChoice R D k) :=
    hleft.prodMk (Measurable.ite hf hright hleft)
  have hsingle (a : I ⊕ I) : MeasurableSet ({a} : Set (I ⊕ I)) := by
    cases a with
    | inl i => simpa only [Set.image_singleton] using (measurableSet_singleton i).inl_image
    | inr i => simpa only [Set.image_singleton] using (measurableSet_singleton i).inr_image
  exact hm (Set.singleton_prod_singleton ▸ (hsingle p.1).prod (hsingle p.2))

private theorem measurePreserving_copyStages [Countable I] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] (hD : ∀ k i, MeasurableSet {v : Fin k → Ξ | D k v = i})
    (k : ℕ) :
    MeasurePreserving (copyStages R D k)
      (Measure.infinitePi fun _ : I ⊕ I => ν) (Measure.infinitePi fun _ : I ⊕ I => ν) := by
  induction k with
  | zero => exact MeasurePreserving.id _
  | succ k ih =>
    exact (measurePreserving_array_adaptive_swap ν (copyChoice R D k)
      (measurableSet_copyChoice R D hD k) (fun x => copyChoice_copyStep R D x k)).comp ih

private theorem readPrefix_copyStages (x : I ⊕ I → Ξ) {l n : ℕ} (hl : l ≤ n) :
    readPrefix R (oldPart (copyStages R D n x)) l =
      readPrefix R (oldPart (copyStages R D l x)) l := by
  induction n, hl using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [copyStages, readPrefix_copyStep R D _ hn, ih]

private def copiedIndex (x : I ⊕ I → Ξ) (k : ℕ) : I :=
  readIndex R (oldPart (copyStages R D k x)) k

private theorem copiedIndex_eq (x : I ⊕ I → Ξ) {l n : ℕ} (hl : l ≤ n) :
    readIndex R (oldPart (copyStages R D n x)) l = copiedIndex R D x l :=
  congrArg (R.next l) (readPrefix_copyStages R D x hl)

private theorem copiedIndex_injective (x : I ⊕ I → Ξ) :
    Function.Injective (copiedIndex R D x) := by
  intro l k he
  rcases lt_trichotomy l k with h | h | h
  · exact (readIndex_ne_of_lt R (oldPart (copyStages R D k x)) h
      (he.symm.trans (copiedIndex_eq R D x h.le).symm)).elim
  · exact h
  · exact (readIndex_ne_of_lt R (oldPart (copyStages R D l x)) h
      (he.trans (copiedIndex_eq R D x h.le).symm)).elim

private theorem oldPart_copyStages_stable (x : I ⊕ I → Ξ) (i : I) {m n : ℕ} (hmn : m ≤ n)
    (h : ∀ k, m ≤ k → k < n → i ≠ copiedIndex R D x k) :
    oldPart (copyStages R D n x) i = oldPart (copyStages R D m x) i := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [copyStages, copyStep_apply_old_of_ne R D n _ (h n hn (Nat.lt_succ_self n))]
    exact ih fun k hk hkn => h k hk (hkn.trans (Nat.lt_succ_self n))

/-- The final old array takes the value just after its coordinate's visit, or the initial value
when the coordinate is never visited. -/
private noncomputable def copiedOld (x : I ⊕ I → Ξ) (i : I) : Ξ := by
  classical
  exact if h : ∃ k, copiedIndex R D x k = i
    then oldPart (copyStages R D (Nat.find h + 1) x) i else oldPart x i

private theorem copiedOld_eq (x : I ⊕ I → Ξ) (k : ℕ) :
    copiedOld R D x (copiedIndex R D x k) =
      oldPart (copyStages R D (k + 1) x) (copiedIndex R D x k) := by
  classical
  let h : ∃ l, copiedIndex R D x l = copiedIndex R D x k := ⟨k, rfl⟩
  unfold copiedOld
  rw [dite_eq_left h, copiedIndex_injective R D x (Nat.find_spec h)]

private theorem oldPart_copyStages_eventually (x : I ⊕ I → Ξ) (i : I) :
    ∀ᶠ n in atTop, oldPart (copyStages R D n x) i = copiedOld R D x i := by
  classical
  by_cases h : ∃ k, copiedIndex R D x k = i
  · obtain ⟨k, rfl⟩ := h
    refine (eventually_ge_atTop (k + 1)).mono fun n hn => ?_
    rw [copiedOld_eq]
    exact oldPart_copyStages_stable R D x _ hn fun l hl _ he =>
      (Nat.ne_of_lt (Nat.lt_of_succ_le hl)) (copiedIndex_injective R D x he)
  · refine Eventually.of_forall fun n => ?_
    rw [copiedOld, dite_eq_right h]
    exact oldPart_copyStages_stable R D x i (Nat.zero_le n) fun l _ _ he => h ⟨l, he.symm⟩

private theorem readPrefix_copiedOld (x : I ⊕ I → Ξ) (k : ℕ) :
    readPrefix R (copiedOld R D x) k = readPrefix R (oldPart (copyStages R D k x)) k := by
  apply readPrefix_congr
  intro l hl
  rw [copiedIndex_eq R D x hl.le, copiedOld_eq]
  symm
  exact oldPart_copyStages_stable R D x _ (Nat.succ_le_of_lt hl) fun j hj _ he =>
    (Nat.ne_of_lt (Nat.lt_of_succ_le hj)) (copiedIndex_injective R D x he)

private theorem newPart_copyStages_of_unused (x : I ⊕ I → Ξ) (k : ℕ) (i : I)
    (h : ∀ l < k, destination R D (oldPart (copyStages R D k x)) l ≠ i) :
    newPart (copyStages R D k x) i = newPart x i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hd (l : ℕ) (hl : l ≤ k) :
        destination R D (oldPart (copyStages R D (k + 1) x)) l =
          destination R D (oldPart (copyStages R D k x)) l :=
      congrArg (D l) (readPrefix_copyStep R D (copyStages R D k x) hl)
    rw [copyStages, copyStep_apply_new_of_ne R D k _]
    · exact ih fun l hl => (hd l hl.le) ▸ h l (hl.trans (Nat.lt_succ_self k))
    · exact Ne.symm ((hd k le_rfl) ▸ h k (Nat.lt_succ_self k))

private theorem copiedOld_agree (x : I ⊕ I → Ξ) (k : ℕ)
    (h : freshDestination R D (copiedOld R D x) k) :
    newPart x (destination R D (copiedOld R D x) k) =
      copiedOld R D x (readIndex R (copiedOld R D x) k) := by
  have hd (l : ℕ) (hl : l ≤ k) :
      destination R D (copiedOld R D x) l =
        destination R D (oldPart (copyStages R D k x)) l :=
    congrArg (D l) ((readPrefix_copiedOld R D x l).trans (readPrefix_copyStages R D x hl).symm)
  have hi : readIndex R (copiedOld R D x) k = copiedIndex R D x k :=
    congrArg (R.next k) (readPrefix_copiedOld R D x k)
  have hf : freshDestination R D (oldPart (copyStages R D k x)) k := by
    intro l hl
    rw [← hd l hl.le, ← hd k le_rfl]
    exact h l hl
  rw [hi, hd k le_rfl, copiedOld_eq, copyStages, copiedIndex, copyStep_apply_old_of_fresh R D k _
  hf,
    newPart_copyStages_of_unused R D x k _ hf]

theorem exists_copy_coupling [Countable I] [StandardBorelSpace Ξ] (ν : Measure Ξ)
[IsProbabilityMeasure ν]
    (sel : (k : ℕ) → (Fin k → Ξ) → I × I)
    (hmeas : ∀ k p, MeasurableSet {v : Fin k → Ξ | sel k v = p})
    (hfresh : ∀ (k : ℕ) (v : Fin k → Ξ) (j : Fin k),
      (sel k v).1 ≠ (sel j (fun l => v (Fin.castLE (le_of_lt j.isLt) l))).1) :
    ∃ π : Measure ((I → Ξ) × (I → Ξ)),
      π.map Prod.fst = Measure.infinitePi (fun _ : I => ν) ∧
      π.map Prod.snd = Measure.infinitePi (fun _ : I => ν) ∧
      ∀ᵐ q ∂π, ∀ k,
        (∀ l < k, (sel l (readPrefix (oldRule sel hmeas hfresh) q.1 l)).2 ≠
          (sel k (readPrefix (oldRule sel hmeas hfresh) q.1 k)).2) →
        q.2 (sel k (readPrefix (oldRule sel hmeas hfresh) q.1 k)).2 =
          q.1 (sel k (readPrefix (oldRule sel hmeas hfresh) q.1 k)).1 := by
  let R := oldRule sel hmeas hfresh
  let D (k : ℕ) (v : Fin k → Ξ) := (sel k v).2
  have hD (k : ℕ) (i : I) : MeasurableSet {v : Fin k → Ξ | D k v = i} := by
    have he : {v : Fin k → Ξ | D k v = i} = ⋃ j : I, {v : Fin k → Ξ | sel k v = (j, i)} := by
      ext v
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨fun h => ⟨(sel k v).1, Prod.ext rfl h⟩, fun ⟨_, h⟩ => congrArg Prod.snd h⟩
    rw [he]
    exact MeasurableSet.iUnion fun j => hmeas k (j, i)
  let μ := Measure.infinitePi fun _ : I ⊕ I => ν
  have hold : MeasurePreserving (oldPart (I := I) (Ξ := Ξ)) μ
      (Measure.infinitePi fun _ : I => ν) :=
    measurePreserving_array_project ν Sum.inl Sum.inl_injective
  have hnew : MeasurePreserving (newPart (I := I) (Ξ := Ξ)) μ
      (Measure.infinitePi fun _ : I => ν) :=
    measurePreserving_array_project ν Sum.inr Sum.inr_injective
  have hcopied := measurePreserving_array_of_stabilizes μ ν
    (fun n => oldPart ∘ copyStages R D n) (copiedOld R D)
    (fun n => hold.comp (measurePreserving_copyStages R D ν hD n))
    (oldPart_copyStages_eventually R D)
  let pair (x : I ⊕ I → Ξ) := (copiedOld R D x, newPart x)
  have hm : Measurable pair := hcopied.measurable.prodMk hnew.measurable
  refine ⟨μ.map pair, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hm]
    exact hcopied.map_eq
  · rw [Measure.map_map measurable_snd hm]
    exact hnew.map_eq
  · have hdest (k : ℕ) (i : I) : MeasurableSet {q : (I → Ξ) × (I → Ξ) |
        destination R D q.1 k = i} :=
      measurable_fst (measurableSet_destination R D hD k i)
    have hindex (k : ℕ) (i : I) : MeasurableSet {q : (I → Ξ) × (I → Ξ) |
        readIndex R q.1 k = i} :=
      measurable_fst (measurableSet_readIndex R k i)
    have hcond (k : ℕ) : MeasurableSet {q : (I → Ξ) × (I → Ξ) |
        freshDestination R D q.1 k} :=
      measurable_fst (measurableSet_freshDestination R D hD k)
    have heq (k : ℕ) : MeasurableSet {q : (I → Ξ) × (I → Ξ) |
        q.2 (destination R D q.1 k) = q.1 (readIndex R q.1 k)} :=
      measurableSet_eq_fun
        (measurable_countable_choice (fun q : (I → Ξ) × (I → Ξ) => destination R D q.1 k) (fun i q
        => q.2 i)
          (hdest k) fun i => (measurable_pi_apply i).comp measurable_snd)
        (measurable_countable_choice (fun q : (I → Ξ) × (I → Ξ) => readIndex R q.1 k) (fun i q =>
        q.1 i)
          (hindex k) fun i => (measurable_pi_apply i).comp measurable_fst)
    have hp : MeasurableSet {q : (I → Ξ) × (I → Ξ) | ∀ k, freshDestination R D q.1 k →
        q.2 (destination R D q.1 k) = q.1 (readIndex R q.1 k)} := by
      simp only [Set.ofPred_forall, imp_iff_not_or, Set.ofPred_or]
      exact MeasurableSet.iInter fun k => (hcond k).compl.union (heq k)
    exact (ae_map_iff hm.aemeasurable hp).2
      (Eventually.of_forall fun x k => copiedOld_agree R D x k)

end

end FPPFluctuations.Explore
