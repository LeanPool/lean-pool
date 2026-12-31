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
import Mathlib.Data.Finset.Sum

/-! Predictable copy into an independent array. Each step swaps the unread source with its
destination on the first request. The source prefix and previously filled destinations
are unchanged by the swap. -/

public section

namespace FPPLattice

open MeasureTheory Set Filter FPPFluctuations.Explore

noncomputable section

variable {I J Ξ : Type*} [MeasurableSpace Ξ]

/-- At each destination, record the source of its earliest request. -/
@[expose] def powFirstCopy (source dest : ℕ → J) (d : J) : Option J := by
  classical
  exact if h : ∃ k, dest k = d then some (source (Nat.find h)) else none

theorem powFirstCopy_eq_some_iff (source dest : ℕ → J) (d e : J) :
    powFirstCopy source dest d = some e ↔
      ∃ k, dest k = d ∧ source k = e ∧ ∀ l < k, dest l ≠ d := by
  classical
  by_cases h : ∃ k, dest k = d
  · rw [powFirstCopy, dite_eq_left h, Option.some.injEq]
    constructor
    · intro he
      exact ⟨Nat.find h, Nat.find_spec h, he, fun l hl => Nat.find_min h hl⟩
    · rintro ⟨k, hk, he, hmin⟩
      have hfind : Nat.find h = k := le_antisymm (Nat.find_min' h hk)
        (le_of_not_gt fun hlt => hmin _ hlt (Nat.find_spec h))
      rwa [hfind]
  · rw [powFirstCopy, dite_eq_right h]
    simp only [reduceCtorEq, false_iff]
    rintro ⟨k, hk, _, _⟩
    exact h ⟨k, hk⟩

private def copyJoin (z : (J → Ξ) × (J → Ξ)) : J ⊕ J → Ξ :=
  Sum.elim z.1 z.2

private theorem measurePreserving_copyJoin (ν : Measure Ξ) [IsProbabilityMeasure ν] :
    MeasurePreserving (copyJoin (J := J) (Ξ := Ξ))
      ((Measure.infinitePi fun _ : J => ν).prod (Measure.infinitePi fun _ : J => ν))
      (Measure.infinitePi fun _ : J ⊕ J => ν) := by
  classical
  have hm : Measurable (copyJoin (J := J) (Ξ := Ξ)) := by
    refine measurable_pi_iff.mpr fun i => ?_
    cases i with
    | inl j => exact (measurable_pi_apply j).comp measurable_fst
    | inr j => exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have hpre : copyJoin ⁻¹' Set.pi (s : Set (J ⊕ J)) t =
      Set.pi (s.toLeft : Set J) (fun j => t (.inl j)) ×ˢ
        Set.pi (s.toRight : Set J) (fun j => t (.inr j)) := by
    ext z
    constructor
    · intro hz
      exact ⟨fun j hj => hz _ (Finset.mem_toLeft.mp hj),
        fun j hj => hz _ (Finset.mem_toRight.mp hj)⟩
    · rintro ⟨hleft, hright⟩ (j | j) hj
      · exact hleft j (Finset.mem_toLeft.mpr hj)
      · exact hright j (Finset.mem_toRight.mpr hj)
  rw [Measure.map_apply hm (.pi s.countable_toSet ht), hpre, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun j hj => ht (.inl j) (Finset.mem_toLeft.mp hj)),
    Measure.infinitePi_pi _ (fun j hj => ht (.inr j) (Finset.mem_toRight.mp hj))]
  calc
    _ = ∏ i ∈ s.toLeft.disjSum s.toRight, ν (t i) :=
      (Finset.prod_disjSum s.toLeft s.toRight (fun i => ν (t i))).symm
    _ = _ := by rw [Finset.toLeft_disjSum_toRight]

variable (R : ReadingRule I Ξ) (emb : I ↪ J) (D : (k : ℕ) → (Fin k → Ξ) → J)

private def copyOld (x : J ⊕ J → Ξ) (i : I) : Ξ := x (Sum.inl (emb i))

private def copyDest (W : I → Ξ) (k : ℕ) : J := D k (readPrefix R W k)

private def copyFresh (W : I → Ξ) (k : ℕ) : Prop :=
  ∀ l < k, copyDest R D W l ≠ copyDest R D W k

private def copySwapChoice (k : ℕ) (x : J ⊕ J → Ξ) : (J ⊕ J) × (J ⊕ J) := by
  classical
  exact
    let a := Sum.inl (emb (readIndex R (copyOld emb x) k))
    (a, if copyFresh R D (copyOld emb x) k
      then Sum.inr (copyDest R D (copyOld emb x) k) else a)

private def copySwap (k : ℕ) (x : J ⊕ J → Ξ) : J ⊕ J → Ξ :=
  swapArray (copySwapChoice R emb D k x).1 (copySwapChoice R emb D k x).2 x

private theorem copySwap_apply_left_of_ne (k : ℕ) (x : J ⊕ J → Ξ) {i : J}
    (hi : i ≠ emb (readIndex R (copyOld emb x) k)) :
    copySwap R emb D k x (.inl i) = x (.inl i) := by
  classical
  unfold copySwap copySwapChoice
  dsimp only
  have hne : Sum.inl (α := J) (β := J) i ≠ .inl (emb (readIndex R (copyOld emb x) k)) :=
    fun h => hi (Sum.inl.inj h)
  split_ifs
  · exact swapArray_apply_of_ne x hne Sum.inl_ne_inr
  · exact swapArray_apply_of_ne x hne hne

private theorem copySwap_apply_new_of_ne (k : ℕ) (x : J ⊕ J → Ξ) {d : J}
    (hd : d ≠ copyDest R D (copyOld emb x) k) :
    copySwap R emb D k x (.inr d) = x (.inr d) := by
  classical
  unfold copySwap copySwapChoice
  dsimp only
  split_ifs
  · exact swapArray_apply_of_ne x Sum.inr_ne_inl (fun h => hd (Sum.inr.inj h))
  · exact swapArray_apply_of_ne x Sum.inr_ne_inl Sum.inr_ne_inl

private theorem copySwap_apply_new_of_repeated (k : ℕ) (x : J ⊕ J → Ξ) (d : J)
    (h : ¬copyFresh R D (copyOld emb x) k) :
    copySwap R emb D k x (.inr d) = x (.inr d) := by
  unfold copySwap copySwapChoice
  dsimp only
  rw [ite_eq_right h]
  exact swapArray_apply_of_ne x Sum.inr_ne_inl Sum.inr_ne_inl

private theorem copySwap_apply_old_of_fresh (k : ℕ) (x : J ⊕ J → Ξ)
    (h : copyFresh R D (copyOld emb x) k) :
    copyOld emb (copySwap R emb D k x) (readIndex R (copyOld emb x) k) =
      x (.inr (copyDest R D (copyOld emb x) k)) := by
  unfold copyOld copySwap copySwapChoice
  dsimp only
  rw [ite_eq_left h]
  exact swapArray_apply_left _ _ x

private theorem readPrefix_copySwap (x : J ⊕ J → Ξ) {l k : ℕ} (hl : l ≤ k) :
    readPrefix R (copyOld emb (copySwap R emb D k x)) l = readPrefix R (copyOld emb x) l := by
  apply readPrefix_congr
  intro j hj
  exact copySwap_apply_left_of_ne R emb D k x fun he =>
    readIndex_ne_of_lt R (copyOld emb x) (hj.trans_le hl) (emb.injective he.symm)

private theorem copySwapChoice_copySwap (x : J ⊕ J → Ξ) (k : ℕ) :
    copySwapChoice R emb D k (copySwap R emb D k x) = copySwapChoice R emb D k x := by
  classical
  have hd (l : ℕ) (hl : l ≤ k) :
      copyDest R D (copyOld emb (copySwap R emb D k x)) l = copyDest R D (copyOld emb x) l :=
    congrArg (D l) (readPrefix_copySwap R emb D x hl)
  have hf : copyFresh R D (copyOld emb (copySwap R emb D k x)) k =
      copyFresh R D (copyOld emb x) k := by
    unfold copyFresh
    simp only [hd k le_rfl]
    exact propext (forall_congr' fun l => forall_congr' fun hl => by rw [hd l hl.le])
  unfold copySwapChoice
  dsimp only
  rw [hf, hd k le_rfl]
  exact congrArg (fun v =>
      (Sum.inl (emb (R.next k v)), if copyFresh R D (copyOld emb x) k
        then Sum.inr (copyDest R D (copyOld emb x) k) else Sum.inl (emb (R.next k v))))
    (readPrefix_copySwap R emb D x le_rfl)

private theorem measurableSet_copySwapChoice [Countable I] [Countable J]
    (hD : ∀ k j, MeasurableSet {v : Fin k → Ξ | D k v = j})
    (k : ℕ) (p : (J ⊕ J) × (J ⊕ J)) :
    MeasurableSet {x | copySwapChoice R emb D k x = p} := by
  classical
  let _ : MeasurableSpace I := ⊤
  let _ : MeasurableSpace J := ⊤
  have ho : Measurable (copyOld (Ξ := Ξ) emb) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (Sum.inl (emb i))
  have hi : Measurable (fun x : J ⊕ J → Ξ => readIndex R (copyOld emb x) k) :=
    (measurable_to_countable' (measurableSet_readIndex R k)).comp ho
  have hd (l : ℕ) : Measurable (fun x : J ⊕ J → Ξ => copyDest R D (copyOld emb x) l) :=
    measurable_to_countable' fun j => ho (measurable_readPrefix R l (hD l j))
  have hf : MeasurableSet {x | copyFresh R D (copyOld emb x) k} := by
    have he : {x | copyFresh R D (copyOld emb x) k} =
        ⋂ l : Fin k, {x | copyDest R D (copyOld emb x) l ≠ copyDest R D (copyOld emb x) k} := by
      ext x
      simp only [mem_iInter, mem_ofPred_eq, copyFresh, Fin.forall_iff]
    rw [he]
    exact MeasurableSet.iInter fun l => (measurableSet_eq_fun (hd l) (hd k)).compl
  have he : Measurable (emb : I → J) := measurable_of_countable _
  have hleft := (measurable_inl : Measurable (Sum.inl : J → J ⊕ J)).comp (he.comp hi)
  have hright := (measurable_inr : Measurable (Sum.inr : J → J ⊕ J)).comp (hd k)
  have hm : Measurable (copySwapChoice R emb D k) :=
    hleft.prodMk (Measurable.ite hf hright hleft)
  have hsingle (a : J ⊕ J) : MeasurableSet ({a} : Set (J ⊕ J)) := by
    cases a with
    | inl i => simpa only [Set.image_singleton] using (measurableSet_singleton i).inl_image
    | inr i => simpa only [Set.image_singleton] using (measurableSet_singleton i).inr_image
  exact hm (Set.singleton_prod_singleton ▸ (hsingle p.1).prod (hsingle p.2))

private def copyStages : ℕ → (J ⊕ J → Ξ) → J ⊕ J → Ξ
  | 0, x => x
  | k + 1, x => copySwap R emb D k (copyStages k x)

private theorem measurePreserving_copyStages [Countable I] [Countable J] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] (hD : ∀ k j, MeasurableSet {v : Fin k → Ξ | D k v = j})
    (k : ℕ) :
    MeasurePreserving (copyStages R emb D k)
      (Measure.infinitePi fun _ : J ⊕ J => ν) (Measure.infinitePi fun _ : J ⊕ J => ν) := by
  induction k with
  | zero => exact MeasurePreserving.id _
  | succ k ih =>
    exact (measurePreserving_array_adaptive_swap ν (copySwapChoice R emb D k)
      (measurableSet_copySwapChoice R emb D hD k) (fun x => copySwapChoice_copySwap R emb D x
        k)).comp ih

private theorem readPrefix_copyStages (x : J ⊕ J → Ξ) {l n : ℕ} (hl : l ≤ n) :
    readPrefix R (copyOld emb (copyStages R emb D n x)) l =
      readPrefix R (copyOld emb (copyStages R emb D l x)) l := by
  induction n, hl using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [copyStages, readPrefix_copySwap R emb D _ hn, ih]

private def copyVisit (x : J ⊕ J → Ξ) (k : ℕ) : I :=
  readIndex R (copyOld emb (copyStages R emb D k x)) k

private def copyRequest (x : J ⊕ J → Ξ) (k : ℕ) : J :=
  copyDest R D (copyOld emb (copyStages R emb D k x)) k

private theorem copyVisit_eq (x : J ⊕ J → Ξ) {l n : ℕ} (hl : l ≤ n) :
    readIndex R (copyOld emb (copyStages R emb D n x)) l = copyVisit R emb D x l :=
  congrArg (R.next l) (readPrefix_copyStages R emb D x hl)

private theorem copyRequest_eq (x : J ⊕ J → Ξ) {l n : ℕ} (hl : l ≤ n) :
    copyDest R D (copyOld emb (copyStages R emb D n x)) l = copyRequest R emb D x l :=
  congrArg (D l) (readPrefix_copyStages R emb D x hl)

private theorem copyVisit_injective (x : J ⊕ J → Ξ) :
    Function.Injective (copyVisit R emb D x) := by
  suffices ∀ l k, l < k → copyVisit R emb D x k ≠ copyVisit R emb D x l by
    intro l k he
    rcases lt_trichotomy l k with h | h | h
    · exact (this l k h he.symm).elim
    · exact h
    · exact (this k l h he).elim
  intro l k hl
  rw [← copyVisit_eq R emb D x hl.le]
  exact readIndex_ne_of_lt R (copyOld emb (copyStages R emb D k x)) hl

private theorem copyStages_left_stable (x : J ⊕ J → Ξ) (i : J) {m n : ℕ} (hmn : m ≤ n)
    (h : ∀ k, m ≤ k → k < n → i ≠ emb (copyVisit R emb D x k)) :
    copyStages R emb D n x (.inl i) = copyStages R emb D m x (.inl i) := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [copyStages, copySwap_apply_left_of_ne R emb D n _ (h n hn (Nat.lt_succ_self n))]
    exact ih fun k hk hkn => h k hk (hkn.trans (Nat.lt_succ_self n))

private theorem copyStages_right_unused (x : J ⊕ J → Ξ) (d : J) (n : ℕ)
    (h : ∀ l < n, copyRequest R emb D x l ≠ d) :
    copyStages R emb D n x (.inr d) = x (.inr d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copyStages, copySwap_apply_new_of_ne R emb D n _
      (Ne.symm (h n (Nat.lt_succ_self n)))]
    exact ih fun l hl => h l (hl.trans (Nat.lt_succ_self n))

private theorem copyStages_right_stable (x : J ⊕ J → Ξ) {l n : ℕ} (hl : l < n) :
    copyStages R emb D n x (.inr (copyRequest R emb D x l)) =
      copyStages R emb D (l + 1) x (.inr (copyRequest R emb D x l)) := by
  induction n, (Nat.succ_le_of_lt hl) using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [copyStages]
    by_cases h : copyRequest R emb D x l = copyRequest R emb D x n
    · rw [copySwap_apply_new_of_repeated R emb D n _ _]
      · exact ih (Nat.lt_of_succ_le hn)
      · intro hf
        have hln : l < n := Nat.lt_of_succ_le hn
        exact hf l hln ((copyRequest_eq R emb D x hln.le).trans h)
    · rw [copySwap_apply_new_of_ne R emb D n _ h]
      exact ih (Nat.lt_of_succ_le hn)

/-- The limit takes the coordinate's value just after its only source visit or its first destination
visit, and keeps the initial value if there is no visit. -/
private def copyFinish (x : J ⊕ J → Ξ) : J ⊕ J → Ξ := by
  classical
  exact Sum.elim
    (fun i => if h : ∃ k, emb (copyVisit R emb D x k) = i
      then copyStages R emb D (Nat.find h + 1) x (.inl i) else x (.inl i))
    (fun d => if h : ∃ k, copyRequest R emb D x k = d
      then copyStages R emb D (Nat.find h + 1) x (.inr d) else x (.inr d))

private theorem copyFinish_left (x : J ⊕ J → Ξ) (k : ℕ) :
    copyOld emb (copyFinish R emb D x) (copyVisit R emb D x k) =
      copyOld emb (copyStages R emb D (k + 1) x) (copyVisit R emb D x k) := by
  classical
  let h : ∃ l, emb (copyVisit R emb D x l) = emb (copyVisit R emb D x k) := ⟨k, rfl⟩
  have he : Nat.find h = k := copyVisit_injective R emb D x (emb.injective (Nat.find_spec h))
  unfold copyOld copyFinish
  dsimp only [Sum.elim_inl]
  rw [dite_eq_left h, he]

private theorem copyFinish_eventually (x : J ⊕ J → Ξ) (i : J ⊕ J) :
    ∀ᶠ n in atTop, copyStages R emb D n x i = copyFinish R emb D x i := by
  classical
  cases i with
  | inl i =>
    by_cases h : ∃ k, emb (copyVisit R emb D x k) = i
    · obtain ⟨k, rfl⟩ := h
      refine (eventually_ge_atTop (k + 1)).mono fun n hn => ?_
      change copyStages R emb D n x (.inl (emb (copyVisit R emb D x k))) =
        copyOld emb (copyFinish R emb D x) (copyVisit R emb D x k)
      rw [copyFinish_left R emb D x k]
      exact copyStages_left_stable R emb D x _ hn fun l hl _ he =>
        (Nat.ne_of_lt (Nat.lt_of_succ_le hl))
          (copyVisit_injective R emb D x (emb.injective he))
    · refine Eventually.of_forall fun n => ?_
      change _ = (if h : ∃ k, emb (copyVisit R emb D x k) = i
        then copyStages R emb D (Nat.find h + 1) x (.inl i) else x (.inl i))
      rw [dite_eq_right h]
      exact copyStages_left_stable R emb D x i (Nat.zero_le n) fun k _ _ he => h ⟨k, he.symm⟩
  | inr d =>
    by_cases h : ∃ k, copyRequest R emb D x k = d
    · refine (eventually_ge_atTop (Nat.find h + 1)).mono fun n hn => ?_
      change _ = (if h : ∃ k, copyRequest R emb D x k = d
        then copyStages R emb D (Nat.find h + 1) x (.inr d) else x (.inr d))
      rw [dite_eq_left h]
      let k := Nat.find h
      have hk : copyRequest R emb D x k = d := Nat.find_spec h
      change copyStages R emb D n x (.inr d) = copyStages R emb D (k + 1) x (.inr d)
      rw [← hk]
      exact copyStages_right_stable R emb D x (Nat.lt_of_succ_le hn)
    · refine Eventually.of_forall fun n => ?_
      change _ = (if h : ∃ k, copyRequest R emb D x k = d
        then copyStages R emb D (Nat.find h + 1) x (.inr d) else x (.inr d))
      rw [dite_eq_right h]
      exact copyStages_right_unused R emb D x d n fun k _ he => h ⟨k, he⟩

private theorem readPrefix_copyFinish (x : J ⊕ J → Ξ) (k : ℕ) :
    readPrefix R (copyOld emb (copyFinish R emb D x)) k =
      readPrefix R (copyOld emb (copyStages R emb D k x)) k := by
  apply readPrefix_congr
  intro l hl
  rw [copyVisit_eq R emb D x hl.le, copyFinish_left R emb D x l]
  symm
  exact copyStages_left_stable R emb D x _ (Nat.succ_le_of_lt hl) fun j hj _ he =>
    (Nat.ne_of_lt (Nat.lt_of_succ_le hj)) (copyVisit_injective R emb D x (emb.injective he))

private theorem copyFinish_agree (x : J ⊕ J → Ξ) (k : ℕ)
    (h : ∀ l < k, copyRequest R emb D x l ≠ copyRequest R emb D x k) :
    copyOld emb (copyFinish R emb D x) (copyVisit R emb D x k) =
      x (.inr (copyRequest R emb D x k)) := by
  have hf : copyFresh R D (copyOld emb (copyStages R emb D k x)) k := by
    intro l hl
    rw [copyRequest_eq R emb D x hl.le, copyRequest_eq R emb D x le_rfl]
    exact h l hl
  rw [copyFinish_left, copyStages]
  change copyOld emb (copySwap R emb D k (copyStages R emb D k x))
      (readIndex R (copyOld emb (copyStages R emb D k x)) k) = _
  rw [copySwap_apply_old_of_fresh R emb D k _ hf]
  exact copyStages_right_unused R emb D x _ k h

private theorem copyFinish_fill (x : J ⊕ J → Ξ) (d : J) :
    let W := copyOld emb (copyFinish R emb D x)
    (powFirstCopy (fun k => emb (readIndex R W k)) (copyDest R D W) d).elim
      (copyFinish R emb D x (.inr d)) (fun e => copyFinish R emb D x (.inl e)) =
      x (.inr d) := by
  classical
  dsimp only
  have hi (k : ℕ) : readIndex R (copyOld emb (copyFinish R emb D x)) k = copyVisit R emb D x k :=
    congrArg (R.next k) (readPrefix_copyFinish R emb D x k)
  have hd (k : ℕ) : copyDest R D (copyOld emb (copyFinish R emb D x)) k = copyRequest R emb D x k :=
    congrArg (D k) (readPrefix_copyFinish R emb D x k)
  have hs : (fun k => emb (readIndex R (copyOld emb (copyFinish R emb D x)) k)) =
      (fun k => emb (copyVisit R emb D x k)) :=
    funext fun k => congrArg emb (hi k)
  rw [hs, funext hd]
  by_cases h : ∃ k, copyRequest R emb D x k = d
  · rw [powFirstCopy, dite_eq_left h, Option.elim_some]
    calc
      _ = x (.inr (copyRequest R emb D x (Nat.find h))) :=
        copyFinish_agree R emb D x _ fun l hl he =>
          Nat.find_min h hl (he.trans (Nat.find_spec h))
      _ = _ := congrArg (fun j => x (.inr j)) (Nat.find_spec h)
  · rw [powFirstCopy, dite_eq_right h, Option.elim_none]
    change (if h : ∃ k, copyRequest R emb D x k = d
      then copyStages R emb D (Nat.find h + 1) x (.inr d) else x (.inr d)) = _
    rw [dite_eq_right h]

private theorem measurable_copyFill [Countable I] [Countable J]
    (hD : ∀ k j, MeasurableSet {v : Fin k → Ξ | D k v = j}) :
    Measurable (fun (z : (J → Ξ) × (J → Ξ)) d =>
      let W := z.1 ∘ emb
      (powFirstCopy (fun k => emb (readIndex R W k)) (copyDest R D W) d).elim (z.2 d) z.1) := by
  classical
  let _ : MeasurableSpace I := ⊤
  let _ : MeasurableSpace J := ⊤
  let W (z : (J → Ξ) × (J → Ξ)) := z.1 ∘ emb
  have hw : Measurable W :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply (emb i)).comp measurable_fst
  have hd (k : ℕ) : Measurable (fun z => copyDest R D (W z) k) :=
    measurable_to_countable' fun d => hw (measurable_readPrefix R k (hD k d))
  have hi (k : ℕ) : Measurable (fun z => emb (readIndex R (W z) k)) :=
    (measurable_of_countable (emb : I → J)).comp
      (measurable_to_countable' fun i => hw (measurableSet_readIndex R k i))
  refine measurable_pi_iff.mpr fun d => ?_
  let c (z : (J → Ξ) × (J → Ξ)) :=
    powFirstCopy (fun k => emb (readIndex R (W z) k)) (copyDest R D (W z)) d
  have hsome (e : J) : MeasurableSet {z | c z = some e} := by
    have hc : {z | c z = some e} =
        ⋃ k : ℕ, {z | copyDest R D (W z) k = d} ∩
          ({z | emb (readIndex R (W z) k) = e} ∩
            ⋂ l : Fin k, {z | copyDest R D (W z) l ≠ d}) := by
      ext z
      simp only [c, powFirstCopy_eq_some_iff, mem_ofPred_eq, mem_iUnion, mem_inter_iff,
        mem_iInter, Fin.forall_iff]
    rw [hc]
    exact MeasurableSet.iUnion fun k =>
      (hd k (measurableSet_singleton d)).inter
        ((hi k (measurableSet_singleton e)).inter
          (MeasurableSet.iInter fun l => (hd l (measurableSet_singleton d)).compl))
  have hnone : MeasurableSet {z | c z = none} := by
    have he : {z | c z = none} = (⋃ e : J, {z | c z = some e})ᶜ := by
      ext z
      cases h : c z <;> simp [h]
    rw [he]
    exact (MeasurableSet.iUnion hsome).compl
  exact measurable_countable_choice c (fun p z => p.elim (z.2 d) z.1)
    (fun p => p.rec hnone hsome)
    (fun p => p.rec ((measurable_pi_apply d).comp measurable_snd)
      (fun e => (measurable_pi_apply e).comp measurable_fst))

/-- First requests copy their source weights, and all other coordinates keep the corresponding
coordinate of the independent input. This completion preserves the product law. -/
theorem measurePreserving_powFirstCopy_fill [Countable I] [Countable J]
    (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (hD : ∀ k j, MeasurableSet {v : Fin k → Ξ | D k v = j}) :
    MeasurePreserving
      (fun (z : (J → Ξ) × (J → Ξ)) d =>
        let W := z.1 ∘ emb
        (powFirstCopy (fun k => emb (readIndex R W k)) (fun k => D k (readPrefix R W k)) d).elim
        (z.2 d) z.1)
      ((Measure.infinitePi fun _ : J => ν).prod (Measure.infinitePi fun _ : J => ν))
      (Measure.infinitePi fun _ : J => ν) := by
  let μ := Measure.infinitePi fun _ : J ⊕ J => ν
  let E := MeasurableEquiv.sumPiEquivProdPi (fun _ : J ⊕ J => Ξ)
  have hJoin : MeasurePreserving E.symm
      ((Measure.infinitePi fun _ : J => ν).prod (Measure.infinitePi fun _ : J => ν)) μ :=
    measurePreserving_copyJoin ν
  have hfinish : MeasurePreserving (copyFinish R emb D) μ μ :=
    measurePreserving_array_of_stabilizes μ ν (copyStages R emb D) (copyFinish R emb D)
      (measurePreserving_copyStages R emb D ν hD) (copyFinish_eventually R emb D)
  have hproj := measurePreserving_array_project ν (Sum.inr : J → J ⊕ J) Sum.inr_injective
  let fill := fun (z : (J → Ξ) × (J → Ξ)) d =>
    let W := z.1 ∘ emb
    (powFirstCopy (fun k => emb (readIndex R W k)) (copyDest R D W) d).elim (z.2 d) z.1
  have he : fill ∘ E ∘ copyFinish R emb D = fun x d => x (Sum.inr d) :=
    funext fun x => funext (copyFinish_fill R emb D x)
  have hm : Measurable fill := measurable_copyFill R emb D hD
  have hSplit : MeasurePreserving E μ
      ((Measure.infinitePi fun _ : J => ν).prod (Measure.infinitePi fun _ : J => ν)) :=
    hJoin.symm
  refine ⟨hm, ?_⟩
  have hmap := hproj.map_eq
  rw [← he, ← Measure.map_map hm (E.measurable.comp hfinish.measurable),
    ← Measure.map_map E.measurable hfinish.measurable, hfinish.map_eq, hSplit.map_eq] at hmap
  exact hmap

end

end FPPLattice
