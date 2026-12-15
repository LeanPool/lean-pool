/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Fresh
import LeanPool.FPPFluctuations.Curvature.Found.Change.Product
import LeanPool.FPPFluctuations.Curvature.Found.Change.Basic
import LeanPool.FPPFluctuations.Curvature.Found.Change.Fresh
import LeanPool.FPPFluctuations.Curvature.Found.Change.Compose

/-! Independent finite products of changes on disjoint parts of the exchange region. -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPCurvature

/-- Split fresh randomness by successive independent even and odd subsequences. -/
def yMainFresh : (n : ℕ) → Fresh → Fin n → Fresh
  | 0, _, i => i.elim0
  | n + 1, u, i => Fin.cases (freshEven u) (yMainFresh n (freshOdd u)) i

private theorem yMain_fresh_coordinate_measurable (n : ℕ) (i : Fin n) :
    Measurable (fun u => yMainFresh n u i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurePreserving_freshEven_freshOdd.measurable.fst
    · exact (ih j).comp measurePreserving_freshEven_freshOdd.measurable.snd

/-- Under the fresh law, simultaneous coordinate events have the product of their probabilities. -/
theorem yMain_fresh_inter_measure (n : ℕ) (A : Fin n → Set Fresh) (hm : ∀ i, MeasurableSet (A i)) :
    freshLaw {u | ∀ i, yMainFresh n u i ∈ A i} = ∏ i, freshLaw (A i) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    let B : Set Fresh := {u | ∀ i : Fin n, yMainFresh n u i ∈ A i.succ}
    have hB : MeasurableSet B := by
      rw [show B = ⋂ i : Fin n, (fun u => yMainFresh n u i) ⁻¹' A i.succ from
        Set.ext fun u => by
          simp only [B, mem_ofPred_eq, mem_iInter, mem_preimage]]
      exact MeasurableSet.iInter fun i => yMain_fresh_coordinate_measurable n i (hm i.succ)
    have h : {u | ∀ i, yMainFresh (n + 1) u i ∈ A i} =
        (fun u => (freshEven u, freshOdd u)) ⁻¹' (A 0 ×ˢ B) := by
      ext u
      exact ⟨fun hu => ⟨hu 0, fun i => hu i.succ⟩,
        fun hu i => Fin.cases hu.1 (fun j => hu.2 j) i⟩
    rw [h, measurePreserving_freshEven_freshOdd.measure_preimage
      ((hm 0).prod hB).nullMeasurableSet, Measure.prod_prod, Fin.prod_univ_succ]
    exact congrArg (freshLaw (A 0) * ·) (ih (fun i => A i.succ) fun i => hm i.succ)

variable {ι : Type*} {ν : ι → Measure ℝ≥0} [∀ i, IsProbabilityMeasure (ν i)]

private theorem yMain_reads_mono {S U : Set ι} {C : ℝ≥0∞}
    (T : LocalChange ν S C) (hSU : S ⊆ U) (hT : T.ReadsOutside Sᶜ) :
    (T.mono hSU).ReadsOutside Uᶜ := by
  intro q q' hf he i hi
  by_cases hs : i ∈ S
  · exact hT q q' hf (fun j hj => he j (not_not_intro (hSU (not_not.mp hj)))) i hs
  · exact (T.apply_of_notMem q i hs).trans
      ((he i (not_not_intro hi)).trans (T.apply_of_notMem q' i hs).symm)

/-- Combine disjoint decreasing changes with a uniform bound per coordinate set. -/
theorem yMain_exists_product_change (n : ℕ) (S : Fin n → Set ι) (C : ℝ≥0∞)
    (T : ∀ i, LocalChange ν (S i) C)
    (hd : Pairwise fun i j => Disjoint (S i) (S j))
    (hdec : ∀ i, (T i).IsDecreasing) (hread : ∀ i, (T i).ReadsOutside (S i)ᶜ) :
    ∃ U : LocalChange ν (⋃ i, S i) (C ^ n), U.IsDecreasing ∧ U.ReadsOutside (⋃ i, S i)ᶜ ∧
      ∀ (z : ι → ℝ≥0) (u : Fresh) (i : Fin n) (x : ι), x ∈ S i →
        U.toFun (z, u) x = (T i).toFun (z, yMainFresh n u i) x := by
  induction n with
  | zero =>
    rw [pow_zero]
    refine ⟨LocalChange.id (ν := ν) _, ?_, ?_, fun _ _ i => i.elim0⟩
    · exact fun _ _ => le_rfl
    · intro q q' _ h i hi
      exact h i (not_not_intro hi)
  | succ n ih =>
    obtain ⟨W, hWd, hWr, hW⟩ :=
      ih (fun i => S i.succ) (fun i => T i.succ)
        (fun _ _ hij => hd (fun h => hij (Fin.succ_injective _ h)))
        (fun i => hdec i.succ) (fun i => hread i.succ)
    let Srest : Set ι := ⋃ i : Fin n, S i.succ
    have hdis : Disjoint (S 0) Srest := by
      rw [disjoint_iUnion_right]
      exact fun i => hd i.succ_ne_zero.symm
    let V := (T 0).prod W hdis
      (LocalChange.ReadsOutside.anti (hread 0) (Set.disjoint_left.mp hdis.symm))
      (LocalChange.ReadsOutside.anti hWr (Set.disjoint_left.mp hdis))
    have hsub : S 0 ∪ Srest ⊆ ⋃ i, S i := by
      intro x hx
      rcases hx with hx | hx
      · exact mem_iUnion.mpr ⟨0, hx⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨i.succ, hi⟩
    have hbound : C * C ^ n = C ^ (n + 1) := (pow_succ' C n).symm
    have hVd : V.IsDecreasing := by
      intro q x
      classical
      change (if x ∈ S 0 then (T 0).toFun (q.1, freshEven q.2) x
        else W.toFun (q.1, freshOdd q.2) x) ≤ q.1 x
      split
      · exact hdec 0 _ _
      · exact hWd _ _
    have hVr : V.ReadsOutside (S 0 ∪ Srest)ᶜ := by
      intro q q' hf he x hxU
      classical
      change (if x ∈ S 0 then (T 0).toFun (q.1, freshEven q.2) x
        else W.toFun (q.1, freshOdd q.2) x) =
        (if x ∈ S 0 then (T 0).toFun (q'.1, freshEven q'.2) x
        else W.toFun (q'.1, freshOdd q'.2) x)
      by_cases hx : x ∈ S 0
      · rw [ite_eq_left hx, ite_eq_left hx]
        exact hread 0 (q.1, freshEven q.2) (q'.1, freshEven q'.2) (congrArg freshEven hf)
          (fun y hy => he y (not_not_intro (Or.inl (not_not.mp hy)))) _ hx
      · rw [ite_eq_right hx, ite_eq_right hx]
        by_cases hr : x ∈ Srest
        · exact hWr (q.1, freshOdd q.2) (q'.1, freshOdd q'.2) (congrArg freshOdd hf)
            (fun y hy => he y (not_not_intro (Or.inr (not_not.mp hy)))) _ hr
        · rw [W.apply_of_notMem _ _ hr, W.apply_of_notMem _ _ hr]
          exact (hr (hxU.resolve_left hx)).elim
    have hV (z : ι → ℝ≥0) (u : Fresh) (i : Fin (n + 1)) (x : ι) (hx : x ∈ S i) :
        V.toFun (z, u) x = (T i).toFun (z, yMainFresh (n + 1) u i) x := by
      classical
      revert hx
      refine Fin.cases ?_ (fun j => ?_) i
      · intro hx
        change (if x ∈ S 0 then (T 0).toFun (z, freshEven u) x
          else W.toFun (z, freshOdd u) x) = _
        rw [ite_eq_left hx]
        rfl
      · intro hx
        have hn : x ∉ S 0 := fun hy => Set.disjoint_left.mp (hd j.succ_ne_zero) hx hy
        change (if x ∈ S 0 then (T 0).toFun (z, freshEven u) x
          else W.toFun (z, freshOdd u) x) = _
        rw [ite_eq_right hn]
        exact hW z (freshOdd u) j x hx
    rw [← hbound]
    exact ⟨V.mono hsub, hVd, yMain_reads_mono V hsub hVr, hV⟩

end FPPCurvature

namespace FPPCurvature

open MeasureTheory Set
open scoped NNReal ENNReal

variable {ι : Type*} {ν : ι → Measure ℝ≥0} [∀ i, IsProbabilityMeasure (ν i)]

/-- A uniform mixture of independent combinations retains a fraction of the probability of
having some successful entry in each list. The event tracks the actual selected entries. -/
theorem yMain_exists_product_mix {W : Type*} [Countable W] (n : ℕ) (M : Fin n → ℕ) [∀ i, NeZero (M
i)] (S : Fin n → Set ι) (C : ℝ≥0∞)
    (T : ∀ i, Fin (M i) → LocalChange ν (S i) C)
    (hd : Pairwise fun i j => Disjoint (S i) (S j))
    (hdec : ∀ i j, (T i j).IsDecreasing) (hread : ∀ i j, (T i j).ReadsOutside (S i)ᶜ)
    (G : W → (i : Fin n) → Fin (M i) → Set ((ι → ℝ≥0) × Fresh))
    (hm : ∀ w i j, MeasurableSet (G w i j)) :
    ∃ U : LocalChange ν (⋃ i, S i) (C ^ n), ∃ E : Set ((ι → ℝ≥0) × Fresh),
      U.IsDecreasing ∧ U.ReadsOutside (⋃ i, S i)ᶜ ∧ MeasurableSet E ∧
      (∀ z u, (z, u) ∈ E → ∃ (w : W) (j : (i : Fin n) → Fin (M i)) (v : Fresh),
        (∀ i, (z, yMainFresh n v i) ∈ G w i (j i)) ∧
        ∀ i x, x ∈ S i → U.toFun (z, u) x = (T i (j i)).toFun (z, yMainFresh n v i) x) ∧
      ∀ w z, (∏ i, freshLaw {u | ∃ j, (z, u) ∈ G w i j}) / (∏ i, (M i : ℝ≥0∞)) ≤
        freshLaw {u | (z, u) ∈ E} := by
  classical
  let J := (i : Fin n) → Fin (M i)
  let N := Fintype.card J
  have : NeZero N := ⟨Fintype.card_ne_zero⟩
  let e : J ≃ Fin N := Fintype.equivFin J
  choose V hVdec hVread hV using
    fun j : J => yMain_exists_product_change n S C (fun i => T i (j i)) hd
      (fun i => hdec i (j i)) fun i => hread i (j i)
  let U := LocalChange.mix fun a : Fin N => V (e.symm a)
  let A (w : W) (z : ι → ℝ≥0) (j : J) : Set Fresh :=
    {v | ∀ i, (z, yMainFresh n v i) ∈ G w i (j i)}
  let Eone (w : W) : Set ((ι → ℝ≥0) × Fresh) :=
    {q | freshTail q.2 ∈ A w q.1 (e.symm (freshIndex N (q.2 0)))}
  let E := ⋃ w, Eone w
  have hsplit := measurePreserving_freshIndex_freshTail N
  have hmA (w : W) (z : ι → ℝ≥0) (j : J) : MeasurableSet (A w z j) := by
    rw [show A w z j = ⋂ i, (fun v => (z, yMainFresh n v i)) ⁻¹' G w i (j i) from
      Set.ext fun _ => by simp only [A, mem_ofPred_eq, mem_iInter, mem_preimage]]
    exact MeasurableSet.iInter fun i =>
      (measurable_const.prodMk (yMain_fresh_coordinate_measurable n i)) (hm w i (j i))
  refine ⟨U, E, ?_, ?_, ?_, ?_, ?_⟩
  · intro q x
    exact hVdec _ _ _
  · intro q q' hf he x hx
    change (V (e.symm (freshIndex N (q.2 0)))).toFun (q.1, freshTail q.2) x =
      (V (e.symm (freshIndex N (q'.2 0)))).toFun (q'.1, freshTail q'.2) x
    rw [← hf]
    exact hVread _ (q.1, freshTail q.2) (q'.1, freshTail q.2) rfl he x hx
  · apply MeasurableSet.iUnion
    intro w
    let encode (q : (ι → ℝ≥0) × Fresh) := (freshIndex N (q.2 0), freshTail q.2)
    have hencode : Measurable encode := hsplit.measurable.comp measurable_snd
    have hE : Eone w = ⋃ a : Fin N, encode ⁻¹' ({a} ×ˢ univ) ∩
        ⋂ i, (fun q : (ι → ℝ≥0) × Fresh => (q.1, yMainFresh n (freshTail q.2) i)) ⁻¹'
          G w i (e.symm a i) := by
      ext q
      simp only [Eone, A, encode, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage,
        mem_prod, mem_singleton_iff, mem_univ, and_true, mem_iInter]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨a, ha, h⟩ => by rw [ha]; exact h⟩
    rw [hE]
    exact MeasurableSet.iUnion fun a =>
      (hencode ((measurableSet_singleton a).prod MeasurableSet.univ)).inter <|
        MeasurableSet.iInter fun i =>
          (measurable_fst.prodMk ((yMain_fresh_coordinate_measurable n i).comp
            hencode.snd)) (hm w i (e.symm a i))
  · intro z u hu
    obtain ⟨w, hw⟩ := mem_iUnion.mp hu
    exact ⟨w, _, _, hw, hV _ z (freshTail u)⟩
  · intro w z
    have hsub : {u | (z, u) ∈ Eone w} ⊆ {u | (z, u) ∈ E} :=
      fun _ hu => mem_iUnion.mpr ⟨w, hu⟩
    refine le_trans ?_ (measure_mono hsub)
    let B : Fin N → Set (Fin N × Fresh) := fun a => {a} ×ˢ A w z (e.symm a)
    have hB (a : Fin N) : MeasurableSet (B a) := (measurableSet_singleton a).prod (hmA w z _)
    have hdB : Pairwise fun a b => Disjoint (B a) (B b) := by
      intro a b hab
      exact Set.disjoint_left.mpr fun p hp hq => hab (hp.1.symm.trans hq.1)
    have hpre : {u | (z, u) ∈ Eone w} = (fun u => (freshIndex N (u 0), freshTail u)) ⁻¹'
        (⋃ a, B a) := by
      ext u
      simp only [Eone, B, mem_ofPred_eq, mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨a, ha, h⟩ => by rw [ha]; exact h⟩
    have hcover :
        {v | ∀ i, yMainFresh n v i ∈ {u | ∃ j, (z, u) ∈ G w i j}} =
          ⋃ a : Fin N, A w z (e.symm a) := by
      ext v
      simp only [A, mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hv
        choose j hj using hv
        exact ⟨e j, by simpa only [Equiv.symm_apply_apply] using hj⟩
      · rintro ⟨a, ha⟩ i
        exact ⟨_, ha i⟩
    have hmeas : ∀ i, MeasurableSet {u | ∃ j, (z, u) ∈ G w i j} := by
      intro i
      rw [show {u | ∃ j, (z, u) ∈ G w i j} = ⋃ j, (fun u => (z, u)) ⁻¹' G w i j from
        Set.ext fun _ => by simp only [mem_ofPred_eq, mem_iUnion, mem_preimage]]
      exact MeasurableSet.iUnion fun j => measurable_prodMk_left (hm w i j)
    rw [← yMain_fresh_inter_measure n _ hmeas, hcover, hpre,
      hsplit.measure_preimage (MeasurableSet.iUnion hB).nullMeasurableSet,
      measure_iUnion hdB hB]
    -- Each label has the same fresh probability.
    have hN : (N : ℝ≥0∞) = ∏ i, (M i : ℝ≥0∞) := by
      dsimp [N, J]
      rw [Fintype.card_pi, Nat.cast_prod]
      simp only [Fintype.card_fin]
    have hmass (a : Fin N) :
        ((ProbabilityTheory.uniformOn univ).prod freshLaw) (B a) =
          (N : ℝ≥0∞)⁻¹ * freshLaw (A w z (e.symm a)) := by
      change ((ProbabilityTheory.uniformOn univ).prod freshLaw) ({a} ×ˢ A w z (e.symm a)) = _
      rw [Measure.prod_prod, ProbabilityTheory.uniformOn_univ, Measure.count_singleton,
        Fintype.card_fin, div_eq_mul_inv, one_mul]
    simp_rw [hmass, tsum_fintype]
    rw [← Finset.mul_sum, ← hN, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_right ((measure_iUnion_le _).trans_eq (tsum_fintype _)) _

/-- The probability loss of the simultaneous tests is bounded by the sum of their individual
losses. -/
theorem yMain_test_inter_measure {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (n : ℕ) (A : Fin n → Set X) (hm : ∀ i, MeasurableSet (A i))
    (η : ℝ≥0∞) (hA : ∑ i, P (A i)ᶜ ≤ η) :
    1 - η ≤ P (⋂ i, A i) := by
  have hc : P (⋂ i, A i)ᶜ ≤ η := by
    rw [compl_iInter]
    exact (measure_iUnion_le _).trans ((tsum_fintype _).le.trans hA)
  have he := measure_add_measure_compl (μ := P) (MeasurableSet.iInter hm)
  rw [measure_univ] at he
  exact tsub_le_iff_right.mpr (he.symm.le.trans (add_le_add_right hc _))

end FPPCurvature
