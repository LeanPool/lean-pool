/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! Selection from an independent field by a countable state with a common fixed-state law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal BigOperators

namespace FPPLattice

variable {Ω A B C S : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace S]
  [Countable S] [MeasurableSingletonClass S]

theorem regGreedy_measurable_select (g : S → B → C) (hg : ∀ s, Measurable (g s))
    {x : Ω → S} {v : Ω → B} (hx : Measurable x) (hv : Measurable v) :
    Measurable (fun ω => g (x ω) (v ω)) := by
  intro t ht
  have he : (fun ω => g (x ω) (v ω)) ⁻¹' t =
      ⋃ s : S, x ⁻¹' {s} ∩ (g s ∘ v) ⁻¹' t := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, Function.comp_apply]
    exact ⟨fun h => ⟨x ω, rfl, h⟩, fun ⟨s, hs, h⟩ => hs.symm ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun s =>
    (hx (measurableSet_singleton s)).inter ((hg s).comp hv ht)

private theorem regGreedy_measure_select_inter {P : Measure Ω}
    {u : Ω → A} {v : Ω → B} (hu : Measurable u) (hv : Measurable v)
    (hind : IndepFun u v P) (p : A → S) (hp : Measurable p)
    (g : S → B → C) (hg : ∀ s, Measurable (g s)) {r : Set A} {t : Set C}
    (hr : MeasurableSet r) (ht : MeasurableSet t) (q : ℝ≥0∞)
    (hlaw : ∀ s, P ((g s ∘ v) ⁻¹' t) = q) :
    P (u ⁻¹' r ∩ (fun ω => g (p (u ω)) (v ω)) ⁻¹' t) = P (u ⁻¹' r) * q := by
  let R (s : S) := u ⁻¹' (r ∩ p ⁻¹' {s})
  let V (s : S) := (g s ∘ v) ⁻¹' t
  have hR : Pairwise (Disjoint on R) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact hij (hi.2.symm.trans hj.2)
  have hUnion : (⋃ s, R s) = u ⁻¹' r := by
    ext ω
    simp only [R, mem_iUnion, mem_preimage, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨p (u ω), h, rfl⟩⟩
  have hInter : u ⁻¹' r ∩ (fun ω => g (p (u ω)) (v ω)) ⁻¹' t =
      ⋃ s, R s ∩ V s := by
    ext ω
    simp only [R, V, mem_iUnion, mem_preimage, mem_inter_iff, mem_singleton_iff,
      Function.comp_apply]
    exact ⟨fun ⟨h, h'⟩ => ⟨p (u ω), ⟨h, rfl⟩, h'⟩,
      fun ⟨_, ⟨h, hs⟩, h'⟩ => ⟨h, hs.symm ▸ h'⟩⟩
  have hmR (s : S) := hr.inter (hp (measurableSet_singleton s))
  rw [hInter, measure_iUnion
    (fun i j hij => (hR hij).mono inter_subset_left inter_subset_left)
    (fun s => (hu (hmR s)).inter ((hg s).comp hv ht))]
  change (∑' s, P (R s ∩ V s)) = P (u ⁻¹' r) * q
  simp_rw [show ∀ s, P (R s ∩ V s) = P (R s) * q from fun s =>
    (hind.measure_inter_preimage_eq_mul _ _ (hmR s) (hg s ht)).trans
      (congrArg (P (R s) * ·) (hlaw s))]
  rw [ENNReal.tsum_mul_right, ← measure_iUnion hR (fun s => hu (hmR s)), hUnion]

theorem regGreedy_select_law {P : Measure Ω} [IsProbabilityMeasure P]
    {u : Ω → A} {v : Ω → B} {w : Ω → C}
    (hu : Measurable u) (hv : Measurable v) (hind : IndepFun u v P)
    (p : A → S) (hp : Measurable p)
    (g : S → B → C) (hg : ∀ s, Measurable (g s))
    (hw : Measurable w) (hlaw : ∀ s, IdentDistrib (g s ∘ v) w P P) :
    IdentDistrib (fun ω => g (p (u ω)) (v ω)) w P P ∧
      IndepFun u (fun ω => g (p (u ω)) (v ω)) P := by
  have hm : Measurable (fun ω => g (p (u ω)) (v ω)) :=
    regGreedy_measurable_select g hg (hp.comp hu) hv
  have hprod (r : Set A) (t : Set C) (hr : MeasurableSet r) (ht : MeasurableSet t) :=
    regGreedy_measure_select_inter hu hv hind p hp g hg hr ht (P (w ⁻¹' t))
      (fun s => (hlaw s).measure_mem_eq ht)
  have hprob (t : Set C) (ht : MeasurableSet t) :
      P ((fun ω => g (p (u ω)) (v ω)) ⁻¹' t) = P (w ⁻¹' t) := by
    simpa only [preimage_univ, univ_inter, measure_univ, one_mul] using
      hprod univ t MeasurableSet.univ ht
  refine ⟨⟨hm.aemeasurable, hw.aemeasurable, ?_⟩,
    indepFun_iff_measure_inter_preimage_eq_mul.mpr fun r t hr ht => ?_⟩
  · exact Measure.ext fun t ht => by rw [Measure.map_apply hm ht, Measure.map_apply hw ht,
    hprob t ht]
  · rw [hprob t ht]
    exact hprod r t hr ht

section Recursion

variable {D : ℕ → Type*} [∀ j, MeasurableSpace (D j)] {P : Measure Ω}
  [IsProbabilityMeasure P] (step : ∀ j, S → D j → C) (advance : S → C → S)

/-- State after a finite prefix of fields. -/
def regGreedyState (initial : S) : (j : ℕ) → (∀ i : Finset.range j, D i) → S
  | 0, _ => initial
  | j + 1, fields =>
    let state := regGreedyState initial j (fun i =>
      fields ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp i.property))⟩)
    advance state (step j state (fields ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j)⟩))

variable (hstep : ∀ j s, Measurable (step j s)) (hadvance : Measurable (fun x : S × C =>
  advance x.1 x.2)) (initial : S)

include hstep hadvance in
theorem regGreedyState_measurable (j : ℕ) :
    Measurable (regGreedyState step advance initial j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    let restrict : (∀ i : Finset.range (j + 1), D i) → (∀ i : Finset.range j, D i) :=
      fun f i => f ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp i.property))⟩
    have hm : Measurable (regGreedyState step advance initial j ∘ restrict) :=
      ih.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
    exact hadvance.comp (hm.prodMk (regGreedy_measurable_select (step j) (hstep j) hm
      (measurable_pi_apply (⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j)⟩ : Finset.range (j +
        1)))))

variable (fields : ∀ j, Ω → D j)

/-- Transformed field at the next step. -/
def regGreedyOutput (j : ℕ) (ω : Ω) : C :=
  step j (regGreedyState step advance initial j (fun i => fields i ω)) (fields j ω)

include hstep hadvance in
omit [MeasurableSpace Ω] in
private theorem regGreedyOutput_prefix {j k : ℕ} (hj : j < k) :
    ∃ f : (∀ i : Finset.range k, D i) → C, Measurable f ∧
      ∀ ω, regGreedyOutput step advance initial fields j ω = f (fun i => fields i ω) := by
  let restrict : (∀ i : Finset.range k, D i) → (∀ i : Finset.range j, D i) :=
    fun x i => x ⟨i, Finset.mem_range.mpr ((Finset.mem_range.mp i.property).trans hj)⟩
  have hs : Measurable (regGreedyState step advance initial j ∘ restrict) :=
    (regGreedyState_measurable step advance hstep hadvance initial j).comp
      (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  exact ⟨_, regGreedy_measurable_select (step j) (hstep j) hs
    (measurable_pi_apply (⟨j, Finset.mem_range.mpr hj⟩ : Finset.range k)), fun _ => rfl⟩

include hstep hadvance in
theorem regGreedyOutput_law (hf : ∀ j, Measurable (fields j)) (hi : iIndepFun fields P)
    {w : Ω → C} (hw : Measurable w)
    (hlaw : ∀ j s, IdentDistrib (step j s ∘ fields j) w P P) :
    iIndepFun (regGreedyOutput step advance initial fields) P ∧
      ∀ j, IdentDistrib (regGreedyOutput step advance initial fields j) w P P := by
  let out := regGreedyOutput step advance initial fields
  have hstepLaw (j : ℕ) : IdentDistrib (out j) w P P ∧
      IndepFun (fun ω (i : Finset.range j) => fields i ω) (out j) P := by
    have hd : Disjoint (Finset.range j) {j} :=
      Finset.disjoint_singleton_right.mpr (by simp)
    have hI : IndepFun (fun ω (i : Finset.range j) => fields i ω) (fields j) P :=
      (hi.indepFun_finset _ _ hd hf).comp measurable_id
      (measurable_pi_apply (⟨j, Finset.mem_singleton_self j⟩ : (↑({j} : Finset ℕ) : Set ℕ)))
    exact regGreedy_select_law (measurable_pi_iff.mpr fun i : Finset.range j => hf i) (hf j) hI
      (regGreedyState step advance initial j)
      (regGreedyState_measurable step advance hstep hadvance initial j)
      (step j) (hstep j) hw (hlaw j)
  refine ⟨iIndepFun_iff_measure_inter_preimage_eq_mul.mpr ?_, fun j => (hstepLaw j).1⟩
  intro T sets hm
  have H (k : ℕ) (U : Finset ℕ) (hU : U ⊆ Finset.range k)
      (hmU : ∀ i ∈ U, MeasurableSet (sets i)) :
      P (⋂ i ∈ U, out i ⁻¹' sets i) = ∏ i ∈ U, P (out i ⁻¹' sets i) := by
    induction k generalizing U with
    | zero =>
      have he : U = ∅ := Finset.subset_empty.mp (by simpa only [Finset.range_zero] using hU)
      simp only [he, Finset.notMem_empty, iInter_of_empty, iInter_univ, measure_univ,
        Finset.prod_empty]
    | succ k ih =>
      by_cases hk : k ∈ U
      · let V := U.erase k
        have hV : V ⊆ Finset.range k := fun i hi => Finset.mem_range.mpr
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp
            (Finset.mem_range.mp (hU (Finset.mem_of_mem_erase hi)))) (Finset.ne_of_mem_erase hi))
        have hmV (i : ℕ) (hi : i ∈ V) := hmU i (Finset.mem_of_mem_erase hi)
        classical
        choose f hmf hef using fun i : V =>
          regGreedyOutput_prefix step advance hstep hadvance initial fields (Finset.mem_range.mp
            (hV i.property))
        let R : Set (∀ i : Finset.range k, D i) := ⋂ i : V, f i ⁻¹' sets i
        have hmR : MeasurableSet R := MeasurableSet.iInter fun i => hmf i (hmV i i.property)
        have hpre : (fun ω (i : Finset.range k) => fields i ω) ⁻¹' R =
            ⋂ i ∈ V, out i ⁻¹' sets i := by
          ext ω
          simp only [R, mem_preimage, mem_iInter]
          constructor
          · intro h i hi
            change regGreedyOutput step advance initial fields i ω ∈ sets i
            rw [hef ⟨i, hi⟩ ω]
            exact h ⟨i, hi⟩
          · intro h i
            rw [← hef i ω]
            exact h i i.property
        have hmul := (hstepLaw k).2.measure_inter_preimage_eq_mul R (sets k) hmR (hmU k hk)
        rw [hpre, ih V hV hmV] at hmul
        have hUeq : insert k V = U := Finset.insert_erase hk
        have hnV : k ∉ V := Finset.notMem_erase k U
        rw [← hUeq, Finset.set_biInter_insert, Finset.prod_insert hnV, inter_comm, hmul, mul_comm]
      · exact ih U (fun i hi => Finset.mem_range.mpr
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hU hi)))
            (fun he => hk (he ▸ hi)))) hmU
  obtain ⟨k, hk⟩ := T.bddAbove
  exact H (k + 1) T (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (hk hi))) hm

end Recursion

end FPPLattice
