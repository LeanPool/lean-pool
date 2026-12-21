/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B209.Centers
public import LeanPool.BinaryMovieApproximation.U12B206.RetimedRuns

/-! A measured selected-mark kernel for the actual literal sorted
Poisson experiment on one finite temporal enclosure. Reject incomplete
packets, rather than sampling any unavailable epoch. -/

@[expose] public section
namespace U12B209
open Set Filter MeasureTheory A62U12.Ideal U12B136 U12B143 U12B176 U12B206
open scoped Topology ENNReal
noncomputable section




open scoped Classical in
/-- Scale the specified unsorted unit clock coordinate by the observation horizon. -/
def rawClockTime (T : ℝ) (j : ℕ) (ω : Epochs) : ℝ := T*(ω.2 j:ℝ)

open scoped Classical in
theorem rawClockTime_measurable (T : ℝ) (j : ℕ) : Measurable (rawClockTime T j) :=
  measurable_const.mul (measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_snd))

open scoped Classical in
theorem clock_strict_measurable (T : ℝ) : MeasurableSet {ω : Epochs | strictEpochs T ω} := by
  have e : {ω : Epochs | strictEpochs T ω} =
      (⋂ i : ℕ,⋂ (_ : True),{ω | i<ω.1 → rawClockTime T i ω∈Ioo 0 T}) ∩
      (⋂ i : ℕ,⋂ j : ℕ,⋂ (_ : i≠j),{ω | i<ω.1 → j<ω.1 →
        rawClockTime T i ω≠rawClockTime T j ω}) := by
    ext ω
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq,true_implies]
    constructor
    · intro p
      refine ⟨fun i hi=>p.2 ⟨i,hi⟩,?_⟩
      intro i j ne hi hj q
      have eq : epochTime T ω ⟨i,hi⟩=epochTime T ω ⟨j,hj⟩ := q
      exact ne (congrArg Fin.val (p.1 eq))
    · rintro ⟨H,D⟩
      exact ⟨fun i j e=>Fin.ext (by by_contra ne; exact D i j ne i.isLt j.isLt e),
          fun j=>H j j.isLt⟩
  rw [e]
  refine (MeasurableSet.iInter (fun i=>MeasurableSet.iInter (fun _=>?_))).inter
    (MeasurableSet.iInter (fun i=>MeasurableSet.iInter (fun j=>MeasurableSet.iInter (fun _=>?_))))
  · have q : {ω : Epochs | i<ω.1 → rawClockTime T i ω∈Ioo 0 T}=
        {ω | i<ω.1}ᶜ ∪ rawClockTime T i ⁻¹' Ioo 0 T := by ext ω; simp [imp_iff_not_or]
    rw [q]
    exact (measurableSet_lt measurable_const measurable_fst).compl.union
      (measurableSet_Ioo.preimage (rawClockTime_measurable T i))
  · have q : {ω : Epochs | i<ω.1 → j<ω.1 → rawClockTime T i ω≠rawClockTime T j ω} =
        {ω | i<ω.1}ᶜ ∪ ({ω | j<ω.1}ᶜ ∪ {ω | rawClockTime T i ω=rawClockTime T j ω}ᶜ) := by
      ext ω; simp [imp_iff_not_or]
    rw [q]
    exact (measurableSet_lt measurable_const measurable_fst).compl.union
      ((measurableSet_lt measurable_const measurable_fst).compl.union
        (measurableSet_eq_fun (rawClockTime_measurable T i) (rawClockTime_measurable T j)).compl)

open scoped Classical in
/-- Clock samples with distinct epochs inside the horizon and the specified one-based rank in
range. -/
def rankValid (T : ℝ) (j : ℤ) : Set Epochs := {ω | strictEpochs T ω ∧ 0<j ∧ j≤ω.1}

open scoped Classical in
theorem rankValid_measurable (T : ℝ) (j : ℤ) : MeasurableSet (rankValid T j) := by
  unfold rankValid
  rw [Set.ofPred_and,Set.ofPred_and]
  refine (clock_strict_measurable T).inter ((MeasurableSet.const _).inter ?_)
  exact measurableSet_le measurable_const ((measurable_of_countable (fun x :
    ℕ=>(x:ℤ))).comp measurable_fst)

open scoped Classical in
theorem epochAt_measurable (T : ℝ) (j : ℤ) : Measurable (fun ω=>epochAt T ω j) := by
  refine measurable_of_Iic (fun x=>?_ )
  have e : (fun ω=>epochAt T ω j) ⁻¹' Iic x =
      (rankValid T j ∩ {ω | j≤(ticks T x ω:ℤ)}) ∪ (rankValid T j)ᶜ∩{_ω : Epochs | 0≤x} := by
    ext ω
    by_cases h : ω∈rankValid T j
    · have s := epochAt_threshold h.1 h.2.1 h.2.2 x
      simpa only [Set.mem_preimage,Set.mem_Iic,Set.mem_union,Set.mem_inter_iff,
        Set.mem_compl_iff,h,true_and,not_true_eq_false,false_and,or_false,Set.mem_ofPred_eq] using s
    · simp only [Set.mem_preimage,Set.mem_Iic,Set.mem_union,Set.mem_inter_iff,
        Set.mem_compl_iff,h,not_false_eq_true,true_and,false_and,false_or,Set.mem_ofPred_eq]
      have H : ¬(strictEpochs T ω ∧ 0<j ∧ j≤ω.1) := h
      simp [epochAt,H]
  rw [e]
  exact ((rankValid_measurable T j).inter (measurableSet_le measurable_const
      ((measurable_of_countable (fun m : ℕ=>(m:ℤ))).comp (ticks_meas T x)))).union
    ((rankValid_measurable T j).compl.inter (MeasurableSet.const _))

open scoped Classical in
/-- Successive gaps between the clock epochs at the supplied integer ranks. -/
def rankDurations {k : ℕ} (T : ℝ) (j : Fin (k + 1) → ℤ) (ω : Epochs) : Fin k → ℝ :=
  fun i=>epochAt T ω (j i.succ)-epochAt T ω (j i.castSucc)

open scoped Classical in
/-- All requested clock ranks are valid and their successive time gaps meet the duration test. -/
def packetEvent {k : ℕ} (T : ℝ) (G : Set (Fin k → ℝ)) (j : Fin (k + 1) → ℤ) : Set Epochs :=
  {ω | (∀ i,ω∈rankValid T (j i)) ∧ rankDurations T j ω∈G}

open scoped Classical in
theorem packetEvent_measurable {k : ℕ} (T : ℝ) {G : Set (Fin k → ℝ)} (mG : MeasurableSet G)
    (j : Fin (k + 1) → ℤ) : MeasurableSet (packetEvent T G j) := by
  unfold packetEvent
  rw [Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter (fun _=>rankValid_measurable _ _)).inter
    (mG.preimage (Measurable.of_eval fun i=>(epochAt_measurable T (j i.succ)).sub
      (epochAt_measurable T (j i.castSucc))))

open scoped Classical in
/-- Mass of the tested rank packet under the epoch law with mean count set by the horizon and
mesh. -/
def packetPay {k : ℕ} (h T : ℝ) (G : Set (Fin k → ℝ)) (j : Fin (k + 1) → ℤ) : ℝ :=
  (epochLaw (T/h).toNNReal).real (packetEvent T G j)

open scoped Classical in
theorem packetPay_bounds {k : ℕ} (h T : ℝ) (G : Set (Fin k → ℝ)) (j : Fin (k + 1) → ℤ) :
    0≤packetPay h T G j ∧ packetPay h T G j≤1 :=
  ⟨ENNReal.toReal_nonneg,(measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩

open scoped Classical in
theorem rounded_rank_positive {n : ℕ} {t : ℝ} (ht : 0 < t) : 0<gridIndex n t := by
  have H := ht.trans_le (round_cell n t).2.1
  change 0<((gridIndex n t:ℤ):ℝ)*mesh n at H
  exact_mod_cast (pos_of_mul_pos_left H (mesh_pos n).le)

open scoped Classical in
theorem shift_gridIndex (n : ℕ) (a : ℤ) (t : ℝ) :
    gridIndex n (t-(a:ℝ))=gridIndex n t-aligned n a := by
  have e (j : ℤ) : gridTime n (j-aligned n a)=gridTime n j-(a:ℝ) := by
    rw [←aligned_time n a]
    simp only [gridTime,Int.cast_sub,sub_mul]
  apply gridIndex_at_cell
  have p := round_cell n t
  constructor
  · rw [show gridIndex n t-aligned n a-1=gridIndex n t-1-aligned n a by omega,e]
    exact sub_lt_sub_right p.1 _
  · rw [e]
    exact sub_le_sub_right p.2.1 _

open scoped Classical in
/-- The true conditional selected probability of a fixed full native
block converges to its physical selected indicator. Missing ranks
are rejected, and their probability is proved negligible. -/
theorem conditional_packet_limit {k : ℕ} (t : Fin (k + 1) → ℝ) {T : ℝ}
    (T0 : 0 < T) (inner : ∀ i, t i ∈ Ioo 0 T)
    (G : Set (Fin k → ℝ)) (boundary : blockDurations t ∉ frontier G) :
    Tendsto (fun n=>packetPay (mesh n) T G (fun i=>gridIndex n (t i))) atTop
      (𝓝 (if blockDurations t∈G then 1 else 0)) := by
  let v := blockDurations t
  let S := {z : Fin k → ℝ | z∈G ↔ v∈G}
  have neigh : S∈𝓝 v := by
    by_cases h : v∈G
    · have hi : v∈interior G := by
        by_contra hn
        exact boundary ⟨subset_closure h,hn⟩
      have ev : ∀ᶠ z in 𝓝 v,z∈G := mem_interior_iff_mem_nhds.mp hi
      exact ev.mono (fun _ hz=>iff_of_true hz h)
    · have ho : v∈interior Gᶜ := by
        rw [interior_compl]
        intro hc
        exact boundary ⟨hc,fun hi=>h (interior_subset hi)⟩
      have ev : ∀ᶠ z in 𝓝 v,z∈Gᶜ := mem_interior_iff_mem_nhds.mp ho
      exact ev.mono (fun _ hz=>iff_of_false hz h)
  obtain ⟨ε,ep,cover⟩:=Metric.mem_nhds_iff.mp neigh
  let m := Finset.univ.sup' (Finset.univ_nonempty (α:=Fin (k+1))) t
  have mt : m<T := (Finset.sup'_lt_iff _).mpr (fun i _=>(inner i).2)
  let δ := min (ε/4) ((T-m)/4)
  have dp : 0<δ := lt_min (by linarith) (by linarith)
  have de : δ≤ε/4 := min_le_left _ _
  have dm : δ≤(T-m)/4 := min_le_right _ _
  have bd : ∀ᶠ n in atTop,
      |packetPay (mesh n) T G (fun i=>gridIndex n (t i))-(if v∈G then 1 else 0)|≤
        T*mesh n/δ^2 := by
    filter_upwards [mesh_lim.eventually (Iio_mem_nhds dp)] with n hn
    let μ := epochLaw (T/mesh n).toNNReal
    let E := packetEvent T G (fun i=>gridIndex n (t i))
    let Bad : Set Epochs := {ω | δ<(clockSup T (mesh n) ω).toReal}∪{ω | ¬strictEpochs T ω}
    have small : μ.real Bad≤T*mesh n/δ^2 := by
      have zero : μ {ω | ¬strictEpochs T ω}=0 := by
        simpa only [ae_iff,not_not] using strict_epoch_ae T0 (T/mesh n).toNNReal
      have b : μ Bad≤ENNReal.ofReal (T*mesh n/δ^2) := by
        apply (measure_union_le _ _).trans
        rw [zero,add_zero]
        exact clockSup_tail T0 (mesh_pos n) dp
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top b).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (mul_nonneg T0.le (mesh_pos n).le) (sq_nonneg _)))
    have agree (ω : Epochs) (ng : ω∉Bad) : ω∈E↔v∈G := by
      have ds : (clockSup T (mesh n) ω).toReal≤δ := le_of_not_gt (fun u=>ng (Or.inl u))
      have strict : strictEpochs T ω := by by_contra u;exact ng (Or.inr u)
      have margin (i : Fin (k+1)) : gridRound n (t i)≤T-δ := by
        have tk : t i≤m := Finset.le_sup' t (Finset.mem_univ i)
        linarith only [tk,(round_cell n (t i)).2.2,hn,dm,mt]
      have ranks (i : Fin (k+1)) : ω∈rankValid T (gridIndex n (t i)) :=
        ⟨strict,rounded_rank_positive (inner i).1,
          enough_ticks T0.le (mesh_pos n) ds _ (margin i)⟩
      have near : rankDurations T (fun i=>gridIndex n (t i)) ω∈Metric.ball v ε := by
        apply (dist_pi_lt_iff ep).mpr
        intro i
        rw [Real.dist_eq]
        have e := retimed_length_error T0.le (inner i.castSucc).1 (inner i.succ).1
          (margin i.castSucc) (margin i.succ) strict ds
        exact e.trans (by linarith only [hn,de,ep])
      exact ⟨fun e=>(cover near).mp e.2,fun g=>⟨ranks,(cover near).mpr g⟩⟩
    change |μ.real E-(if v∈G then 1 else 0)|≤_
    by_cases h : v∈G
    · have c : (Set.univ : Set Epochs)⊆E∪Bad := by
        intro ω _
        by_cases s : ω∈Bad
        · exact Or.inr s
        · exact Or.inl ((agree ω s).mpr h)
      have both := (measureReal_mono (μ:=μ) c).trans (measureReal_union_le E Bad)
      simp only [probReal_univ] at both
      have up : μ.real E≤1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      rw [ite_eq_left h,abs_of_nonpos (sub_nonpos.mpr up)]
      linarith only [both,small]
    · have c : E⊆Bad := fun ω hω=>by
        by_contra s
        exact h ((agree ω s).mp hω)
      have nn : 0≤μ.real E := ENNReal.toReal_nonneg
      rw [ite_eq_right h,sub_zero,abs_of_nonneg nn]
      exact (measureReal_mono c).trans small
  have lim : Tendsto (fun n=>T*mesh n/δ^2) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div] using (mesh_lim.const_mul T).div_const (δ^2)
  rw [Metric.tendsto_nhds]
  intro x xp
  filter_upwards [bd,lim.eventually (Iio_mem_nhds xp)] with n nb nl
  exact (show dist _ _≤_ by simpa only [Real.dist_eq,v] using nb).trans_lt nl

end
end U12B209
