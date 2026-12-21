/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B176.DyadicGeometry

/-! Genuine full directed jump count in the actual stationary unit
movie. First-cell detections refine monotonically to every physical
event; no total microscopic jump intensity is assumed up front. -/

@[expose] public section
namespace U12B176
open A62U12.Ideal A62U12.Path U12B172 Set MeasureTheory Filter
open scoped ENNReal Topology Function
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Paths whose first jump in the chosen dyadic cell has the specified direction. -/
def cellEvent (n i : ℕ) (x e : X) : Set (RegularPath X) :=
  timeShift (beginning n i) ⁻¹' firstDirected (mesh n) x e

omit [Fintype X] in
theorem cell_event_meas [Finite X] (n i : ℕ) (x e : X) : MeasurableSet (cellEvent n i x e) := by
  classical
  let := Fintype.ofFinite X
  exact
    (firstDirected_measurable (mesh n) x e).preimage (timeShift_meas _)

omit [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem cell_event_literal [Finite X] (n i : ℕ) (x e : X) (f : RegularPath X) :
    f∈cellEvent n i x e ↔∃ t,First f (beginning n i) (ending n i) x e t := by
  let : Fintype X := Fintype.ofFinite X
  unfold cellEvent
  rw [Set.mem_preimage,movie_first_literal _ _ (mesh_pos n)]
  exact ⟨fun ⟨s,hs⟩=>⟨beginning n i+s,first_shift.mp hs⟩,fun ⟨t,ht⟩=>
    ⟨t-beginning n i,first_shift.mpr (by simpa [ending] using ht)⟩⟩

/-- Count the dyadic cells in which the required directed first jump is detected. -/
def observedCount (n : ℕ) (x e : X) (f : RegularPath X) : ℝ≥0∞ :=
  ∑ i : Fin (2^n), (cellEvent n i.val x e).indicator (fun _=>1) f

omit [Fintype X] in
theorem observedCount_meas [Finite X] (n : ℕ) (x e : X) : Measurable (observedCount n x e) := by
  let : Fintype X := Fintype.ofFinite X
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.indicator (cell_event_meas n i.val x e)

omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem finite_first_set [Finite X] (f : RegularPath X) (a b : ℝ) (x e : X) :
    {t | First f a b x e t}.Finite := by
  let : Fintype X := Fintype.ofFinite X
  by_cases h : ∃ t,First f a b x e t
  · obtain ⟨t,ht⟩:=h
    exact (finite_singleton t).subset (fun s hs=>mem_singleton_iff.mpr (first_unique hs ht))
  · have e : {t | First f a b x e t}=∅ := eq_empty_iff_forall_notMem.mpr (fun t ht=>h ⟨t,ht⟩)
    rw [e]
    exact finite_empty

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem cells_disjoint (f : RegularPath X) (x e : X) (n : ℕ) :
    Pairwise
      (Disjoint on
        (fun i : Fin (2 ^ n) => {t | First f (beginning n i.val) (ending n i.val) x e t})) := by
  have h {i j : Fin (2 ^ n)} (lt : i < j) :
    Disjoint {t | First f (beginning n i.val) (ending n i.val) x e t}
      {t | First f (beginning n j.val) (ending n j.val) x e t} := by
    apply disjoint_left.mpr
    intro t hi hj
    have w : ending n i.val ≤ beginning n j.val := by
      rw [ending_next]
      exact
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show i.val + 1 ≤ j.val from lt))
          (mesh_pos n).le
    exact (hi.1.2.trans (w.trans_lt hj.1.1)).false
  intro i j ne
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact h lt
  · exact (h lt).symm

omit [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem count_is_card [Finite X] (n : ℕ) (x e : X) (f : RegularPath X) :
    observedCount n x e f=(retained f x e n).ncard := by
  let : Fintype X := Fintype.ofFinite X
  unfold observedCount retained
  rw [ncard_iUnion_of_finite (fun i=>finite_first_set f _ _ x e) (cells_disjoint f x e n),
    finsum_eq_sum_of_fintype,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f∈cellEvent n i.val x e
  · obtain ⟨t,ht⟩ := (cell_event_literal n i.val x e f).mp h
    have e : {s | First f (beginning n i.val) (ending n i.val) x e s}={t} := by
      ext s
      exact ⟨fun hs=>mem_singleton_iff.mpr
        (first_unique hs ht),fun hs=>(mem_singleton_iff.mp hs).symm ▸ ht⟩
    rw [Set.indicator_of_mem h,e,ncard_singleton,Nat.cast_one]
  · have e : {s | First f (beginning n i.val) (ending n i.val) x e s}=∅ :=
      eq_empty_iff_forall_notMem.mpr fun t ht=> h ((cell_event_literal n i.val x e f).mpr ⟨t,ht⟩)
    simp [Set.indicator_of_notMem h,e]

omit [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem count_monotone [Finite X] {f : RegularPath X} {x e : X} (g : Good f x e) :
    Monotone (fun n=>observedCount n x e f) := by
  let : Fintype X := Fintype.ofFinite X
  apply monotone_nat_of_le_succ
  intro n
  rw [count_is_card,count_is_card]
  exact_mod_cast ncard_le_ncard (retained_step g n)
    ((finite_jumpSet f x e).subset (retained_subset f x e (n+1)))

omit [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem count_sup_exact [Finite X] {f : RegularPath X} {x e : X} (g : Good f x e) :
    (⨆ n,observedCount n x e f)=(jumpSet f x e).ncard := by
  let : Fintype X := Fintype.ofFinite X
  apply le_antisymm
  · apply iSup_le
    intro n
    rw [count_is_card]
    exact_mod_cast ncard_le_ncard (retained_subset f x e n) (finite_jumpSet f x e)
  · obtain ⟨n,hn⟩ := (all_jumps_eventually g).exists
    rw [←hn,←count_is_card]
    exact le_iSup (fun k : ℕ=>observedCount k x e f) n

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
omit [IsProbabilityMeasure P] in
theorem good_ae (x e : X) : ∀ᵐ f ∂P,Good f x e :=
  ae_all_iff.mpr (fun n=>ae_all_iff.mpr (fun i=>no_deterministic_jump C P law x e (beginning n i)))

include law in
omit [IsProbabilityMeasure P] in
theorem expected_first_cells (n : ℕ) (x e : X) :
    (∫⁻ f,observedCount n x e f ∂P)=(2:ℝ≥0∞)^n*P (firstDirected (mesh n) x e) := by
  unfold observedCount
  rw [lintegral_finsetSum _ (fun i _=>measurable_const.indicator (cell_event_meas n i.val x e))]
  have v (i : Fin (2^n)) :
      (∫⁻ f,(cellEvent n i.val x e).indicator (fun _=>1) f ∂P)=P (firstDirected (mesh n) x e) := by
    rw [lintegral_indicator (cell_event_meas n i.val x e),setLIntegral_one]
    exact (native_time_shift C P law x (beginning n i.val)).measure_preimage
      (firstDirected_measurable (mesh n) x e).nullMeasurableSet
  simp_rw [v]
  simp [Finset.sum_const,nsmul_eq_mul]

include law in
theorem first_cells_flux_limit (x e : X) :
    Tendsto (fun n=>∫⁻ f,observedCount n x e f ∂P) atTop (𝓝 (ENNReal.ofReal
      (C.π x*C.rate x e))) := by
  have m : Tendsto mesh atTop (𝓝[Ioi (0:ℝ)] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨mesh_lim,Filter.Eventually.of_forall (fun n=>mesh_pos n)⟩
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((ordinary_first_flux C P law x
    e).comp m)
  apply h.congr
  intro n
  rw [expected_first_cells C P law]
  have hh : (P (firstDirected (mesh n) x e)).toReal/mesh n =
      (2:ℝ)^n*(P (firstDirected (mesh n) x e)).toReal := by
    rw [mesh,div_div_eq_mul_div,div_one,mul_comm]
  change ENNReal.ofReal ((P (firstDirected (mesh n) x e)).toReal/mesh n)=_
  rw [hh,ENNReal.ofReal_mul (by positivity : 0≤(2:ℝ)^n),
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  congr 1
  exact_mod_cast ENNReal.ofReal_natCast ((2:ℕ)^n)

include law in
/-- Exact expected number of **all** actual microscopic directed
jumps in the stationary unit cell. This is the physical count, not a
first-event-only expectation or a grid-step proxy. -/
theorem native_full_directed_count (x e : X) :
    (∫⁻ f,((jumpSet f x e).ncard:ℝ≥0∞) ∂P)=ENNReal.ofReal (C.π x*C.rate x e) := by
  have hA := good_ae C P law x e
  calc
    _=(∫⁻ f,⨆ n,observedCount n x e f ∂P) :=
      lintegral_congr_ae (hA.mono (fun _ h=>(count_sup_exact h).symm))
    _=⨆ n,∫⁻ f,observedCount n x e f ∂P := by
      apply lintegral_iSup_ae (fun n=>observedCount_meas n x e)
      intro n
      exact hA.mono (fun _ h=>count_monotone h (Nat.le_succ n))
    _=_ := iSup_eq_of_tendsto
      (fun _ _ h=>lintegral_mono_ae (hA.mono (fun _ g=>count_monotone g h)))
      (first_cells_flux_limit C P law x e)

end
end U12B176
