/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B209.ClockKernel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual bounded-window selected count expectation on the target.
The common Poissonized epoch kernel is integrated *after* the literal
ordinal-mark selection, with exact true count domination. -/

@[expose] public section
namespace U12B209
open Set Filter MeasureTheory U12B206 U12B176
open A62U12.Ideal (index_meas)
open scoped Topology ENNReal
noncomputable section




open scoped Classical in
/-- Count physical centers in the box whose surrounding duration vectors meet the test. -/
def nativeMarks (a b : ℤ) (l r : ℕ) (G : Set (Fin (l + r) → ℝ)) (f : Film) : ℝ :=
  ∑ i ∈ physicalCenters a b l r f, if blockDurations (physicalBlock a b l r i f)∈G then 1 else 0

open scoped Classical in
/-- Sum the clock-law probabilities of tested packets over all eligible scanned centers in the
box. -/
def clockMarks (n : ℕ) (a b : ℤ) (l r : ℕ) (G : Set (Fin (l + r) → ℝ)) (f : Film) : ℝ :=
  ∑ i ∈ gridCenters n a b l r f,
    packetPay (mesh n) ((b:ℝ)-(a:ℝ)) G (fun j=>gridBlock n a b l r i f j-aligned n a)

open scoped Classical in
theorem nativeMarks_measurable (a b : ℤ) (l r : ℕ) {G : Set (Fin (l + r) → ℝ)}
    (mG : MeasurableSet G) : Measurable (nativeMarks a b l r G) := by
  let C (i : ℕ) : Set Film := {f |
    l ≤ i ∧ i+r < physicalN a b f ∧ physicalAt a b i f∈Ioc 0 1 ∧ physicalAfter a b i f=true}
  have cm (i : ℕ) : MeasurableSet (C i) :=
    (MeasurableSet.const _).inter ((measurableSet_lt measurable_const
      (physicalN_measurable a b)).inter
      ((measurableSet_Ioc.preimage (physicalAt_measurable a b i)).inter
        (measurableSet_eq_fun (physicalAfter_measurable a b i) measurable_const)))
  have gm (i : ℕ) : MeasurableSet {f : Film | blockDurations (physicalBlock a b l r i f)∈G} := by
    apply mG.preimage
    exact Measurable.of_eval fun j=>(physicalAt_measurable a b _).sub (physicalAt_measurable a b _)
  unfold nativeMarks physicalCenters
  simp_rw [Finset.sum_filter]
  apply index_meas (g:=fun m f=>∑ i ∈ Finset.range m,
    if f∈C i then (if blockDurations (physicalBlock a b l r i f)∈G then (1:ℝ) else 0) else 0)
    (physicalN_measurable a b)
  intro m
  exact Finset.measurable_fun_sum (Finset.range m) fun i _=>
    Measurable.ite (cm i) (Measurable.ite (gm i) measurable_const measurable_const) measurable_const

open scoped Classical in
theorem clockMarks_measurable (n : ℕ) (a b : ℤ) (l r : ℕ) (G : Set (Fin (l + r) → ℝ)) :
    Measurable (clockMarks n a b l r G) := by
  let C (i : ℕ) : Set Film := {f |
    l ≤ i ∧ i+r < scanN n a b f ∧
      scanRank n a b i f∈Finset.Ioc (aligned n 0) (aligned n 1) ∧ scanAfter n a b i f=true}
  have cm (i : ℕ) : MeasurableSet (C i) :=
    (MeasurableSet.const _).inter ((measurableSet_lt measurable_const
      (scanN_measurable n a b)).inter
      (((Set.to_countable (↑(Finset.Ioc (aligned n 0) (aligned n 1)) :
        Set ℤ)).measurableSet.preimage (scanRank_measurable n a b i)).inter
        (measurableSet_eq_fun (scanAfter_measurable n a b i) measurable_const)))
  have pm (i : ℕ) :
      Measurable (fun f : Film=>packetPay (mesh n) ((b:ℝ)-(a:ℝ)) G
        (fun j=>gridBlock n a b l r i f j-aligned n a)) := by
    apply (measurable_of_countable (packetPay (mesh n) ((b:ℝ)-(a:ℝ)) G)).comp
    exact Measurable.of_eval fun _=>(measurable_of_countable (fun j : ℤ=>j-aligned n a)).comp
      (scanRank_measurable n a b _)
  unfold clockMarks gridCenters
  simp_rw [Finset.sum_filter]
  apply index_meas (g:=fun m f=>∑ i ∈ Finset.range m,
    if f∈C i then packetPay (mesh n) ((b:ℝ)-(a:ℝ)) G
      (fun j=>gridBlock n a b l r i f j-aligned n a) else 0) (scanN_measurable n a b)
  intro m
  exact Finset.measurable_fun_sum (Finset.range m) fun i _=>
    Measurable.ite (cm i) (pm i) measurable_const

open scoped Classical in
theorem nativeMarks_bounded (a b : ℤ) (l r : ℕ) (G : Set (Fin (l + r) → ℝ)) (f : Film) :
    0≤nativeMarks a b l r G f ∧ nativeMarks a b l r G f≤trueCount f := by
  unfold nativeMarks
  constructor
  · exact Finset.sum_nonneg fun _ _=>by split_ifs <;> norm_num
  · calc
      _≤∑ _i ∈ physicalCenters a b l r f,(1:ℝ) := by
        exact Finset.sum_le_sum fun _ _=>by split_ifs <;> norm_num
      _≤trueCount f := by
        simp only [Finset.sum_const,nsmul_eq_mul,mul_one,trueCount]
        exact_mod_cast physicalCenters_card_bound f a b l r

open scoped Classical in
theorem clockMarks_bounded (n : ℕ) (a b : ℤ) (l r : ℕ) (G : Set (Fin (l + r) → ℝ)) (f : Film) :
    0≤clockMarks n a b l r G f ∧ clockMarks n a b l r G f≤trueCount f := by
  unfold clockMarks
  constructor
  · exact Finset.sum_nonneg fun _ _=>(packetPay_bounds ..).1
  · calc
      _≤∑ _i ∈ gridCenters n a b l r f,(1:ℝ) := Finset.sum_le_sum (fun _ _=>(packetPay_bounds ..).2)
      _≤trueCount f := by
        simp only [Finset.sum_const,nsmul_eq_mul,mul_one,trueCount]
        exact_mod_cast gridCenters_card_bound f n a b l r

open scoped Classical in
theorem fixedWindow_marked_pointwise (f : Film) {a b : ℤ} (ab : a < b)
    (noend : f ∉ breakAt b) (l r : ℕ) (G : Set (Fin (l + r) → ℝ))
    (boundary : ∀ i ∈ physicalCenters a b l r f,
      blockDurations (physicalBlock a b l r i f) ∉ frontier G) :
    Tendsto (fun n=>clockMarks n a b l r G f) atTop (𝓝 (nativeMarks a b l r G f)) := by
  let M := physicalCenters a b l r f
  let T := (b:ℝ)-(a:ℝ)
  have T0 : 0<T := sub_pos.mpr (by exact_mod_cast ab)
  have per (i : ℕ) (hi : i∈M) :
      Tendsto (fun n=>packetPay (mesh n) T G (fun j=>gridBlock n a b l r i f j-aligned n a))
        atTop (𝓝 (if blockDurations (physicalBlock a b l r i f)∈G then 1 else 0)) := by
    let t (j : Fin (l+r+1)) := physicalBlock a b l r i f j-(a:ℝ)
    have inner (j : Fin (l+r+1)) : t j∈Ioo 0 T := by
      have g := centers_block_inside f a b l r hi j
      have u : physicalBlock a b l r i f j<(b:ℝ) := by
        refine g.2.lt_of_ne ?_
        intro e
        apply noend
        have v := (Finset.mem_filter.mp hi).2
        have ic : i-l+j.val<physicalN a b f := by have q:=j.isLt;have h:=v.2.1;omega
        have h := ((true_ticks_mem f a b _).mp (physical_sorted_mem ic)).2
        change ∃ x e',Jump f x e' (physicalBlock a b l r i f j) at h
        rwa [e] at h
      exact ⟨sub_pos.mpr g.1,sub_lt_sub_right u _⟩
    have dur : blockDurations t=blockDurations (physicalBlock a b l r i f) := by
      funext j
      unfold blockDurations t
      ring
    have c := conditional_packet_limit t T0 inner G (dur.symm ▸ boundary i hi)
    rw [dur] at c
    refine c.congr' ?_
    exact (blocks_scan_exactly f a b l r i).mono fun n e=>by
      apply congrArg (packetPay (mesh n) T G)
      funext j
      rw [show t j=physicalBlock a b l r i f j-(a:ℝ) by rfl,shift_gridIndex,e j]
  have lim := tendsto_finsetSum M (fun i hi=>per i hi)
  refine lim.congr' ?_
  exact (center_ordinals_eventually f a b l r).mono (fun n hn=>by simp [clockMarks,hn,M,T])

open scoped Classical in
/-- Conditional epoch averaging and the actual stationary target
expectation over a deterministic enclosing window. It is the
*grid-anchored* retained count on the retimed side; this theorem
does not identify the full Palm law of the proxy at a physical
clock-determined entrance. -/
theorem bounded_native_marked_expectation (P : Measure Film) [IsFiniteMeasure P]
    (st : lineStationary P) (finite : Integrable trueCount P) {a b : ℤ} (ab : a < b)
    (l r : ℕ) {G : Set (Fin (l + r) → ℝ)} (_mG : MeasurableSet G)
    (boundary : ∀ᵐ f ∂P, ∀ i ∈ physicalCenters a b l r f,
      blockDurations (physicalBlock a b l r i f) ∉ frontier G) :
    Tendsto (fun n=>∫ f,clockMarks n a b l r G f ∂P)
      atTop (𝓝 (∫ f,nativeMarks a b l r G f ∂P)) := by
  apply tendsto_integral_of_dominated_convergence trueCount
    (fun n=>(clockMarks_measurable n a b l r G).aestronglyMeasurable) finite
  · intro n
    exact Eventually.of_forall fun f=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (clockMarks_bounded ..).1]
      exact (clockMarks_bounded ..).2
  · have none := measure_eq_zero_iff_ae_notMem.mp (stationary_no_fixed_break P st (b:ℝ))
    filter_upwards [none,boundary] with f end0 bd
    exact fixedWindow_marked_pointwise f ab end0 l r G bd

end
end U12B209
