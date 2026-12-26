/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B176.FirstCell

/-! Stationarity and no deterministic-time jumps of the actual rival
path. These are proved from its native regular law, rather than
asserted as dyadic-grid hypotheses. -/

@[expose] public section
namespace U12B176
open A62U12.Ideal A62U12.Path U12B172 MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
omit [IsProbabilityMeasure P] in
theorem native_time_shift (seed : X) (a : ℝ) :
    MeasurePreserving (timeShift a) P P := by
  obtain ⟨Q,_,_,stat,un⟩:=rival_cadlag_law C seed
  refine ⟨timeShift_meas a,?_⟩
  rw [un P law,stat]

include law in
omit [IsProbabilityMeasure P] in
theorem native_pair_bound (a b : ℝ) (ab : a ≤ b) :
    P {f : RegularPath X | f.val a≠f.val b}≤ENNReal.ofReal ((b-a)*(∑ z,exits C z)) := by
  have e : MeasurableSet {f : ℝ→X | f a≠f b} :=
    (measurableSet_eq_fun (measurable_pi_apply a) (measurable_pi_apply b)).compl
  have h := native_mismatch C law a b ab
  rw [Measure.map_apply measurable_subtypeVal e] at h
  exact h

omit [Fintype X] in
theorem firstDirected_measurable [Finite X] (T : ℝ) (x e : X) :
    MeasurableSet (firstDirected T x e) := by
  classical
  let := Fintype.ofFinite X
  exact
    ((caught_meas T x e MeasurableSet.univ).preimage ((ray_meas _).comp (observeReg_meas _))).inter
        (regPin_meas _ _)

/-- Sequence approaching the target time strictly from below. -/
def approaching (t : ℝ) (n : ℕ) : ℝ := t-1/(↑n+1)

theorem approaching_lt (t : ℝ) (n : ℕ) : approaching t n<t := sub_lt_self _ (by positivity)

theorem approaching_lim (t : ℝ) : Tendsto (approaching t) atTop (𝓝 t) := by
  have h : Tendsto (fun n : ℕ=>(1:ℝ)/(↑n+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  change Tendsto (fun n : ℕ=>t-(1:ℝ)/((n:ℝ)+1)) atTop (𝓝 t)
  simpa only [approaching,sub_zero] using (tendsto_const_nhds (x:=t)).sub h

include law in
omit [IsProbabilityMeasure P] in
/-- There is almost surely no jump at a deterministic boundary of
the original finite native film. This includes countably many dyadic
boundaries when combined with `Filter.eventually_all`. -/
theorem no_deterministic_jump (x e : X) (t : ℝ) :
    ∀ᵐ f ∂P,¬Jump f x e t := by
  let B (n : ℕ) := {f : RegularPath X | f.val (approaching t n)≠f.val t}
  let U (N : ℕ) := ⋂ n : ℕ,B (N+n)
  have bound (n : ℕ) : P (B n)≤ENNReal.ofReal ((t-approaching t n)*(∑ z,exits C z)) :=
    native_pair_bound C P law _ _ (approaching_lt t n).le
  have lim : Tendsto (fun n : ℕ=>ENNReal.ofReal ((t-approaching t n)*(∑ z,exits C z)))
      atTop (𝓝 0) := by
    have hh := ((tendsto_const_nhds (x:=t)).sub (approaching_lim t)).mul_const (∑ z,exits C z)
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
  have u0 (N : ℕ) : P (U N)=0 := by
    apply le_antisymm _ bot_le
    apply ge_of_tendsto (lim.comp (tendsto_add_atTop_nat N))
    apply Filter.Eventually.of_forall
    intro n
    exact (measure_mono (iInter_subset (fun n=>B
      (N+n)) n)).trans (by simpa [add_comm] using bound (N+n))
  have covered : {f : RegularPath X | Jump f x e t}⊆⋃ N,U N := by
    intro f hf
    obtain ⟨ne,fe,l,lt,left⟩ := hf
    have clos := (approaching_lim t).eventually (Ioi_mem_nhds lt)
    obtain ⟨N,hN⟩:=eventually_atTop.mp clos
    apply mem_iUnion.mpr
    refine ⟨N,mem_iInter.mpr (fun n=>?_ )⟩
    have g : l<approaching t (N+n) := hN (N+n) (by omega)
    change f.val (approaching t (N+n))≠f.val t
    rw [fe,left _ g (approaching_lt t _)]
    exact ne
  rw [ae_iff]
  simp only [not_not]
  apply measure_mono_null covered
  exact le_antisymm ((measure_iUnion_le U).trans (by simp [u0])) bot_le

end
end U12B176
