/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19FieldSectors.Stage1.RadialProfile

/-! # Histories -/

@[expose] public section

/- Source: LeanEinstein.FlatClockCMB -/
namespace LeanEinstein.FlatClock.CMB
noncomputable section
open Stage1Native Stage1Native.SharedAction V37WeakSourceBalance Filter Topology Set
open V37EightSiteScreening (matter)

/-- Research hypothesis: Ψ has positive density at every site and layer.
The reference density far from the body is shared across the comparison.
“CMB” names the proposed interpretation; this predicate specifies density. -/
structure Background (ambient : ℝ) (q : ℕ → State Site) : Prop where
  ambient_pos : 0 < ambient
  everywhere : ∀ n i, 0 < density ((q n).psi i)
  far_density : ∀ n, Tendsto (fun i => density ((q n).psi i)) cofinite (𝓝 ambient)

/-- A freely evolving sequence of layers with a positive timestep and the stated ambient
  condition. -/
structure Run (ambient : ℝ) where
  /-- Time increment of this run. -/
  h : ℝ
  positive : 0 < h
  /-- Field configuration at each discrete time. -/
  layer : ℕ → State Site
  free : ∀ n, EulerStepForSitePotential (incident 19) 1 h (layer n) (layer (n+1)) (layer (n+2))
  background : Background ambient layer

/-- The same positive ambient population is carried through every refinement. -/
structure Family (ambient : ℝ) where
  /-- Member of the refinement family at the given index. -/
  run : ℕ → Run ambient
  /-- Lattice spacing assigned to each refinement. -/
  spacing : ℕ → ℝ
  /-- Physical time unit assigned to each refinement. -/
  timeUnit : ℕ → ℝ
  spacing_pos : ∀ n, 0 < spacing n
  timeUnit_pos : ∀ n, 0 < timeUnit n
  space_limit : Tendsto spacing atTop (𝓝 0)
  time_limit : Tendsto (fun n => (run n).h*timeUnit n) atTop (𝓝 0)
  speedScaling : ∃ c>0, Tendsto (fun n => spacing n/timeUnit n) atTop (𝓝 c)

/-- Source-off control at the same ambient density as the sourced example. -/
theorem occupied_control : ∃ q : Run RunningBody.bath,
    q.h = 1/19 ∧ (∀ n i, density ((q.layer n).psi i) = RunningBody.bath) ∧
    ∀ n i, V37CycleClockLoad.clock (q.layer n) i = 10/19 := by
  let layer := HandoffTests.popHistory (10/19)
  have free := HandoffTests.populated_free (10/19) (by norm_num) (by norm_num)
  have pos : 0 < RunningBody.bath := by norm_num [RunningBody.bath,HandoffTests.populationSq]
  have uniform (n : ℕ) (i : Site) : density ((layer n).psi i) = RunningBody.bath := by
    apply (orbit_readings (h := 1/19) (by norm_num) (fun _ => 19*(10/19))
      (fun _ => RunningBody.bath) (fun _ => pos.le) _ n i).1
    intro j
    norm_num [V2.centeredPhaseRateSq,RunningBody.bath,HandoffTests.populationSq]
  have bg : Background RunningBody.bath layer :=
    ⟨pos, fun n i => (uniform n i).symm ▸ pos, fun n => by simp_rw [uniform]; exact
      tendsto_const_nhds⟩
  refine ⟨⟨1/19, by norm_num, layer, free, bg⟩, rfl, uniform, ?_⟩
  intro n i
  change V37CycleClockLoad.clock (HandoffTests.popHistory (10/19) n) i = _
  norm_num [V37CycleClockLoad.clock, V37CycleClockLoad.y, HandoffTests.popHistory,
    rotatingLayers, V2.clockAmplitude, V2.harmonicPhaseStep, V2.centeredPhaseRateSq,
    c3ScaleComplex, LeanDirac.c3ScaleReal, haloDirection, basis, density, Fin.sum_univ_three,
    Complex.normSq_apply]
  rw [show (⟨1,0⟩ : ℂ) = 1 by rfl]
  norm_num [chi0]

/-- The positive-density premise has an exact native witness with a weak body.
Its eight-site density excess is stationary even though Ψ is evolving.
The solved clock dent on this aligned example has zero inverse-radius coefficient. -/
theorem occupied_body :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∀ N, 0<N → N≤δ → ∃ q : Run RunningBody.bath,
      q.h=1/19 ∧
      (∀ n i, density ((q.layer n).psi i) = RunningBody.bath + matter N i) ∧
      (∀ n i, i ∈ exteriorUnitCore → V37CycleClockLoad.clock (q.layer n) i < 10/19) ∧
      (∀ n, Tendsto (fun i => V37CycleClockLoad.clock (q.layer n) i) cofinite (𝓝 (10/19))) ∧
      ∀ n, Tendsto (fun i => latticeRadius i*(1-19*V37CycleClockLoad.clock (q.layer n) i/10))
        cofinite (𝓝 0) := by
  obtain ⟨δ,size,src⟩ := RunningBody.fixed_bath_body
  refine ⟨δ,size,?_⟩
  intro N hn small
  obtain ⟨r,free,read,dent,far,tail⟩ := src N hn small
  let layer := rotatingLayers (1/19) 0 r (fun i => RunningBody.bath+matter N i)
  have pos : 0 < RunningBody.bath := by norm_num [RunningBody.bath,HandoffTests.populationSq]
  have bg : Background RunningBody.bath layer := by
    refine ⟨pos,?_,?_⟩
    · intro n i
      rw [(read n i).1]
      by_cases inside : i ∈ exteriorUnitCore <;> simp [matter,inside] <;> linarith
    · intro n
      apply tendsto_const_nhds.congr'
      filter_upwards [exteriorUnitCore.finite_toSet.compl_mem_cofinite] with i outside
      rw [(read n i).1]
      simp [matter, show i ∉ exteriorUnitCore from outside]
  refine ⟨⟨1/19,by norm_num,layer,free,bg⟩,rfl,fun n i => (read n i).1,?_,?_,?_⟩
  · intro n i inside
    change V37CycleClockLoad.clock (layer n) i < 10/19
    rw [(read n i).2]
    linarith [dent i inside]
  · intro n
    exact (far.div_const 19).congr fun i => (read n i).2.symm
  · intro n
    apply tail.congr
    intro i
    change _ = latticeRadius i*(1-19*V37CycleClockLoad.clock (layer n) i/10)
    rw [(read n i).2]; ring

end
end LeanEinstein.FlatClock.CMB
