/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19FieldSectors.Stage2.PopulatedFamily
public import LeanPool.C19FieldSectors.Stage2.C19GreenAsymptotic

/-! # Point Source -/

@[expose] public section

namespace LeanEinstein.Stage2
noncomputable section
open BigOperators Filter Topology Stage1Native Stage1Native.SharedAction V37WeakSourceBalance
def history (s : ℝ) := bodyHistory c19SliceKernel s

private theorem point_bound : BoundedProfile c19SliceKernel := by
  obtain ⟨M,hm,bound⟩ := c19_slice_kernel_inverse_distance_bound
  refine ⟨M+1,by linarith,?_,?_⟩
  · intro i
    exact ((bound i).trans (div_le_self hm (by linarith [lattice_radius_nonnegative i]))).trans
      (by linarith)
  · intro i
    rw [show FlatClock.L c19SliceKernel i = _ from c19_slice_kernel_fundamental i]
    split <;> simp <;> linarith

theorem kernel_decay : Tendsto c19SliceKernel cofinite (𝓝 0) := by
  have h := c19_slice_kernel_asymptotic.mul (tendsto_inv_atTop_zero.comp lattice_radius_tendsto)
  apply (show Tendsto (fun i : Site => (latticeRadius i*c19SliceKernel i)*(latticeRadius i)⁻¹)
    cofinite (𝓝 0) by simpa using h).congr'
  filter_upwards [lattice_radius_tendsto.eventually_gt_atTop 0] with i hi
  field_simp

/-- A matched reference at zero strength and free populated histories at every
sufficiently small strength, for all times and sites with a common clock at infinity. -/
theorem point_histories : ∀ᶠ s : ℝ in 𝓝 0, Stage1.FreelyEvolves (1/19) (history s) ∧
    ∀ n, (∀ i, 0 < density ((history s n).psi i)) ∧
      (∀ i, V37CycleClockLoad.clock (history s n) i = radius s (c19SliceKernel i)/19) ∧
      Tendsto (fun i => V37CycleClockLoad.clock (history s n) i) cofinite (𝓝 (χref/19)) := by
  exact body_histories c19SliceKernel point_bound kernel_decay

def relativeDent (s : ℝ) (n : ℕ) (i : Site) := bodyDent c19SliceKernel s n i

/-- The mass here is the sum of the first variations of the independently
measured two-layer energies. The exact nonlinear energy is never prescribed. -/
theorem measured_point_response (n : ℕ) :
    (∀ i, HasDerivAt (fun s => nativeEnergy (history s n) (history s (n+1)) i)
      (if i=0 then 12*D/χref else 0) 0) ∧
    (∀ i, HasDerivAt (fun s => relativeDent s n i) (c19SliceKernel i/χref) 0) ∧
    Tendsto (fun i => latticeRadius i * deriv (fun s => relativeDent s n i) 0) cofinite
      (𝓝 ((12*D/χref)/(4*Real.pi*(12*D)))) := by
  have measured := measured_body c19SliceKernel point_bound kernel_decay n
  have clock (i : Site) : HasDerivAt (fun s => relativeDent s n i) (c19SliceKernel i/χref) 0 :=
    measured.2 i
  refine ⟨?_,clock,?_⟩
  · intro i
    have e := measured.1 i
    rw [show FlatClock.L c19SliceKernel i = _ from c19_slice_kernel_fundamental i] at e
    split_ifs at e ⊢ <;> simpa [history] using e
  · simp only [(clock _).deriv,← mul_div_assoc]
    convert c19_slice_kernel_asymptotic.div_const χref using 2
    field_simp [background_interior.2.1.ne',Real.pi_ne_zero]


/-- First differentiate at fixed mesh and fixed physical point strength (s/a
in lattice units), then refine at fixed nonzero physical separation d. -/
theorem continuum_point (n : ℕ) (spacing : ℕ → ℝ) (offset : ℕ → Site)
    (steps : ∀ j, 0 < spacing j) (mesh : Tendsto spacing atTop (𝓝 0))
    {d : ℝ} (hd : 0 < d)
    (sep : Tendsto (fun j => spacing j * latticeRadius (offset j)) atTop (𝓝 d)) :
    Tendsto (fun j => deriv (fun s => relativeDent (s/spacing j) n (offset j)) 0)
      atTop (𝓝 (((12*D/χref)/(4*Real.pi*(12*D)))/d)) := by
  have pr j : HasDerivAt (fun s => relativeDent (s/spacing j) n (offset j))
      ((c19SliceKernel (offset j)/χref)*(1/spacing j)) 0 := by
    have hc := (measured_point_response n).2.1 (offset j)
    have e : (0:ℝ)/spacing j=0 := zero_div _
    have hc' : HasDerivAt (fun t : ℝ => relativeDent t n (offset j)) (c19SliceKernel (offset
      j)/χref) ((0:ℝ)/spacing j) := by rwa [e]
    have comp := hc'.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).div_const (spacing j))
    exact comp
  let rad := fun j => latticeRadius (offset j)
  have grow : Tendsto rad atTop atTop := by
    have k := tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨mesh,Eventually.of_forall steps⟩)
    have h := Filter.Tendsto.pos_mul_atTop hd sep k
    exact h.congr' (Eventually.of_forall fun j => by dsimp [rad]; field_simp [(steps j).ne'])
  have away : Tendsto offset atTop cofinite := by
    apply le_cofinite_iff_compl_singleton_mem.mpr
    intro i
    change ∀ᶠ j in atTop, offset j ≠ i
    filter_upwards [grow.eventually_gt_atTop (latticeRadius i)] with j hj
    intro h
    simp [rad,h] at hj
  have raw := ((c19_slice_kernel_asymptotic.comp away).div sep hd.ne').div_const χref
  have point := raw.congr' (f₂ := fun j => deriv (fun s => relativeDent (s/spacing j) n (offset
    j)) 0) (by
    filter_upwards [grow.eventually_gt_atTop 0] with j hj
    rw [(pr j).deriv]
    change (rad j*c19SliceKernel (offset j)/(spacing j*rad j))/χref=_
    field_simp [hj.ne',(steps j).ne'])
  convert point using 2
  field_simp [background_interior.2.1.ne',Real.pi_ne_zero,hd.ne']


end
end LeanEinstein.Stage2
