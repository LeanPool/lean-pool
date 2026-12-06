/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19FieldSectors.Stage2.PointSource

/-! # Extended -/

@[expose] public section

namespace LeanEinstein.Stage2
noncomputable section
open BigOperators Filter Topology Stage1Native Stage1Native.SharedAction V37WeakSourceBalance

/-- Finite superposition of translated C19 Green kernels weighted by source strength. -/
def potential (cut : Finset Site) (p : Site → ℝ) (i : Site) :=
  ∑ j ∈ cut, c19SliceKernel (i-j)*p j

theorem potential_facts (cut : Finset Site) (p : Site → ℝ) (out : ∀ i ∉ cut, p i = 0) :
    (∀ i, FlatClock.L (potential cut p) i=p i) ∧ BoundedProfile (potential cut p) ∧
    Tendsto (potential cut p) cofinite (𝓝 0) := by
  classical
  have trans (i j : Site) (d : C19Neighbor) :
      infiniteGeometry.neighbor i d - j = infiniteGeometry.neighbor (i-j) d := by
    funext k
    change i k + c19Coord k d - j k = i k - j k + c19Coord k d
    ring
  have row (i : Site) : FlatClock.L (potential cut p) i=p i := by
    unfold FlatClock.L radialLaplacian potential
    simp_rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    rw [Finset.sum_comm]
    calc _ = ∑ j ∈ cut, FlatClock.L c19SliceKernel (i-j)*p j := by
               apply Finset.sum_congr rfl
               intro j _
               unfold FlatClock.L radialLaplacian
               rw [Finset.sum_mul]
               exact Finset.sum_congr rfl fun d _ => by rw [trans]; ring
         _ = p i := by
               simp_rw [show ∀ j, FlatClock.L c19SliceKernel (i-j) = _ from
                 fun j => c19_slice_kernel_fundamental (i-j),sub_eq_zero,ite_mul,one_mul,zero_mul]
               by_cases h : i∈cut <;> simp [h,out]
  obtain ⟨M,hm,b⟩ := c19_slice_kernel_inverse_distance_bound
  let Q := ∑ j ∈ cut, |p j|
  have hq : 0 ≤ Q := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have dec (j : Site) : Tendsto (fun i : Site => c19SliceKernel (i-j)*p j) cofinite (𝓝 0) := by
    have sh := (sub_left_injective : Function.Injective (fun i : Site => i-j)).tendsto_cofinite
    simpa using (kernel_decay.comp sh).mul_const (p j)
  refine ⟨row,⟨M*Q+Q+1,by positivity,?_,?_⟩,?_⟩
  · intro i
    calc |potential cut p i| ≤ ∑ j ∈ cut, |c19SliceKernel (i-j)*p j| :=
      Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ j ∈ cut, M*|p j| := Finset.sum_le_sum fun j _ => by
               rw [abs_mul]
               apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
               exact (b _).trans (div_le_self hm (by linarith [lattice_radius_nonnegative (i-j)]))
         _ ≤ _ := by rw [← Finset.mul_sum]; dsimp [Q]; linarith
  · intro i
    rw [row]
    have pq : |p i| ≤ Q := by
      by_cases hi : i∈cut
      · exact Finset.single_le_sum (fun j _ => abs_nonneg (p j)) hi
      · simpa [out i hi] using hq
    linarith [mul_nonneg hm hq]
  · change Tendsto (fun i => ∑ j ∈ cut, c19SliceKernel (i-j)*p j) cofinite (𝓝 0)
    simpa using tendsto_finsetSum cut (fun j _ => dec j)

/-- A mesh of spacing a carries fixed physical source strength when the lattice
amplitude is s/a. Multiplication by a converts the site energy into a cell mass. -/
def cellEnergy (u : Site → ℝ) (a : ℝ) (t : ℕ) (i : Site) :=
  deriv (fun s => a*nativeEnergy (bodyHistory u (s/a) t) (bodyHistory u (s/a) (t+1)) i) 0

/-- First variation of the local clock deficit with source strength scaled by mesh spacing. -/
def cellDent (u : Site → ℝ) (a : ℝ) (t : ℕ) (i : Site) :=
  deriv (fun s => bodyDent u (s/a) t i) 0

theorem measured_cells (cut : Finset Site) (p : Site → ℝ) (out : ∀ i ∉ cut, p i = 0)
    (a : ℝ) (ha : 0 < a) (t : ℕ) :
    let u := potential cut p
    (∀ᶠ s : ℝ in 𝓝 0, Stage1.FreelyEvolves (1/19) (bodyHistory u (s/a)) ∧
      ∀ n, (∀ j, 0 < density ((bodyHistory u (s/a) n).psi j)) ∧
        Tendsto (fun j => V37CycleClockLoad.clock (bodyHistory u (s/a) n) j) cofinite (𝓝
          (χref/19))) ∧
    (∀ i, cellEnergy u a t i = (12*D/χref)*p i) ∧
    (∀ i, cellDent u a t i = u i/a/χref) ∧
    ∀ i, FlatClock.L (cellDent u a t) i / a^2 =
      (cellEnergy u a t i/a^3)/(12*D) := by
  intro u
  obtain ⟨row,hb,hd⟩ := potential_facts cut p out
  have res := measured_body u hb hd t
  have ds := (hasDerivAt_id' (0:ℝ)).div_const a
  have energy i : cellEnergy u a t i=(12*D/χref)*p i := by
    have h : HasDerivAt (fun s => nativeEnergy (bodyHistory u s t) (bodyHistory u s (t+1)) i)
        (12*D*FlatClock.L u i/χref) ((0:ℝ)/a) := by simpa using res.1 i
    have hc := ((h.comp 0 ds).const_mul a).deriv
    unfold cellEnergy
    refine hc.trans ?_
    change a * (12*D*FlatClock.L (potential cut p) i/χref * (1/a))=_
    rw [row]
    field_simp [ha.ne']
  have dent i : cellDent u a t i=u i/a/χref := by
    have h : HasDerivAt (fun s => bodyDent u s t i) (u i/χref) ((0:ℝ)/a) := by simpa using res.2 i
    have hc := (h.comp 0 ds).deriv
    unfold cellDent
    refine hc.trans ?_
    ring
  refine ⟨?_,energy,dent,?_⟩
  · have pull : Tendsto (fun s : ℝ => s/a) (𝓝 0) (𝓝 0) := by simpa using ds.continuousAt.tendsto
    filter_upwards [pull.eventually (body_histories u hb hd)] with s hs
    exact ⟨hs.1,fun n => ⟨(hs.2 n).1,(hs.2 n).2.2⟩⟩
  · intro i
    have lap : FlatClock.L (cellDent u a t) i = FlatClock.L u i/a/χref := by
      unfold FlatClock.L radialLaplacian
      simp_rw [dent,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [lap,energy]
    change FlatClock.L (potential cut p) i/a/χref/a^2=_
    rw [row]
    field_simp [ha.ne', background_interior.2.1.ne']

end
end LeanEinstein.Stage2
