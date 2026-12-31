/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.SchrodingerPoissonConvergence.ChargeFeedback
public import LeanPool.C19Ehrenfest.Readouts

/-! # Native directional matter momentum on a live polarized history -/

@[expose] public section

namespace C19Madelung

open LeanDirac C19SchrodingerPoisson C19Core.CoarseGraining
open Stage1Native.SharedAction LeanEinstein.Stage1.InfiniteDynamics
open LeanGauge.Matter (cross)
open scoped ComplexConjugate

noncomputable section

/-- Two initial layers for the invariant polarization used by the native
Schrödinger–Poisson construction. Both scalar components are complex. -/
structure Launch where
  /-- Native timestep. -/
  h : ℝ
  /-- Prepared matter at layer zero. -/
  p0 : Profile CubicSite
  /-- Prepared regulator at layer zero. -/
  c0 : Profile CubicSite
  /-- Prepared matter at layer one. -/
  p1 : Profile CubicSite
  /-- Prepared regulator at layer one. -/
  c1 : Profile CubicSite

/-- Exact polarized native history from the two prepared layers. -/
def Launch.layer (u : Launch) :=
  polarizedHistory u.h u.p0 u.c0 u.p1 u.c1

theorem Launch.layer_eq_native (u : Launch) (n : ℕ) :
    evolve u.h (infiniteState u.p0 u.c0) (infiniteState u.p1 u.c1) n =
      infiniteState (u.layer n).1 (u.layer n).2 :=
  infinite_history_eq u.h u.p0 u.c0 u.p1 u.c1 n

/-- Active exterior-area component in this polarization. -/
def Launch.area (u : Launch) (n : ℕ) : Profile CubicSite :=
  fun i => (u.layer n).2 i * (u.layer n).1 i

/-- Product of the two force-free extrapolates from the same committed layers. -/
def Launch.driftArea (u : Launch) (n : ℕ) : Profile CubicSite :=
  fun i => (2 * (u.layer (n + 1)).2 i - (u.layer n).2 i) *
    (2 * (u.layer (n + 1)).1 i - (u.layer n).1 i)

/-- Exact correction to the area extrapolate, including both reciprocal forces
and their product. The forces are evaluated at the same committed layer. -/
def Launch.forceAreaShift (u : Launch) (n : ℕ) : Profile CubicSite :=
  fun i =>
    let p := (u.layer (n + 1)).1
    let c := (u.layer (n + 1)).2
    let fp := psiForce infiniteC19 p c i
    let fc := chiForce infiniteC19 p c i
    (u.h : ℂ) ^ 2 *
      ((2 * c i - (u.layer n).2 i) * fp + (2 * p i - (u.layer n).1 i) * fc) +
      (u.h : ℂ) ^ 4 * fp * fc

theorem Launch.area_next_eq_drift_add_force (u : Launch) (n : ℕ) (i : CubicSite) :
    u.area (n + 2) i = u.driftArea n i + u.forceAreaShift n i := by
  unfold Launch.area Launch.driftArea Launch.forceAreaShift Launch.layer
  rw [C19SchrodingerPoisson.polarizedHistory]
  simp only [scalarCenteredStep]
  ring

/-- The first directional moment of the directed native matter current, in the
normalization of the C19 Ehrenfest momentum. -/
def directionalMomentum (axis : Fin 3) (w : Profile CubicSite) (i : CubicSite) : ℝ :=
  (∑ d : C19Neighbor, (c19Coord axis d : ℝ) * areaCurrent w i d) / 24

/-- The Ehrenfest observable acts on the exterior-area field in the native
balance. The factor is fixed by the V3.7 area normalization. -/
theorem momentum_eq_ehrenfest (axis : Fin 3) (w : Profile CubicSite) (i : CubicSite) :
    directionalMomentum axis w i = Ehrenfest.localMomentum axis w i / 361 := by
  have h (d : C19Neighbor) :
      (c19Coord axis d : ℝ) * areaCurrent w i d =
        (2 / 361) * (c19Weight d * (c19Coord axis d : ℝ) *
          (conj (w i) * w (infiniteC19Neighbor i d)).im) := by
    have hn : infiniteC19.neighbor i d = infiniteC19Neighbor i d := rfl
    rw [areaCurrent, hn]
    simp only [cross, Complex.star_def]
    ring
  have hcoord (d : C19Neighbor) :
      LeanEinstein.V37Substrate.c19Coord axis d = c19Coord axis d := rfl
  have hweight (d : C19Neighbor) :
      LeanEinstein.V37Substrate.c19Weight d = c19Weight d := rfl
  simp_rw [directionalMomentum, Ehrenfest.localMomentum, hcoord, hweight, h, ← Finset.mul_sum]
  ring

/-- A constant χ = 19 snapshot recovers the literal Ψ momentum used in
the homogeneous Ehrenfest comparison. This is a snapshot identity. -/
theorem momentum_uniform_chi (axis : Fin 3) (p : Profile CubicSite) (i : CubicSite) :
    directionalMomentum axis (fun j => 19 * p j) i =
      Ehrenfest.localMomentum axis p i := by
  have h (x y : ℂ) :
      (conj (19 * x) * (19 * y)).im = 361 * (conj x * y).im := by
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [momentum_eq_ehrenfest]
  unfold Ehrenfest.localMomentum
  simp only [h]
  have hsum : (∑ d : C19Neighbor, LeanEinstein.V37Substrate.c19Weight d *
      (LeanEinstein.V37Substrate.c19Coord axis d : ℝ) *
        (361 * (conj (p i) * p (infiniteC19Neighbor i d)).im)) =
      361 * ∑ d : C19Neighbor, LeanEinstein.V37Substrate.c19Weight d *
        (LeanEinstein.V37Substrate.c19Coord axis d : ℝ) *
          (conj (p i) * p (infiniteC19Neighbor i d)).im := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hsum]
  ring

/-- Both endpoint corrections and their product in the directed bond current. -/
def currentIncrement (w b : Profile CubicSite) (i : CubicSite) (d : C19Neighbor) : ℝ :=
  let j := infiniteC19.neighbor i d
  (2 * c19Weight d / 361) *
    (cross (b i) (w j) + cross (w i) (b j) + cross (b i) (b j))

theorem areaCurrent_add_sub (w b : Profile CubicSite) (i : CubicSite) (d : C19Neighbor) :
    areaCurrent (fun j => w j + b j) i d - areaCurrent w i d =
      currentIncrement w b i d := by
  simp [areaCurrent, currentIncrement, cross, Complex.mul_im]
  ring

/-- Exact change in a directed bond current split into extrapolation and the
action-derived live force correction. -/
theorem Launch.live_edge_momentum_balance (u : Launch) (n : ℕ) (i : CubicSite)
    (d : C19Neighbor) :
    areaCurrent (u.area (n + 2)) i d - areaCurrent (u.area (n + 1)) i d =
      areaCurrent (u.driftArea n) i d - areaCurrent (u.area (n + 1)) i d +
        currentIncrement (u.driftArea n) (u.forceAreaShift n) i d := by
  have h := funext (u.area_next_eq_drift_add_force n)
  rw [h]
  linear_combination areaCurrent_add_sub (u.driftArea n) (u.forceAreaShift n) i d

/-- Exact sitewise native momentum balance for any prepared pair. There is
no boundary, regulator freeze, small-amplitude or nonzero-density hypothesis. -/
theorem Launch.live_local_momentum_balance (u : Launch) (n : ℕ) (axis : Fin 3)
    (i : CubicSite) :
    directionalMomentum axis (u.area (n + 2)) i -
        directionalMomentum axis (u.area (n + 1)) i =
      directionalMomentum axis (u.driftArea n) i -
          directionalMomentum axis (u.area (n + 1)) i +
        (∑ d : C19Neighbor, (c19Coord axis d : ℝ) *
          currentIncrement (u.driftArea n) (u.forceAreaShift n) i d) / 24 := by
  have h : (∑ d : C19Neighbor, (c19Coord axis d : ℝ) *
      (areaCurrent (u.area (n + 2)) i d - areaCurrent (u.area (n + 1)) i d)) =
      ∑ d : C19Neighbor, (c19Coord axis d : ℝ) *
        (areaCurrent (u.driftArea n) i d - areaCurrent (u.area (n + 1)) i d +
          currentIncrement (u.driftArea n) (u.forceAreaShift n) i d) := by
    apply Finset.sum_congr rfl
    intro d _
    rw [u.live_edge_momentum_balance]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h
  unfold directionalMomentum
  linear_combination h / 24

/-- Coordinate moment of the signed, staggered native matter charge. -/
def Launch.chargeMoment (u : Launch) (s : Finset CubicSite) (axis : Fin 3)
    (n : ℕ) : ℝ :=
  ∑ i ∈ s, (i axis : ℝ) * linkCharge (fun k => (u.layer k).1) n i

/-- Directional matter momentum summed over a finite set of sites. -/
def totalMomentum (s : Finset CubicSite) (axis : Fin 3) (a : Profile CubicSite) : ℝ :=
  ∑ i ∈ s, directionalMomentum axis a i

/-- Exact coordinate moment of continuity. The sign uses the oriented link
charge and bond current conventions of the Schrödinger–Poisson provider. -/
theorem Launch.chargeMoment_step (u : Launch) (s : Finset CubicSite) (axis : Fin 3)
    (n : ℕ) (hs : ∀ i ∉ s, (u.layer (n + 1)).1 i = 0) :
    u.chargeMoment s axis (n + 1) - u.chargeMoment s axis n =
      -12 * u.h ^ 2 * totalMomentum s axis (u.area (n + 1)) := by
  have hw := live_weak_charge_step u.h u.p0 u.c0 u.p1 u.c1 n s
    (fun i => (i axis : ℝ)) hs
  change (∑ i ∈ s, (i axis : ℝ) *
      (linkCharge (fun k => (u.layer k).1) (n + 1) i -
        linkCharge (fun k => (u.layer k).1) n i)) =
    (u.h ^ 2 / 2) * ∑ i ∈ s, ∑ d : C19Neighbor,
      ((i axis : ℝ) - ((infiniteC19.neighbor i d) axis : ℝ)) *
        areaCurrent (u.area (n + 1)) i d at hw
  have hcoord (i : CubicSite) (d : C19Neighbor) :
      (i axis : ℝ) - ((infiniteC19.neighbor i d) axis : ℝ) = -(c19Coord axis d : ℝ) := by
    change (i axis : ℝ) - ((i axis + c19Coord axis d : ℤ) : ℝ) = _
    push_cast
    ring
  simp_rw [mul_sub, Finset.sum_sub_distrib, hcoord, neg_mul,
    Finset.sum_neg_distrib] at hw
  unfold Launch.chargeMoment totalMomentum directionalMomentum
  rw [← Finset.sum_div]
  linear_combination hw

/-- Two successive moments give the exact charge-moment second difference.
Compact initial matter suffices by native finite propagation. The initial
regulator profiles can have arbitrary extent and evolve in both steps. -/
theorem Launch.chargeMoment_second_difference (u : Launch) (s0 s1 : Finset CubicSite)
    (h0 : ∀ i ∉ s0, u.p0 i = 0) (h1 : ∀ i ∉ s1, u.p1 i = 0)
    (axis : Fin 3) (n : ℕ) :
    let s := matterSupport s0 s1 (n + 1) ∪ matterSupport s0 s1 (n + 2)
    u.chargeMoment s axis (n + 2) - 2 * u.chargeMoment s axis (n + 1) +
      u.chargeMoment s axis n =
      -12 * u.h ^ 2 * (totalMomentum s axis (u.area (n + 2)) -
        totalMomentum s axis (u.area (n + 1))) := by
  let s := matterSupport s0 s1 (n + 1) ∪ matterSupport s0 s1 (n + 2)
  have hleft : ∀ i ∉ s, (u.layer (n + 1)).1 i = 0 :=
    fun i hi => polarized_matter_supported u.h u.c0 u.c1 h0 h1 (n + 1) i
      (fun hm => hi (Finset.mem_union_left _ hm))
  have hright : ∀ i ∉ s, (u.layer (n + 2)).1 i = 0 :=
    fun i hi => polarized_matter_supported u.h u.c0 u.c1 h0 h1 (n + 2) i
      (fun hm => hi (Finset.mem_union_right _ hm))
  change u.chargeMoment s axis (n + 2) - 2 * u.chargeMoment s axis (n + 1) +
      u.chargeMoment s axis n = _
  linear_combination u.chargeMoment_step s axis (n + 1) hright -
    u.chargeMoment_step s axis n hleft

end
end C19Madelung
