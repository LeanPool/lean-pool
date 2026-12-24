/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.LatticeDiracDerivation.Core.Stationarity
public import LeanPool.LatticeDiracDerivation.Core.OrbitTools

/-! # Native incident energy and site evolution -/

@[expose] public section

namespace LeanEinstein.Stage1
noncomputable section
open BigOperators Filter Topology Set V37Substrate
open Stage1Native.SharedAction (CubicSite infiniteGeometry)
/-- The site potential differentiated in the infinite-lattice existence proofs consists
precisely of the onsite term and the two directed copies of each incident V3.7 bond. -/
theorem incident_is_native (q : State CubicSite) (i : CubicSite) (p c : C3) :
    FlatClock.incident 19 q i p c = incidentPotential infiniteGeometry q i p c := by
  rw [incident_expansion]
  unfold FlatClock.incident springSourceSitePotential cubeTraceSitePotential
    chiSpatialIncidentEnergy FlatClock.well onsite radialWell chi0
  ring

/-- The site Euler equation holds on every consecutive triple of layers. -/
def FreelyEvolves (h : ℝ) (q : ℕ → State CubicSite) :=
  ∀ n, EulerStepForSitePotential (incidentPotential infiniteGeometry) 1 h
    (q n) (q (n+1)) (q (n+2))

open Stage1Native Stage1Native.SharedAction in
/-- For a history with zero Ψ field, a middle χ layer of density 361 and the χ
spring balance suffice for the full site Euler test at unit mass. -/
theorem vacuum_euler_step (q : ℕ → State CubicSite) (h : ℝ) (n : ℕ)
    (emptyAt : ∀ t i, (q t).psi i = c3Zero)
    (densityAt : ∀ i, density ((q (n + 1)).chi i) = 361)
    (balance : ∀ i j, (q (n + 2)).chi i j - 2 * (q (n + 1)).chi i j + (q n).chi i j =
      ((-(2 * h ^ 2) : ℝ) : ℂ) * scalarC19Laplacian infiniteGeometry
        (fun l => (q (n + 1)).chi l j) i) :
    EulerStepForSitePotential (incidentPotential infiniteGeometry) 1 h
      (q n) (q (n + 1)) (q (n + 2)) := by
  rw [← show FlatClock.incident 19 = incidentPotential infiniteGeometry from
    funext fun s => funext fun i => funext fun p => funext fun c =>
      incident_is_native s i p c]
  intro i u v
  let mid := q (n + 1)
  have empty (l) : mid.psi l = c3Zero := emptyAt _ _
  have componentZero (j : Fin 3) : c3Zero j = 0 := rfl
  have wedgeZero (l) : wedge (mid.chi l) (mid.psi l) = c3Zero := by
    rw [empty]
    funext j
    fin_cases j <;> simp [wedge, componentZero]
  have slope := v37_site_slope 19 mid i u v
  dsimp only at slope
  simp only [wedgeZero, scalarC19Laplacian, sub_self, mul_zero,
    Finset.sum_const_zero] at slope
  have pairZero (x : C3) : c3RealPair (fun _ => 0) x = 0 := c3_real_pair_zero_left x
  have densityZero : density c3Zero = 0 := by simp [density, componentZero]
  simp only [pairZero, empty, densityZero, c3_real_pair_zero_left, mul_zero, zero_mul,
    add_zero, zero_add] at slope
  have well := (((density_line_hasDerivAt (mid.chi i) v).sub_const (19 ^ 2)).pow 6).div_const
    (4 * 19 ^ 8)
  have line : c3Line (mid.chi i) v 0 = mid.chi i := by
    change c3Add (mid.chi i) (c3ScaleReal 0 v) = mid.chi i
    rw [c3_zero_scale, c3_add_zero_right]
  rw [line, densityAt i] at well
  norm_num at well
  refine ⟨chiSpatialIncidentVariation infiniteGeometry mid.chi i v, ?_, ?_⟩
  · change HasDerivAt (fun t => FlatClock.incident 19 mid i
        (c3Line (mid.psi i) u t) (c3Line (mid.chi i) v t)) _ 0
    rw [empty]
    convert slope.fun_add well using 1 <;> norm_num [FlatClock.incident, FlatClock.well]
  · have acceleration : (fun j => (q (n + 2)).chi i j - 2 * (q (n + 1)).chi i j +
        (q n).chi i j) = c3ScaleReal (-(2 * h ^ 2))
          (fun j => scalarC19Laplacian infiniteGeometry (fun l => mid.chi l j) i) :=
      funext (balance i)
    rw [acceleration, c3_real_pair_scale_left, spring_empty_force_pair]
    have psiAcceleration : (fun j => (q (n + 2)).psi i j - 2 * (q (n + 1)).psi i j +
        (q n).psi i j) = c3Zero := by
      funext j
      simp [emptyAt, componentZero]
    rw [psiAcceleration, c3_real_pair_zero_left]
    ring

end
end LeanEinstein.Stage1

namespace LeanEinstein.Stage2

/-- Site of the infinite cubic lattice. -/
abbrev Site := FlatClock.Site

end LeanEinstein.Stage2
