/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.LatticeDiracDerivation.Core.VariationalTools

/-! # Orbit Tools -/

@[expose] public section

section
variable {Site : Type}

/- Source: LeanDirac.CornerRayAlgebra -/
namespace Stage1Native

noncomputable section
open BigOperators Complex

/-- Multiply each component of a complex triplet by a complex scalar. -/
def c3ScaleComplex (a : ℂ) (u : C3) : C3 :=
  fun component => a * u component

/-- Hermitian inner product, conjugate-linear in its first argument. -/
def c3Inner (u v : C3) : ℂ :=
  ∑ component, star (u component) * v component

theorem c3_real_pair_eq_inner_re (u v : C3) :
    c3RealPair u v = (c3Inner u v).re := by
  simp [LeanDirac.c3RealPair, c3Inner]

theorem c3_inner_self (u : C3) :
    c3Inner u u = (density u : ℂ) := by
  apply Complex.ext
  · simp [c3Inner, density, Fin.sum_univ_succ, Complex.normSq]
  · simp [c3Inner, density, Fin.sum_univ_succ, Complex.normSq]
    ring

theorem c3_real_pair_self (u : C3) : c3RealPair u u = density u := by
  rw [c3_real_pair_eq_inner_re, c3_inner_self]
  simp

theorem density_aligned_complex_scale (z : ℂ) (u : C3)
    (hu : density u = 1) :
    density (c3ScaleComplex z u) = Complex.normSq z := by
  unfold density c3ScaleComplex
  simp_rw [Complex.normSq_mul]
  change (∑ i, Complex.normSq (u i)) = 1 at hu
  rw [← Finset.mul_sum, hu, mul_one]

end
end Stage1Native


/- Source: LeanDirac.LocalizedCarrier -/
namespace Stage1Native

noncomputable section
open BigOperators Complex

/-- Weighted sum of site-minus-neighbor differences of a complex scalar. -/
def scalarC19Laplacian (geometry : C19Lattice Site)
    (field : Site → ℂ) (site : Site) : ℂ :=
  ∑ direction : C19Neighbor,
    (c19Weight direction : ℂ) *
      (field site - field (geometry.neighbor site direction))

/-- Pulling a field back by a map of sites that permutes the weighted neighbor stencil
commutes with the scalar C19 Laplacian. -/
theorem scalarC19Laplacian_equivariant (geometry : C19Lattice Site) (siteMap : Site → Site)
    (permutation : Equiv.Perm C19Neighbor)
    (weight : ∀ direction, c19Weight (permutation direction) = c19Weight direction)
    (neighbor : ∀ site direction, siteMap (geometry.neighbor site direction) =
      geometry.neighbor (siteMap site) (permutation direction))
    (field : Site → ℂ) (site : Site) :
    scalarC19Laplacian geometry (fun y => field (siteMap y)) site =
      scalarC19Laplacian geometry field (siteMap site) := by
  unfold scalarC19Laplacian
  apply Fintype.sum_equiv permutation
  intro direction
  simp only [weight, neighbor]

/-- Third coordinate vector in the internal triplet. -/
def haloDirection : C3 := basis 2

@[simp] theorem c3_real_pair_zero_left (u : C3) :
    c3RealPair c3Zero u = 0 := by
  simp [LeanDirac.c3RealPair, LeanDirac.c3Zero]

end
end Stage1Native


/- Source: LeanDirac.V2.BalancedClock -/
namespace Stage1Native.V2
noncomputable section

/-- The squared sine quadrature per unit time for a stable centered
harmonic recurrence of squared frequency k. -/
def centeredPhaseRateSq (dt k : ℝ) : ℝ := k * (1 - dt^2 * k / 4)

/-- One unit phase step for a homogeneous centered harmonic recurrence. -/
def harmonicPhaseStep (dt k : ℝ) : ℂ :=
  ⟨1 - dt^2 * k / 2, dt * Real.sqrt (centeredPhaseRateSq dt k)⟩

theorem harmonic_phase_step_laws (dt k : ℝ) (h : 0 ≤ centeredPhaseRateSq dt k) :
    let q := harmonicPhaseStep dt k
    Complex.normSq q = 1 ∧ q^2 = ((2-dt^2*k : ℝ) : ℂ)*q-1 := by
  have hs := Real.sq_sqrt h
  unfold centeredPhaseRateSq at hs
  constructor
  · change (1-dt^2*k/2)*(1-dt^2*k/2) + (dt*_)*(dt*_) = 1
    unfold centeredPhaseRateSq
    linear_combination dt^2 * hs
  · apply Complex.ext
    · simp only [sq, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
        Complex.ofReal_im, harmonicPhaseStep, zero_mul, sub_zero]
      unfold centeredPhaseRateSq
      linear_combination -dt^2 * hs
    · simp [harmonicPhaseStep, sq, Complex.mul_im]
      ring

end
end Stage1Native.V2


/- Source: LeanDirac.V2.RestOrbit -/
namespace Stage1Native.V2
open Complex
noncomputable section

/-- One exact scalar clock, including the current amplitude and time layer. -/
def clockAmplitude (x dt k : ℝ) (n : ℕ) : ℂ :=
  harmonicPhaseStep dt k ^ n * (Real.sqrt x : ℝ)

theorem clock_norm (x dt k : ℝ) (n : ℕ) (h : 0 ≤ centeredPhaseRateSq dt k) :
    normSq (clockAmplitude x dt k n) = normSq ((Real.sqrt x : ℝ) : ℂ) := by
  simp [clockAmplitude, map_pow, (harmonic_phase_step_laws dt k h).1]

theorem clock_recurrence (x dt k : ℝ) (n : ℕ) (h : 0 ≤ centeredPhaseRateSq dt k) :
    clockAmplitude x dt k (n+2) = 2 * clockAmplitude x dt k (n+1) -
      clockAmplitude x dt k n + (dt^2 : ℂ) * (-(k : ℂ) * clockAmplitude x dt k (n+1)) := by
  have eq := (harmonic_phase_step_laws dt k h).2
  simp only [clockAmplitude, pow_add, pow_one]
  rw [eq]
  push_cast
  ring

end
end Stage1Native.V2


/- Source: LeanDirac.SharedAction.Radial -/
namespace Stage1Native.SharedAction

noncomputable section
open BigOperators

/-- Native C19 bond weight divided by six. -/
def normalizedWeight (d : C19Neighbor) : ℝ := c19Weight d / 6

/-- Positive-sign lattice Laplacian using the normalized C19 weights. -/
def radialLaplacian (g : C19Lattice Site) (q : Site → ℝ) (i : Site) : ℝ :=
  ∑ d, normalizedWeight d * (q i - q (g.neighbor i d))

/-- Triple of integer lattice coordinates. -/
abbrev CubicSite := Fin 3 → ℤ

/-- Reciprocal C19 neighbor map on the infinite cubic lattice. -/
def infiniteGeometry : C19Lattice CubicSite where
  neighbor i d a := i a + c19Coord a d
  neighbor_reverse i d := by
    ext a
    simp [c19_reverse_coord]

end
end Stage1Native.SharedAction

/- Source: LeanEinstein.WeakFieldFlux -/
namespace LeanEinstein

open BigOperators Stage1Native Stage1Native.SharedAction
open Filter Topology

noncomputable section

/-- The eight sites at the corners of the occupied unit cube. -/
def exteriorUnitCore : Finset CubicSite :=
  Finset.univ.image fun i : Fin 3 → Fin 2 => fun a => ((i a).val : ℤ)

theorem mem_exterior_unit_core (i : CubicSite) :
    i ∈ exteriorUnitCore ↔ ∀ a, i a = 0 ∨ i a = 1 := by
  classical
  unfold exteriorUnitCore
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u, _, rfl⟩ a
    change ((u a).val : ℤ) = 0 ∨ ((u a).val : ℤ) = 1
    have h := (u a).isLt
    omega
  · intro h
    let u : Fin 3 → Fin 2 := fun a => if i a = 0 then 0 else 1
    refine ⟨u, Finset.mem_univ _, funext fun a => ?_⟩
    rcases h a with ha | ha <;> simp [u, ha]

end
end LeanEinstein

/- Source: LeanEinstein.ChiInfiniteCore -/
namespace LeanEinstein

noncomputable section
open Stage1Native Stage1Native.SharedAction BigOperators Complex

theorem trial_bond_direction (c p c' p' w : C3) (a : ℝ) :
    HasDerivAt (fun t : ℝ => a*density (difference w (wedge (c3Line c c' t) (c3Line p p' t))))
      (a*(2*c3RealPair (difference w (wedge c p)) (c3Add (wedge c' p) (wedge c p')))) 0 := by
  have h := (density_quadratic_line_hasDerivAt (difference w (wedge c p))
    (c3Add (wedge c' p) (wedge c p')) (wedge c' p')).const_mul a
  convert h using 1
  funext t
  let q : State Unit := ⟨fun _ => p, fun _ => c⟩
  let v : State Unit := ⟨fun _ => p', fun _ => c'⟩
  have hw := wedge_state_line_exact q v () t
  change wedge (c3Line c c' t) (c3Line p p' t) =
    c3QuadraticLine (wedge c p) (c3Add (wedge c' p) (wedge c p')) (wedge c' p') t at hw
  rw [hw]
  congr 2
  funext k
  simp [difference, LeanDirac.c3QuadraticLine, LeanDirac.c3Add, LeanDirac.c3ScaleReal]
  ring

open Stage1Native.V2 (clockAmplitude centeredPhaseRateSq clock_norm)

theorem infinite_clock_density (x dt k : ℝ) (n : ℕ) (hx : 0 ≤ x)
    (hk : 0 ≤ centeredPhaseRateSq dt k) : normSq (clockAmplitude x dt k n) = x := by
  rw [clock_norm x dt k n hk, normSq_ofReal, ← sq, Real.sq_sqrt hx]

end
end LeanEinstein

/- Source: LeanEinstein.ChiAmbientEnergy -/
namespace LeanEinstein

noncomputable section
open BigOperators Filter Topology Complex Stage1Native Stage1Native.SharedAction
open Stage1Native.V2 (clockAmplitude harmonicPhaseStep centeredPhaseRateSq)

theorem clock_endpoint_density (x dt k : ℝ) (n : ℕ) (hx : 0 ≤ x)
    (hk : 0 ≤ centeredPhaseRateSq dt k) (ray : C3) (hr : density ray = 1) :
    density (difference (c3ScaleComplex (clockAmplitude x dt k n) ray)
      (c3ScaleComplex (clockAmplitude x dt k (n+1)) ray)) = dt^2*x*k := by
  have hDiff : ∀ a b : ℂ, difference (c3ScaleComplex a ray) (c3ScaleComplex b ray) =
      c3ScaleComplex (b-a) ray := by
    intro a b
    funext j
    simp [difference,c3ScaleComplex,sub_mul]
  rw [hDiff,density_aligned_complex_scale _ _ hr]
  have hStep : clockAmplitude x dt k (n+1)-clockAmplitude x dt k n =
      clockAmplitude x dt k n*(harmonicPhaseStep dt k-1) := by
    simp only [clockAmplitude,pow_succ]
    ring
  rw [hStep,normSq_mul,infinite_clock_density x dt k n hx hk]
  have hNorm : normSq (harmonicPhaseStep dt k-1) = dt^2*k := by
    change (1-dt^2*k/2-1)*(1-dt^2*k/2-1)+
      (dt*Real.sqrt (centeredPhaseRateSq dt k)-0)*(dt*Real.sqrt (centeredPhaseRateSq dt k)-0) = _
    calc
      _ = (dt^2*k/2)^2 + dt^2*(Real.sqrt (centeredPhaseRateSq dt k))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hk]; unfold centeredPhaseRateSq; ring
  rw [hNorm]
  ring

end
end LeanEinstein

/- Source: LeanEinstein.ChiSourceUniversality -/
namespace LeanEinstein

noncomputable section
open BigOperators Filter Topology Stage1Native Stage1Native.SharedAction Complex
open Stage1Native.V2 (clockAmplitude clock_recurrence centeredPhaseRateSq)

theorem clock_acceleration_scaled (x dt k : ℝ) (ray : C3)
    (hk : 0 ≤ centeredPhaseRateSq dt k) (n : ℕ) :
    let f (m : ℕ) := c3ScaleComplex (clockAmplitude x dt k m) ray
    (fun j => f (n+2) j-2*f (n+1) j+f n j) = c3ScaleReal (-(dt^2*k)) (f (n+1)) := by
  have h := clock_recurrence x dt k n hk
  funext j
  simp only [c3ScaleComplex,LeanDirac.c3ScaleReal]
  rw [h]
  push_cast
  ring

end
end LeanEinstein

/- Source: LeanEinstein.ChiMatterOrientation -/
namespace LeanEinstein

noncomputable section
open BigOperators Filter Topology Stage1Native Stage1Native.SharedAction Complex
open Stage1Native.V2 (clockAmplitude centeredPhaseRateSq)

/-- Sitewise variational equation on three layers for a given incident potential. -/
def EulerStepForSitePotential
    (sitePotential : State CubicSite → CubicSite → C3 → C3 → ℝ)
    (B dt : ℝ) (prev q next : State CubicSite) : Prop :=
  ∀ (i : CubicSite) (p c : C3), ∃ grad : ℝ,
    HasDerivAt (fun t => sitePotential q i
      (c3Line (q.psi i) p t) (c3Line (q.chi i) c t)) grad 0 ∧
    c3RealPair (fun j => next.psi i j - 2*q.psi i j + prev.psi i j) p +
      B*c3RealPair (fun j => next.chi i j - 2*q.chi i j + prev.chi i j) c + dt^2*grad = 0

end
end LeanEinstein

/- Source: LeanEinstein.C19Green -/
namespace LeanEinstein

noncomputable section
open Stage1Native Stage1Native.SharedAction BigOperators Filter Topology

/-- Radius for the rotationally normalized continuum coefficient. -/
def latticeRadius (i : CubicSite) : ℝ :=
  ‖WithLp.toLp 2 (fun a : Fin 3 => (i a : ℝ))‖

theorem lattice_radius_nonnegative (i : CubicSite) : 0 ≤ latticeRadius i :=
  norm_nonneg _

theorem lattice_coordinate_le_radius (i : CubicSite) (a : Fin 3) :
    |(i a : ℝ)| ≤ latticeRadius i :=
  PiLp.norm_apply_le (WithLp.toLp 2 (fun a : Fin 3 => (i a : ℝ))) a

theorem lattice_radius_sub_add (i j : CubicSite) :
    latticeRadius i ≤ latticeRadius (i-j) + latticeRadius j := by
  unfold latticeRadius
  let qi := WithLp.toLp 2 (fun a : Fin 3 => (i a : ℝ))
  let qj := WithLp.toLp 2 (fun a : Fin 3 => (j a : ℝ))
  have he : WithLp.toLp 2 (fun a : Fin 3 => ((i-j) a : ℝ)) = qi-qj := by
    apply PiLp.ext
    intro a
    exact Int.cast_sub (i a) (j a)
  rw [he]
  simpa only [add_comm] using norm_le_insert' qi qj

theorem lattice_radius_tendsto :
    Tendsto latticeRadius cofinite atTop := by
  rw [tendsto_atTop]
  intro M
  rw [Filter.eventually_cofinite]
  let L : ℤ := ⌈max M 0⌉
  let S : Set CubicSite := {i | ∀ a, i a ∈ Set.Icc (-L) L}
  have hS : S.Finite := by
    apply (Set.Finite.pi fun _ : Fin 3 => Set.finite_Icc (-L) L).subset
    intro i hi
    exact fun a _ => hi a
  refine hS.subset ?_
  intro i hi a
  have hiM : latticeRadius i < M := lt_of_not_ge hi
  have hM : M ≤ (L : ℝ) := le_trans (le_max_left _ _) (Int.le_ceil _)
  have hA := (lattice_coordinate_le_radius i a).trans (hiM.le.trans hM)
  exact ⟨by exact_mod_cast (abs_le.mp hA).1, by exact_mod_cast (abs_le.mp hA).2⟩

end
end LeanEinstein

/- Source: LeanEinstein.ProbeTailBonds -/
namespace LeanEinstein

noncomputable section
open Filter Topology BigOperators Stage1Native Stage1Native.SharedAction

private theorem probe_radius_neg (i : CubicSite) : latticeRadius (-i) = latticeRadius i := by
  unfold latticeRadius
  have h : WithLp.toLp 2 (fun j : Fin 3 => ((-i) j:ℝ)) =
      -(WithLp.toLp 2 (fun j : Fin 3 => (i j:ℝ))) := by
    apply PiLp.ext
    intro j
    exact Int.cast_neg _
  rw [h,norm_neg]

theorem probe_bond_radius_variation (i d : CubicSite) :
    |latticeRadius (i+d)-latticeRadius i| ≤ latticeRadius d := by
  rw [abs_le]
  have h₁ := lattice_radius_sub_add (i+d) i
  have h₂ := lattice_radius_sub_add i (i+d)
  rw [add_sub_cancel_left] at h₁
  rw [show i-(i+d)=-d by abel,probe_radius_neg] at h₂
  constructor <;> linarith only [h₁,h₂]

end
end LeanEinstein

/- Source: LeanEinstein.ChiSpatialKinetic -/
namespace LeanEinstein

noncomputable section
open BigOperators Stage1Native Stage1Native.SharedAction

/-- Incident energy counts both directions of each native edge. -/
def chiSpatialIncidentEnergy (g : C19Lattice Site) (c : Site → C3) (i : Site) (v : C3) : ℝ :=
  ∑ n : C19Neighbor, c19Weight n * density (difference (c (g.neighbor i n)) v)

/-- Contribution of the directed χ bonds to a variation at one site. -/
def chiSpatialIncidentVariation (g : C19Lattice Site) (c : Site → C3)
    (i : Site) (v : C3) : ℝ :=
  2 * ∑ n : C19Neighbor, c19Weight n * c3RealPair (difference (c (g.neighbor i n)) (c i)) v

theorem chi_spatial_incident_hasDerivAt (g : C19Lattice Site) (c : Site → C3) (i : Site) (v : C3) :
    HasDerivAt (fun t => chiSpatialIncidentEnergy g c i (c3Line (c i) v t))
      (chiSpatialIncidentVariation g c i v) 0 := by
  have line (u w : C3) (t : ℝ) : difference u (c3Line w v t) = c3Line (difference u w) v t := by
    funext k
    simp [difference, LeanDirac.c3Line, LeanDirac.c3Add, LeanDirac.c3ScaleReal]
    ring
  unfold chiSpatialIncidentEnergy chiSpatialIncidentVariation
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro n _
  simp_rw [line]
  convert (density_line_hasDerivAt _ _).const_mul (c19Weight n) using 1
  ring

end
end LeanEinstein

/- Source: LeanEinstein.CubicalTraceActionTrial -/
namespace LeanEinstein
noncomputable section
open BigOperators Filter Topology Stage1Native Stage1Native.SharedAction
open Stage1Native.V2 (clockAmplitude centeredPhaseRateSq)

/-- Site potential evaluated with trial field values and fixed neighbor data. -/
def cubeTraceSitePotential (g : C19Lattice Site) (R : ℝ) (q : State Site) (i : Site)
    (p c : C3) : ℝ :=
  density c*density p/2 + (∑ n : C19Neighbor, c19Weight n/R^2 * density
    (difference (wedge (q.chi (g.neighbor i n)) (q.psi (g.neighbor i n))) (wedge c p))) +
    chiSpatialIncidentEnergy g q.chi i c

end
end LeanEinstein


/- Source: LeanEinstein.V37SpringSource -/
namespace LeanEinstein
noncomputable section
open BigOperators Filter Topology Stage1Native Stage1Native.SharedAction
open Stage1Native.V2 (clockAmplitude centeredPhaseRateSq)

/-- Native incident energy with both directed copies of every varying bond. -/
def springSourceSitePotential (g : C19Lattice Site) (R : ℝ) (q : State Site) (i : Site)
    (p c : C3) : ℝ :=
  cubeTraceSitePotential g R q i p c + density p^2/4

end
end LeanEinstein

/- Source: LeanEinstein.V37SiteVariation -/
namespace LeanEinstein
noncomputable section
open BigOperators Complex Stage1Native Stage1Native.SharedAction

theorem spring_empty_force_pair (c : CubicSite → C3) (i : CubicSite) (v : C3) :
    chiSpatialIncidentVariation infiniteGeometry c i v =
      2*c3RealPair (fun k => scalarC19Laplacian infiniteGeometry (fun j => c j k) i) v := by
  unfold chiSpatialIncidentVariation
  congr 1
  simp only [LeanDirac.c3RealPair, difference, scalarC19Laplacian, Finset.sum_mul, Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_assoc, Complex.re_ofReal_mul]

/-- Full first variation, expressed using the spatial differences of the two live quantities. -/
theorem v37_site_slope (R : ℝ) (s : State CubicSite) (i : CubicSite) (u v : C3) :
    let c := s.chi i
    let p := s.psi i
    let W := fun j => wedge (s.chi j) (s.psi j)
    let D := c3Add (wedge v p) (wedge c u)
    HasDerivAt (fun t => springSourceSitePotential infiniteGeometry R s i
      (c3Line p u t) (c3Line c v t))
      ((density c + density p)*c3RealPair p u + density p*c3RealPair c v +
       2/R^2*c3RealPair (fun l => scalarC19Laplacian infiniteGeometry (fun j => W j l) i) D +
       chiSpatialIncidentVariation infiniteGeometry s.chi i v) 0 := by
  intro c p W D
  have hb := HasDerivAt.fun_sum (u := Finset.univ) fun (n : C19Neighbor) _ =>
    trial_bond_direction c p v u (W (infiniteGeometry.neighbor i n)) (c19Weight n/R^2)
  have h := (((((density_line_hasDerivAt c v).fun_mul (density_line_hasDerivAt p
    u)).div_const 2).fun_add hb).fun_add
    (chi_spatial_incident_hasDerivAt infiniteGeometry s.chi i v)).fun_add
      (((density_line_hasDerivAt p u).pow 2).div_const 4)
  apply h.congr_deriv
  have hl (a b : C3) : c3Line a b 0 = a := by
    simp [LeanDirac.c3Line]
  simp only [hl,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  have hb' : (∑ n, c19Weight n/R^2*(2*c3RealPair
      (difference (W (infiniteGeometry.neighbor i n)) (W i)) D)) =
      2/R^2*c3RealPair (fun l => scalarC19Laplacian infiniteGeometry (fun j => W j l) i) D := by
    have e := spring_empty_force_pair W i D
    unfold chiSpatialIncidentVariation at e
    rw [show (∑ n, c19Weight n/R^2*(2*c3RealPair
        (difference (W (infiniteGeometry.neighbor i n)) (W i)) D)) =
        (∑ n, c19Weight n*c3RealPair (difference (W (infiniteGeometry.neighbor i n)) (W i))
          D)*2/R^2 by
          simp only [div_eq_mul_inv,Finset.sum_mul]; apply Finset.sum_congr rfl; intro n _; ring]
    rw [mul_comm _ 2,e]
    ring
  change _ + (∑ n, c19Weight n/R^2*(2*c3RealPair (difference (W (infiniteGeometry.neighbor i n))
    (W i)) D)) + _ + _ = _
  rw [hb']
  ring

end
end LeanEinstein

end

/- Source: LeanEinstein.V37WeakSourceBalance -/
namespace LeanEinstein.V37WeakSourceBalance
noncomputable section
open BigOperators Filter Topology Stage1Native Stage1Native.SharedAction

/-- Common χ rotation with arbitrary localized Ψ phase advances. -/
def rotatingLayers (h K : ℝ) (f ρ : CubicSite → ℝ) (n : ℕ) : State CubicSite :=
  ⟨fun i => c3ScaleComplex (V2.clockAmplitude (ρ i) h (f i ^ 2 + ρ i) n) haloDirection,
   fun i => c3ScaleComplex (V2.clockAmplitude 1 h K n) (c3ScaleReal (f i) haloDirection)⟩

end
end LeanEinstein.V37WeakSourceBalance

/- Source: LeanEinstein.V37CycleClockLoad -/
namespace LeanEinstein.V37CycleClockLoad
noncomputable section
open BigOperators Filter Topology Stage1Native Stage1Native.SharedAction
open V37WeakSourceBalance

/-- Squared magnitude of the local χ triplet. -/
def y (q : State CubicSite) (i : CubicSite) := density (q.chi i)

/-- Local magnitude-clock reading normalized by the reference χ magnitude. -/
def clock (q : State CubicSite) (i : CubicSite) := Real.sqrt (y q i)/chi0

end
end LeanEinstein.V37CycleClockLoad

/- Source: LeanEinstein.V37EightSiteScreening -/
namespace LeanEinstein.V37EightSiteScreening
noncomputable section
open BigOperators Filter Topology Stage1Native Stage1Native.SharedAction
open V37CycleClockLoad V37WeakSourceBalance

/-- Site of the infinite cubic lattice. -/
abbrev Site := CubicSite
/-- Excess population supported on the eight sites of the unit core. -/
def matter (N : ℝ) (i : Site) := if i ∈ exteriorUnitCore then N else 0


end
end LeanEinstein.V37EightSiteScreening

/- Source: LeanEinstein.FlatClockCore -/
namespace LeanEinstein.FlatClock
noncomputable section
open BigOperators Filter Topology Set Stage1Native Stage1Native.SharedAction
open scoped ENNReal
/-- Site of the infinite cubic lattice. -/
abbrev Site := CubicSite
/-- Normalized radial Laplacian of the infinite cubic lattice. -/
abbrev L := radialLaplacian infiniteGeometry
/-- Radial energy as a function of the reference magnitude and the squared field magnitude. -/
def well (R y : ℝ) := (y-R^2)^6/(4*R^8)
/-- Radial equation combining the lattice Laplacian, local population and restoring term. -/
def load (R : ℝ) (rho r : Site → ℝ) (i : Site) :=
  12*L r i+(rho i+3*((r i)^2-R^2)^5/R^8)*r i

end
end LeanEinstein.FlatClock

/- Source: LeanEinstein.FlatClockOrbit -/
namespace LeanEinstein.FlatClock
noncomputable section
open BigOperators Filter Topology Set Stage1Native Stage1Native.SharedAction V37WeakSourceBalance
/-- Incident site potential including the radial well. -/
def incident (R : ℝ) (q : State CubicSite) (i : CubicSite) (p c : C3) :=
  springSourceSitePotential infiniteGeometry R q i p c + well R (density c)

/-- Variational condition for all directions at one site on three successive layers. -/
def FlatRow (R h : ℝ) (a b c : State CubicSite) (i : CubicSite) :=
  ∀ p v : C3, ∃ g : ℝ, HasDerivAt (fun t => incident R b i
    (c3Line (b.psi i) p t) (c3Line (b.chi i) v t)) g 0 ∧
    c3RealPair (fun j => c.psi i j-2*b.psi i j+a.psi i j) p +
    1*c3RealPair (fun j => c.chi i j-2*b.chi i j+a.chi i j) v + h^2*g=0

/-- Both full field variations at one site, including every incident bond. -/
theorem flat_rotating_site_iff (R h K : ℝ) (hh : h ≠ 0) (f ρ : CubicSite → ℝ)
    (occ : ∀ i, 0 ≤ ρ i) (hk : 0 ≤ V2.centeredPhaseRateSq h K)
    (hp : ∀ i, 0 ≤ V2.centeredPhaseRateSq h (f i ^ 2 + ρ i)) (m : ℕ) :
    let q := rotatingLayers h K f ρ
    ∀ i, FlatRow R h (q m) (q (m+1)) (q (m+2)) i ↔
      12*radialLaplacian infiniteGeometry f i + (3*(f i^2-R^2)^5/R^8+ρ i-K)*f i = 0 := by
  intro q site
  let s := q (m+1)
  let ray := c3ScaleComplex (V2.clockAmplitude 1 h K (m+1)) haloDirection
  have unit : density haloDirection=1 := by simp [density,haloDirection,basis]
  have ur : density ray=1 := (density_aligned_complex_scale _ _ unit).trans
    (infinite_clock_density _ _ _ _ (by norm_num) hk)
  have ps (i) : density (s.psi i)=ρ i := (density_aligned_complex_scale _ _ unit).trans
    (infinite_clock_density _ _ _ _ (occ i) (hp i))
  have eqc (i) : s.chi i=c3ScaleReal (f i) ray := by
    funext k
    dsimp [s,q,rotatingLayers,ray,c3ScaleReal,LeanDirac.c3ScaleReal,c3ScaleComplex]
    ring
  have cs (i) : density (s.chi i)=f i^2 := by
    rw [eqc]; change density (c3ScaleComplex (f i:ℂ) ray)=_
    rw [density_aligned_complex_scale _ _ ur, Complex.normSq_ofReal,sq]
  have wedgeZero (i) : wedge (s.chi i) (s.psi i)=c3Zero := by
    funext k
    fin_cases k <;> simp [s,q,rotatingLayers,c3ScaleComplex,LeanDirac.c3ScaleReal,
      haloDirection,basis,wedge,LeanDirac.c3Zero]
  have residual (i : CubicSite) (p c : C3) :
      ∃ a, HasDerivAt (fun t => incident R s i (c3Line (s.psi i) p t)
        (c3Line (s.chi i) c t)) a 0 ∧
      c3RealPair (fun j => (q (m+2)).psi i j-2*s.psi i j+(q m).psi i j) p +
        1*c3RealPair (fun j => (q (m+2)).chi i j-2*s.chi i j+(q m).chi i j) c + h^2*a =
        h^2*c3RealPair ray c*(12*radialLaplacian infiniteGeometry f i+(3*(f i^2-R^2)^5/R^8+ρ
          i-K)*f i) := by
    have spring : chiSpatialIncidentVariation infiniteGeometry s.chi i c =
        (12*radialLaplacian infiniteGeometry f i)*c3RealPair ray c := by
      unfold chiSpatialIncidentVariation radialLaplacian normalizedWeight
      simp only [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      have eq : difference (s.chi (infiniteGeometry.neighbor i n)) (s.chi i) =
          c3ScaleReal (f i-f (infiniteGeometry.neighbor i n)) ray := by
        rw [eqc,eqc]
        funext k
        dsimp [difference,c3ScaleReal,LeanDirac.c3ScaleReal]
        push_cast
        ring
      rw [eq,c3_real_pair_scale_left]; ring
    have hd := v37_site_slope R s i p c
    dsimp only at hd
    simp only [wedgeZero,scalarC19Laplacian,sub_self,mul_zero,Finset.sum_const_zero] at hd
    have z : c3RealPair (fun _ : Fin 3 => (0:ℂ)) (c3Add (wedge c (s.psi i)) (wedge (s.chi i)
      p))=0 :=
      c3_real_pair_zero_left _
    rw [z,ps,cs,spring] at hd
    have well := (((density_line_hasDerivAt (s.chi i) c).sub_const (R^2)).pow 6).div_const (4*R^8)
    have line : c3Line (s.chi i) c 0 = s.chi i := by
      simp [LeanDirac.c3Line]
    refine ⟨_,hd.fun_add well,?_⟩
    have ap := clock_acceleration_scaled (ρ i) h (f i ^ 2 + ρ i) haloDirection (hp i) m
    have ac := clock_acceleration_scaled 1 h K (c3ScaleReal (f i) haloDirection) hk m
    change (fun j => (q (m+2)).psi i j-2*s.psi i j+(q m).psi i j)=
      c3ScaleReal (-(h^2*(f i ^ 2 + ρ i))) (s.psi i) at ap
    change (fun j => (q (m+2)).chi i j-2*s.chi i j+(q m).chi i j)=
      c3ScaleReal (-(h^2*K)) (s.chi i) at ac
    rw [ap,ac,line,cs,eqc]
    simp only [c3_real_pair_scale_left]
    ring
  constructor
  · intro step
    obtain ⟨a,ha,ea⟩ := step c3Zero ray
    obtain ⟨b,hb,eb⟩ := residual site c3Zero ray
    rw [hb.unique ha,ea,c3_real_pair_self,ur,mul_one] at eb
    exact (mul_eq_zero.mp eb.symm).resolve_left (pow_ne_zero _ hh)
  · intro balance p c
    obtain ⟨a,ha,ea⟩ := residual site p c
    exact ⟨a,ha,by simpa [balance] using ea⟩

/-- Exact equivalence for both fields at every site in the infinite lattice.
The test directions in the Euler equation range over both complete triplets. -/
theorem flat_rotating_step_iff (R h K : ℝ) (hh : h ≠ 0) (f ρ : CubicSite → ℝ)
    (occ : ∀ i, 0 ≤ ρ i) (hk : 0 ≤ V2.centeredPhaseRateSq h K)
    (hp : ∀ i, 0 ≤ V2.centeredPhaseRateSq h (f i ^ 2 + ρ i)) (m : ℕ) :
    let q := rotatingLayers h K f ρ
    EulerStepForSitePotential (incident R) 1 h (q m) (q (m+1)) (q (m+2)) ↔
      ∀ i, 12*radialLaplacian infiniteGeometry f i + (3*(f i^2-R^2)^5/R^8+ρ i-K)*f i = 0 :=
  forall_congr' (flat_rotating_site_iff R h K hh f ρ occ hk hp m)

/-- Direct native kinetic and potential readouts used in the aligned energy.
The full complex fields remain live in the Euler test above. -/
theorem orbit_readings {h : ℝ} (hh : h ≠ 0) (r ρ : Site → ℝ) (occ : ∀ i, 0 ≤ ρ i)
    (hp : ∀ i, 0 ≤ V2.centeredPhaseRateSq h (r i ^ 2 + ρ i)) (n : ℕ) (i : Site) :
    let q := rotatingLayers h 0 r ρ
    density ((q n).psi i)=ρ i ∧ (q n).chi i=c3ScaleReal (r i) haloDirection ∧
    wedge ((q n).chi i) ((q n).psi i)=c3Zero ∧
    (density (difference ((q n).psi i) ((q (n+1)).psi i))+
      density (difference ((q n).chi i) ((q (n+1)).chi i)))/(2*h^2)=ρ i*(r i ^ 2 + ρ i)/2 := by
  intro q
  have unit : density haloDirection=1 := by simp [density,haloDirection,basis]
  have phase : V2.harmonicPhaseStep h 0=1 := by
    apply Complex.ext <;> simp [V2.harmonicPhaseStep,V2.centeredPhaseRateSq]
  have fixed (m : ℕ) : (q m).chi i=c3ScaleReal (r i) haloDirection := by
    funext j; simp [q,rotatingLayers,V2.clockAmplitude,phase,c3ScaleComplex]
  refine ⟨(density_aligned_complex_scale _ _ unit).trans (infinite_clock_density _ _ _ _ (occ i)
    (hp i)),fixed n,?_,?_⟩
  · funext k
    fin_cases k <;> simp [q,rotatingLayers,c3ScaleComplex,LeanDirac.c3ScaleReal,
      haloDirection,basis,wedge,LeanDirac.c3Zero]
  · have kp := clock_endpoint_density (ρ i) h (r i ^ 2 + ρ i) n (occ i) (hp i) haloDirection unit
    change density (difference ((q n).psi i) ((q (n+1)).psi i))=_ at kp
    rw [kp,fixed,fixed]; simp [difference,density]; field_simp [hh]
end
end LeanEinstein.FlatClock

/- Source: LeanEinstein.FlatClockHandoffTests -/
namespace LeanEinstein.FlatClock.HandoffTests
noncomputable section
open Stage1Native Stage1Native.SharedAction V37WeakSourceBalance Filter Topology

/-- Squared Ψ amplitude in vacuum units on the aligned, stationary-χ
populated branch; the uniform χ Euler equation fixes it. -/
def populationSq (x : ℝ) := 3*(1-x^2)^5
/-- Spatially uniform rotating history parameterized by its χ magnitude ratio. -/
def popHistory (x : ℝ) := rotatingLayers (1/19) 0 (fun _ => 19*x)
  (fun _ => 19^2*populationSq x)

theorem populated_free (x : ℝ) (lo : 0 < x) (hi : x ≤ 1) (n : ℕ) :
    EulerStepForSitePotential (incident 19) 1 (1/19)
      (popHistory x n) (popHistory x (n+1)) (popHistory x (n+2)) := by
  have xd : 0 ≤ 1-x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1+x by linarith)]
  have pw : (1-x^2)^5 ≤ (1-x^2)^1 :=
    pow_le_pow_of_le_one xd (by nlinarith [sq_nonneg x]) (by decide)
  have pp : 0 ≤ populationSq x := by dsimp [populationSq]; positivity
  have band : 0 ≤ V2.centeredPhaseRateSq (1/19) ((19*x)^2+19^2*populationSq x) := by
    unfold V2.centeredPhaseRateSq
    apply mul_nonneg (by positivity)
    dsimp [populationSq]; norm_num at pw ⊢; nlinarith [sq_nonneg x]
  apply (flat_rotating_step_iff 19 _ 0 (by norm_num) _ _ (fun _ => by positivity)
    (by norm_num [V2.centeredPhaseRateSq]) (fun _ => band) n).2
  intro i
  simp only [radialLaplacian,sub_self,mul_zero,Finset.sum_const_zero,populationSq]; ring

end
end LeanEinstein.FlatClock.HandoffTests
