/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMaxwellDerivation. -/
module

public import LeanPool.C19Maxwell.CenteredMomentum
public import LeanPool.C19Maxwell.MaxwellPackets

/-! Local energy and momentum comparisons for crossing transverse modes. -/

@[expose] public section

namespace MaxwellPackets.Balance
noncomputable section
open LeanEinstein LeanEinstein.Wave
open Stage1Native Stage1Native.SharedAction

/-- Real signal indexed by time layer and infinite lattice site. -/
abbrev Signal := ℕ → CubicSite → ℝ

/-- Neighbor reached along one directed bond. -/
def next (i : CubicSite) (d : C19Neighbor) := infiniteGeometry.neighbor i d

theorem weight (d : C19Neighbor) : c19Weight (c19Reverse d) = c19Weight d := by
  fin_cases d <;> norm_num [c19Weight, c19Reverse, LeanDirac.c19Weight, LeanDirac.c19Reverse]

/-- Forward signal difference on that bond. -/
def diff (u : Signal) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :=
  u n (next i d) - u n i

/-- Unscaled difference between layers two steps apart. -/
def spanTime (u : Signal) (n : ℕ) (i : CubicSite) := u (n + 2) i - u n i

/-- Centered wave recurrence with the full directed bond sum. -/
def Law (u f : Signal) : Prop :=
  ∀ n i, u (n+2) i - 2*u (n+1) i + u n i =
    2*tick^2 * (∑ d, c19Weight d * diff u (n+1) i d) - tick^2 * f n i

/-- Exact two-layer spring energy multiplied by tick squared. The two
spatial differences are evaluated at successive layers. -/
def energy (u : Signal) (n : ℕ) (i : CubicSite) :=
  (u (n+1) i - u n i)^2 / 2 +
    tick^2 / 2 * ∑ d, c19Weight d * diff u n i d * diff u (n+1) i d

/-- Directed flux built from the middle-layer gradient and two endpoint time differences. -/
def flux (u : Signal) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :=
  tick^2 / 2 * c19Weight d * diff u (n+1) i d *
    (spanTime u n i + spanTime u n (next i d))

theorem reverseFlux (u : Signal) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    flux u n (next i d) (c19Reverse d) = -flux u n i d := by
  simp only [flux,diff,next,weight,infiniteGeometry.neighbor_reverse]
  ring

theorem work {u f : Signal} (law : Law u f) (n : ℕ) (i : CubicSite) :
    energy u (n + 1) i - energy u n i =
    ∑ d, flux u n i d - tick ^ 2 / 2 * f n i * spanTime u n i := by
  have kinetic :
      (u (n+2) i-u (n+1) i)^2/2 - (u (n+1) i-u n i)^2/2 =
        tick^2 * (∑ d, c19Weight d * diff u (n+1) i d) * spanTime u n i -
        tick^2/2 * f n i * spanTime u n i := by
    unfold spanTime
    linear_combination ((u (n+2) i - u n i)/2) * law n i
  unfold energy
  rw [add_sub_add_comm,kinetic,sub_add_eq_add_sub]
  congr 1
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  unfold flux spanTime diff
  ring

/-- Translation current between two sites carried along identical offsets. -/
def link (u : Signal) (n : ℕ) (i j : CubicSite) :=
  u (n+1) i * u n j - u n i * u (n+1) j

/-- Antisymmetric transport term comparing shifted site pairs. -/
def flow (u : Signal) (n : ℕ) (i j : CubicSite) (d : C19Neighbor) :=
  2*tick^2 * c19Weight d * (u (n+1) (next i d) * u (n+1) j -
    u (n+1) i * u (n+1) (next j d))

theorem reverseFlow (u : Signal) (n : ℕ) (i j : CubicSite) (d : C19Neighbor) :
    flow u n (next i d) (next j d) (c19Reverse d) = -flow u n i j d := by
  simp only [flow,next,weight,infiniteGeometry.neighbor_reverse]
  ring

theorem transport {u f : Signal} (law : Law u f) (n : ℕ) (i j : CubicSite) :
    link u (n + 1) i j - link u n i j =
      ∑ d, flow u n i j d - tick ^ 2 * (f n i * u (n + 1) j - u (n + 1) i * f n j) := by
  have eq : (∑ d, flow u n i j d) =
      (2*tick^2 * ∑ d, c19Weight d * diff u (n+1) i d) * u (n+1) j -
      u (n+1) i * (2*tick^2 * ∑ d, c19Weight d * diff u (n+1) j d) := by
    simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    unfold flow diff
    ring
  rw [eq]
  unfold link
  linear_combination (u (n+1) j) * law n i - (u (n+1) i) * law n j

/-- The centered momentum product differs from the sum of two link
currents by a spatial difference. Use consecutive sites lo,i,hi. -/
theorem centered (u : Signal) (n : ℕ) (lo i hi : CubicSite) :
    spanTime u n i * (u (n + 1) hi - u (n + 1) lo) =
      link u (n + 1) i hi + link u n i hi +
      (u (n + 1) i * spanTime u n hi - u (n + 1) lo * spanTime u n i) := by
  unfold link spanTime
  ring

/-- Real component extracted from one chi coordinate along a history. -/
def part (q : Live.Path) (j : Fin 3) (L : ℂ →L[ℝ] ℝ) : Signal :=
  fun n i => L ((q n).chi i j)

/-- A free coupled history includes signed power exchanged with the other
native degrees of freedom. This statement concerns the measured real part. -/
theorem coupled {q : Live.Path} (free : Stage1.FreelyEvolves tick q) (j : Fin 3) :
    Law (part q j Complex.reCLM) (fun n i => Live.load (q (n + 1)) i j) := by
  intro n i
  have h := Live.response free n i j
  have e : Live.spring (q (n+1)) i j =
      -∑ d, c19Weight d * diff (part q j Complex.reCLM) (n+1) i d := by
    simp only [Live.spring,scalarC19Laplacian,Complex.re_sum,Complex.re_ofReal_mul,Complex.sub_re,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [← mul_neg,diff,neg_sub]
    rfl
  rw [e,neg_mul_neg] at h
  exact h

theorem reference {p : Live.Path} (ref : Live.Reference p)
    (j : Fin 3) (L : ℂ →L[ℝ] ℝ) :
    Law (part p j L) 0 := by
  intro n i
  have h := ref n i j
  rw [show 2 * (p (n+1)).chi i j = (2 : ℝ) • (p (n+1)).chi i j by
    simp [Complex.real_smul],
    ← Complex.real_smul] at h
  have b := congrArg L h
  simp only [map_add,map_sub,map_smul,smul_eq_mul,scalarC19Laplacian,map_sum] at b
  simp only [part,Pi.zero_apply,mul_zero,sub_zero]
  rw [b,neg_mul,← mul_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Complex.real_smul,map_smul,map_sub,smul_eq_mul,← mul_neg,neg_sub]
  rfl

/-- Apply the balance laws to the total packet. Interference is retained. -/
theorem packet {I : Type} {k : I → V} (m : (r : I) → Mode (k r)) (a : I → ℝ)
    (ha : Summable a) (e : ℝ) (j : Fin 3) (L : ℂ →L[ℝ] ℝ) (n : ℕ) (i l : CubicSite) :
    let u := part (Series.state m a e) j L
    energy u (n+1) i - energy u n i = ∑ d, flux u n i d ∧
    link u (n+1) i l - link u n i l = ∑ d, flow u n i l d := by
  have h := reference (p := Series.state m a e) (Series.step m a ha e) j L
  exact ⟨by simpa using work h n i,by simpa using transport h n i l⟩

open Filter Topology

/-- The x and y carriers have orthogonal native polarizations but opposing
magnetic readouts. -/
def crossed : (b : Bool) → Mode (axes 1 1 b)
  | false => pair 1 1 false
  | true => ⟨![19, 0, 0], 0, 0, by simp [axes, inner3], by simp [inner3],
      by simp [inner3], by simp [inner3], by norm_num [inner3]⟩

/-- Weights of the two crossing modes in the example. -/
def mix := weights (3 / 5) (4 / 5)

/-- Combined native history for the crossing example. -/
def joined := total crossed mix

theorem full (e : ℝ) (n : ℕ) (i : CubicSite) :
    density ((joined e n).chi i) = 361 := by
  let θ (b : Bool) := LeanDirac.latticePhase (scale e (axes 1 1 b)) i -
    n * phaseStep (axes 1 1 b) e
  have hd : (joined e n).chi i =
      fun j => (4/5 : ℂ)*carrier (crossed true) (θ true) j +
        (3/5 : ℂ)*carrier (crossed false) (θ false) j := by
    funext j
    simp [joined,total,history,mix,weights,θ,add_comm]
  rw [hd]
  simp [density, Fin.sum_univ_three,Complex.normSq_apply,carrier,profile,tangent,crossed,pair]
  linear_combination 361 * (4/5)^2 * Real.sin_sq_add_cos_sq (θ true) +
    361 * (3/5)^2 * Real.sin_sq_add_cos_sq (θ false)

theorem free (e : ℝ) : Stage1.FreelyEvolves tick (joined e) :=
  native crossed mix e (full e)

/-- Squared separation between two sampled chi vectors. -/
def chord (q : Live.Path) (n l : ℕ) (i j : CubicSite) :=
  density (difference ((q n).chi i) ((q l).chi j))

theorem splitChord (e : ℝ) (n l : ℕ) (i j : CubicSite) :
    chord (joined e) n l i j =
      9 / 25 * chord (history (crossed false) e) n l i j +
      16 / 25 * chord (history (crossed true) e) n l i j := by
  simp [chord,joined,total,mix,weights,density,Fin.sum_univ_three,difference,
    Complex.normSq_apply,history,carrier,profile,tangent,crossed,pair]
  ring

/-- Local forward kinetic difference plus the weighted spring contribution. -/
def diagnostic (q : Live.Path) (n : ℕ) (i : CubicSite) :=
  chord q (n+1) n i i / (2*tick^2) +
    (∑ d, c19Weight d * chord q n n (next i d) i) / 2

theorem splitDiagnostic (e : ℝ) (n : ℕ) (i : CubicSite) :
    diagnostic (joined e) n i =
      9 / 25 * (Wave.siteKinetic (crossed false) e n i + Wave.sitePotential (crossed false) e n i) +
      16 / 25 * (Wave.siteKinetic (crossed true) e n i +
        Wave.sitePotential (crossed true) e n i) := by
  have split : (∑ d, c19Weight d * chord (joined e) n n (next i d) i) =
      9/25 * (∑ d, c19Weight d * chord (history (crossed false) e) n n (next i d) i) +
      16/25 * (∑ d, c19Weight d * chord (history (crossed true) e) n n (next i d) i) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [splitChord]
    ring
  rw [diagnostic,split,splitChord,spring_only,spring_only]
  unfold Wave.siteKinetic chiSpatialIncidentEnergy chord next
  ring

theorem nativeLimit (n : ℕ) (i : CubicSite) :
    Tendsto (fun e => diagnostic (joined e) n i / e ^ 2) (𝓝[≠] 0) (𝓝 4332) := by
  have a := energy_limit (crossed false) 0 n i
  have b := energy_limit (crossed true) 0 n i
  rw [two_readings,freq_sq] at a b
  have t := (a.const_mul (9/25)).add (b.const_mul (16/25))
  have eq : 9/25 * (12 * inner3 (axes 1 1 false) (axes 1 1 false) * strength (crossed false)) +
      16/25 * (12 * inner3 (axes 1 1 true) (axes 1 1 true) * strength (crossed true)) = 4332 := by
    norm_num [axes,inner3,strength,crossed,pair]
  rw [eq] at t
  apply t.congr'
  filter_upwards with e
  rw [splitDiagnostic]
  ring

/-- Energy of the two optical quadratures for the crossing pair at time zero. -/
def optical (x : V) :=
  energyOf (electricAt crossed mix x 0) (magneticAt crossed mix x 0)

/- At the origin and the common quarter-phase shift, magnetic
interference changes the two-quadrature Maxwell energy. -/
theorem mismatch :
    optical 0 + optical ![-Real.pi / 2, -Real.pi / 2, 0] = 4332 - 51984 / 25 := by
  have hx : freq (axes 1 1 false)^2 = 12 := by rw [freq_sq]; norm_num [axes,inner3]
  have hy : freq (axes 1 1 true)^2 = 12 := by rw [freq_sq]; norm_num [axes,inner3]
  simp [optical,energyOf,electricAt,magneticAt,field,mix,weights,phase,inner3,
    electric,magnetic, cross3, antisymmetricComponents,
      tangent,scale,crossed,pair,axes,neg_div]
  simp [axes] at hx hy
  linear_combination (361/2)*(3/5)^2 * hx + (361/2)*(4/5)^2 * hy
theorem springAt (q : State CubicSite) (i : CubicSite)
    (z : ∀ l, q.psi l = c3Zero) (a : density (q.chi i) = 361) :
    Stage1.incidentPotential infiniteGeometry q i (q.psi i) (q.chi i) / 2 =
    chiSpatialIncidentEnergy infiniteGeometry q.chi i (q.chi i) / 2 := by
  have w (l) : wedge (q.chi l) (q.psi l) = c3Zero := by
    rw [z]; funext j; fin_cases j <;> simp [wedge, c3Zero, LeanDirac.c3Zero]
  have b : density c3Zero = 0 := by simp [density, c3Zero, LeanDirac.c3Zero]
  have d : difference c3Zero c3Zero = c3Zero := by
    funext j
    simp [difference, c3Zero, LeanDirac.c3Zero]
  change Stage1.incidentPotential infiniteGeometry q i (q.psi i) (q.chi i) / 2 = _
  rw [← Stage1.incident_is_native]
  unfold FlatClock.incident springSourceSitePotential cubeTraceSitePotential FlatClock.well
  simp only [w, d]
  norm_num [z, a, b]

theorem actual (e : ℝ) (n : ℕ) (i : CubicSite) :
    let q := joined e n
    diagnostic (joined e) n i =
      chord (joined e) (n+1) n i i / (2*tick^2) +
      Stage1.incidentPotential infiniteGeometry q i (q.psi i) (q.chi i) / 2 := by
  intro q
  unfold diagnostic
  exact congrArg (fun t => chord (joined e) (n+1) n i i / (2*tick^2) + t)
    (springAt q i (fun _ => rfl) (full e n i)).symm

/-- Failure of the single-carrier local energy equality, on an exact
free history. This is an interference term, not energy dissipation. -/
theorem gap (n : ℕ) (i : CubicSite) :
    (∀ e, Stage1.FreelyEvolves tick (joined e)) ∧
    Tendsto (fun e => diagnostic (joined e) n i / e ^ 2 -
      (optical 0 + optical ![-Real.pi / 2, -Real.pi / 2, 0]))
      (𝓝[≠] 0) (𝓝 (51984 / 25)) := by
  refine ⟨free,?_⟩
  rw [mismatch]
  convert (nativeLimit n i).sub_const (4332 - 51984/25) using 2
  norm_num

/-- Centered native momentum in the positive x direction for the joint state. -/
def centeredX (e : ℝ) (n : ℕ) (i : CubicSite) :=
  let a := moved i 0 1
  let b := moved i 0 (-1)
  (chord (joined e) (n+2) (n+1) i a - chord (joined e) (n+2) (n+1) i b -
   chord (joined e) n (n+1) i a + chord (joined e) n (n+1) i b) / (8*tick)

/-- First component of the optical cross product for the crossing pair. -/
def opticalX (x : V) := cross3 (electricAt crossed mix x 0) (magneticAt crossed mix x 0) 0

theorem opposite (n : ℕ) (i : CubicSite) :
    let w := freq (axes 1 1 false)
    0 < w ∧
    Tendsto (fun e => centeredX e n i / e^2) (𝓝[≠] 0) (𝓝 (9/25 * (w*361))) ∧
    opticalX 0 + opticalX ![-Real.pi/2,-Real.pi/2,0] = -(3/25) * (w*361) := by
  have a := momentum_limit (crossed false) 0 n i 0
  have b := momentum_limit (crossed true) 0 n i 0
  rw [momentum_readings] at a b
  have f : 0 < freq (axes 1 1 false) := by
    have g : freq (axes 1 1 false)^2 = 12 := by rw [freq_sq]; norm_num [axes,inner3]
    have l : 0 ≤ freq (axes 1 1 false) := Real.sqrt_nonneg _
    nlinarith
  refine ⟨f,?_,?_⟩
  · have t := (a.const_mul (9/25)).add (b.const_mul (16/25))
    have s : strength (crossed false) = 361 := by norm_num [strength,crossed,pair,inner3]
    rw [s, show axes 1 1 false 0 = 1 from rfl, show axes 1 1 true 0 = 0 from rfl,
        mul_one, mul_zero, zero_mul, mul_zero, add_zero] at t
    apply t.congr'
    filter_upwards with e
    dsimp only [centeredX]
    simp only [splitChord]
    unfold nativeMomentum chord
    ring
  · simp [opticalX,electricAt,magneticAt,field,mix,weights,phase,inner3,
      electric,magnetic, cross3, antisymmetricComponents,
      tangent,scale,crossed,pair,axes,neg_div]
    ring

end
end MaxwellPackets.Balance
