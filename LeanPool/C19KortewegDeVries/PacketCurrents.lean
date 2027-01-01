/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19KortewegDeVries.PhaseBalance
public import LeanPool.C19KortewegDeVries.StationaryPhaseAction

/-! # Exact centered currents on a moving local phase profile -/

@[expose] public section

namespace C19KdV.Packet

open Complex LeanDirac C19Core.CoarseGraining
open C19KdV.ActionJet C19Jeans C19Bogoliubov
noncomputable section

/-- A local comoving amplitude and quadratic phase profile. The phase
gradient has value `l` and derivative `e` at the center. -/
def sample (a : ℝ → ℝ) (q d l e x : ℝ) : ℂ :=
  (a (l + e*x) : ℂ) * phase (q + d*(l*x + e*x^2/2))

/-- Profile current through the bond with the indicated midpoint. -/
def edge (a : ℝ → ℝ) (l e m d q k : ℝ) : ℝ :=
  a (l + e*(m-d/2)) * a (l + e*(m+d/2)) *
    Real.sin (q + k*(l + e*m))

theorem sample_bond (a : ℝ → ℝ) (q r d l e x y : ℝ) :
    bondPhase (sample a q d l e x) (sample a r d l e y) =
      a (l+e*x)*a (l+e*y) *
        Real.sin (r-q+d*(y-x)*(l+e*((x+y)/2))) := by
  let ax := q+d*(l*x+e*x^2/2)
  let ay := r+d*(l*y+e*y^2/2)
  have he : ay-ax = r-q+d*(y-x)*(l+e*((x+y)/2)) := by
    dsimp [ax, ay]
    ring
  have hstar (z : ℝ) : star (phase z) = phase (-z) := by
    unfold phase
    simp only [← starRingEnd_apply, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_neg]
    congr 1
    ring
  have hmul : phase (-ax)*phase ay = phase (ay-ax) := by
    unfold phase
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [← he]
  change (star ((a (l+e*x) : ℂ)*phase ax)*((a (l+e*y) : ℂ)*phase ay)).im = _
  rw [star_mul, Complex.star_def, Complex.conj_ofReal]
  change (star (phase ax) * (a (l+e*x) : ℂ) * ((a (l+e*y) : ℂ)*phase ay)).im = _
  rw [hstar, show phase (-ax) * (a (l+e*x):ℂ) * ((a (l+e*y):ℂ)*phase ay) =
    ((a (l+e*x)*a (l+e*y):ℝ):ℂ)*(phase (-ax)*phase ay) by push_cast; ring, hmul]
  have hh : (phase (ay-ax)).im = Real.sin (ay-ax) := Complex.exp_ofReal_mul_I_im _
  simp [Complex.mul_im, hh]

/-- Physical time-link imbalance divided by the centered tick. -/
def timeImbalance (a : ℝ → ℝ) (h c q d l e : ℝ) : ℝ :=
  let delta := -c*h
  (timeLink h (sample a 0 d l e 0) (sample a q d l e delta) -
    timeLink h (sample a (-q) d l e (-delta)) (sample a 0 d l e 0))/h

theorem time_imbalance_edges (a : ℝ → ℝ) (h c q d l e : ℝ) :
    timeImbalance a h c q d l e =
      (edge a l e ((-c*h)/2) (-c*h) q (d*(-c*h)) -
        edge a l e (-(-c*h)/2) (-c*h) q (d*(-c*h)))/h^2 := by
  unfold timeImbalance timeLink
  change (bondPhase _ _ / h - bondPhase _ _ / h)/h = _
  rw [sample_bond, sample_bond]
  unfold edge
  ring_nf

/-- Leading gradient response of the exact forward/backward edge difference. -/
theorem edge_difference_derivative {a : ℝ → ℝ} {a' l : ℝ}
    (ha : HasDerivAt a a' l) (d q k : ℝ) :
    HasDerivAt (fun e => edge a l e (d/2) d q k - edge a l e (-d/2) d q k)
      (d*(2*a l*a'*Real.sin (q+k*l)+(a l)^2*k*Real.cos (q+k*l))) 0 := by
  have harg (v : ℝ) : HasDerivAt (fun e : ℝ => l+e*v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const v).const_add l
  have hside (v : ℝ) : HasDerivAt (fun e : ℝ => a (l+e*v)) (a'*v) 0 := by
    have ha' : HasDerivAt a a' (l+(0:ℝ)*v) := by simpa only [zero_mul, add_zero] using ha
    have H := ha'.comp 0 (harg v)
    simpa [Function.comp_def] using H
  have hs (m : ℝ) : HasDerivAt (fun e : ℝ => Real.sin (q+k*(l+e*m)))
      (Real.cos (q+k*l)*(k*m)) 0 := by
    have H := ((harg m).const_mul k).const_add q
    have H' : HasDerivAt Real.sin (Real.cos (q+k*l)) (q+k*(l+(0:ℝ)*m)) := by
      simpa only [zero_mul, add_zero] using Real.hasDerivAt_sin (q+k*l)
    simpa [Function.comp_def] using H'.comp 0 H
  have hb (m : ℝ) := (((hside (m-d/2)).mul (hside (m+d/2))).mul (hs m))
  convert (hb (d/2)).sub (hb (-d/2)) using 1
  · rfl
  · simp only [zero_mul, add_zero, Pi.mul_apply]
    ring

theorem axis_bond_sum {Site : Type} (g : C19Lattice Site) (z : Site → ℂ) (i : Site)
    (a : ℝ → ℝ) (d l e : ℝ) (hi : z i = sample a 0 d l e 0)
    (hn : ∀ n, z (g.neighbor i n) = sample a 0 d l e (c19Coord 0 n : ℝ)) :
    stencilPhaseFlux g z i =
      12*(edge a l e (1/2) 1 0 d - edge a l e (-1/2) 1 0 d) := by
  rw [stencil_phase_bonds, Finset.sum_congr rfl (fun n _ => by rw [hi, hn])]
  rw [Fin.sum_univ_succ] -- the individual weights come from the C19 neighbor table
  simp [Fin.sum_univ_succ, c19Coord, c19Weight, sample_bond, edge, Real.sin_neg]
  ring_nf


/-- Plane current of the amplitude and phase on a single edge. -/
def planeCurrent (a : ℝ → ℝ) (q k l : ℝ) : ℝ :=
  (a l)^2*Real.sin (q+k*l)

theorem plane_current_deriv {a : ℝ → ℝ} {a' l : ℝ} (ha : HasDerivAt a a' l)
    (q k : ℝ) :
    HasDerivAt (planeCurrent a q k)
      (2*a l*a'*Real.sin (q+k*l)+(a l)^2*k*Real.cos (q+k*l)) l := by
  have harg := ((hasDerivAt_id l).const_mul k).const_add q
  have hs := (Real.hasDerivAt_sin (q+k*l)).comp l harg
  convert (ha.pow 2).mul hs using 1
  · rfl
  · simp [id]
    ring

theorem edge_difference_via_plane {a : ℝ → ℝ} {l : ℝ}
    (ha : DifferentiableAt ℝ a l) (d q k : ℝ) :
    HasDerivAt (fun e => edge a l e (d/2) d q k - edge a l e (-d/2) d q k)
      (d*deriv (planeCurrent a q k) l) 0 := by
  rw [(plane_current_deriv ha.hasDerivAt q k).deriv]
  exact edge_difference_derivative ha.hasDerivAt d q k

theorem time_imbalance_gradient {a : ℝ → ℝ} {l h : ℝ}
    (ha : DifferentiableAt ℝ a l) (hh : h ≠ 0) (c q d : ℝ) :
    HasDerivAt (timeImbalance a h c q d l)
      (-(c/h)*deriv (planeCurrent a q (d*(-c*h))) l) 0 := by
  have h := (edge_difference_via_plane ha (-c*h) q (d*(-c*h))).div_const (h^2)
  convert h using 1
  · funext e
    rw [time_imbalance_edges]
  · field_simp [hh]

/-- Axis divergence from the two groups of directed C19 bonds. -/
def axisImbalance (a : ℝ → ℝ) (d l e : ℝ) : ℝ :=
  12*(edge a l e (1/2) 1 0 d - edge a l e (-1/2) 1 0 d)

theorem axis_imbalance_gradient {a : ℝ → ℝ} {l : ℝ}
    (ha : DifferentiableAt ℝ a l) (d : ℝ) :
    HasDerivAt (axisImbalance a d l) (12*deriv (planeCurrent a 0 d) l) 0 := by
  unfold axisImbalance
  simpa only [one_mul] using (edge_difference_via_plane ha 1 0 d).const_mul 12

/-- Both exact phase-equation residuals projected along the slow phase direction.
The reciprocal area current occurs in both rows. -/
def projectedImbalance (a b : ℝ → ℝ) (s l e : ℝ) : ℝ :=
  let y := direction s
  let t := timeStep
  let c := velocity s
  let q := Complex.arg (carrier seed)
  let area := axisImbalance (a*b) (1+y) l e / 361
  timeImbalance a t c q 1 l e - area +
    y * (timeImbalance b t c 0 y l e - axisImbalance b y l e - area)
end

end C19KdV.Packet
