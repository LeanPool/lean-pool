/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19FieldSectors.ApprovedLight
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # Corkscrew Maxwell -/

@[expose] public section

namespace LeanEinstein.Stage2.CorkscrewMaxwell
noncomputable section
open Stage1Native Stage1Native.SharedAction Corkscrew Filter Topology

/-- Reference timestep for the Maxwell face differences. -/
abbrev h := ApprovedLight.step
/-- Complex triplet field indexed by discrete time and cubic site. -/
abbrev F := ℕ → CubicSite → C3
/-- Translate an integer site along one coordinate axis. -/
def shift (i : CubicSite) (axis : Fin 3) (s : ℤ) : CubicSite :=
  fun j => i j + if j=axis then s else 0

/-- E is minus the temporal difference of the native face amplitudes.
B is their spatial curl. Both are observations of the approved launch. -/
def E (p : ApprovedLight.Probe) : F := fun n i j =>
  -electric (ApprovedLight.face p j) h n (i 2)

/-- Magnetic readout from the signed axial differences of the two transverse face amplitudes. -/
def B (p : ApprovedLight.Probe) : F := fun n i =>
  ![-circulation (ApprovedLight.face p 1) n (i 2),
    circulation (ApprovedLight.face p 0) n (i 2),0]

/-- Forward or backward lattice difference along a selected axis and component. -/
def diff (forward : Bool) (v : CubicSite → C3) (i : CubicSite) (a j : Fin 3) :=
  if forward then v (shift i a 1) j-v i j else v i j-v (shift i a (-1)) j

/-- Curl formed from the selected forward or backward lattice differences. -/
def curl (s : Bool) (v : CubicSite → C3) (i : CubicSite) : C3 :=
  let D := diff s v i
  ![D 1 2-D 2 1,D 2 0-D 0 2,D 0 1-D 1 0]
/-- Sum of the three diagonal directional differences. -/
def divg (s : Bool) (v : CubicSite → C3) (i : CubicSite) :=
  diff s v i 0 0+diff s v i 1 1+diff s v i 2 2

private theorem ez (p : ApprovedLight.Probe) (n : ℕ) (z : ℤ) :
    electric (ApprovedLight.face p 2) h n z=0 := by
  simp [electric,ApprovedLight.face,face,field]

/-- Both curls and both Gauss laws on the three-dimensional lattice for the
freely evolving axial circular wave, in the staggered difference convention. -/
def LatticeMaxwell (p : ApprovedLight.Probe) : Prop :=
    Stage1.FreelyEvolves h (ApprovedLight.launch p) ∧
    (B p 0 (fun _ => 0) 1= -1) ∧ ∀ n i,
    divg false (E p n) i=0 ∧ divg true (B p n) i=0 ∧
    (∀ j,B p (n+1) i j-B p n i j= -(h:ℂ)*curl true (E p n) i j) ∧
    (∀ j,E p (n+1) i j-E p n i j=12*(h:ℂ)*curl false (B p (n+1)) i j)

theorem vacuum_maxwell (p : ApprovedLight.Probe) : LatticeMaxwell p := by
  refine ⟨ApprovedLight.launch_native p,(quarter_turn_face 1 p.hand (Real.sqrt 360)
    ApprovedLight.angle₀).1,?_⟩
  intro n i
  have x := ApprovedLight.face_curl p 0 n (i 2)
  have y := ApprovedLight.face_curl p 1 n (i 2)
  dsimp only at x y
  refine ⟨by simp [divg,diff,E,shift,ez],by simp [divg,diff,B,shift],?_,?_⟩
  · intro j
    fin_cases j
    · simp only [B, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, sub_neg_eq_add, curl, diff,
        ↓reduceIte, E, shift, Fin.reduceEq, add_zero, ez, neg_zero, sub_self, zero_sub,
        neg_add_rev, neg_neg, sub_zero, neg_mul]
      linear_combination -y.1
    · simp only [B, Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, curl,
        diff, ↓reduceIte, E, shift, Fin.reduceEq, add_zero, ez, neg_zero, sub_self,
        sub_neg_eq_add, zero_sub, neg_add_rev, neg_neg, sub_zero, neg_mul]
      linear_combination x.1
    · simp only [B, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val, sub_self, curl, diff,
        ↓reduceIte, E, shift, Fin.reduceEq, add_zero, ez, neg_zero, sub_neg_eq_add, zero_sub,
        neg_add_rev, neg_neg, sub_zero, mul_zero]
  · intro j
    simp only [sub_eq_add_neg] at x y
    fin_cases j
    · simp only [E, Fin.zero_eta, Fin.isValue, sub_eq_add_neg, neg_neg, curl, diff,
        Bool.false_eq_true, ↓reduceIte, B, Matrix.cons_val, shift, Fin.reduceEq, add_zero,
        Matrix.cons_val_one, Matrix.cons_val_zero, Int.reduceNeg, neg_add_rev, zero_add,
        neg_zero]
      linear_combination -x.2
    · simp only [E, Fin.mk_one, Fin.isValue, sub_eq_add_neg, neg_neg, curl, diff,
        Bool.false_eq_true, ↓reduceIte, B, Matrix.cons_val, shift, Fin.reduceEq, add_zero,
        Matrix.cons_val_one, Matrix.cons_val_zero, Int.reduceNeg, neg_add_rev, zero_add,
        neg_zero]
      linear_combination -y.2
    · simp only [E, Fin.reduceFinMk, Fin.isValue, ez, neg_zero, sub_self, curl, diff,
        Bool.false_eq_true, ↓reduceIte, B, Matrix.cons_val, shift, Fin.reduceEq, add_zero,
        Matrix.cons_val_one, Matrix.cons_val_zero, Int.reduceNeg, sub_eq_add_neg, neg_add_rev,
        neg_neg, zero_add, mul_zero]

/-- Positive-frequency continuation for positive wavenumber near zero. -/
def phaseAdvance (k : ℝ) := 2*Real.arcsin (Real.sqrt 12*h*Real.sin (k/2))

private theorem band (k : ℝ) : |Real.sqrt 12*h*Real.sin (k/2)| ≤ 1 := by
  have pos : 0≤Real.sqrt 12*h := mul_nonneg (Real.sqrt_nonneg _) (by norm_num [h,
    ApprovedLight.step])
  rw [abs_mul,abs_of_nonneg pos]
  have le := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (k/2)) pos
  have root : Real.sqrt 12≤4 := (Real.sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩
  dsimp [h,ApprovedLight.step] at *
  linarith

theorem native_dispersion (k : ℝ) :
    1-Real.cos (phaseAdvance k)=12*h^2*(1-Real.cos k) := by
  have b := abs_le.mp (band k)
  have s := Real.sin_arcsin b.1 b.2
  have half := Real.cos_two_mul_eq_one_sub (k/2)
  rw [show 2*(k/2)=k by ring] at half
  rw [phaseAdvance,Real.cos_two_mul_eq_one_sub,s,half]
  linear_combination 2*h^2*(Real.sin (k/2))^2*(Real.sq_sqrt (by norm_num : (0:ℝ)≤12))

theorem propagating_family (k : ℝ) (p : ApprovedLight.Probe) :
    Stage1.FreelyEvolves h (Corkscrew.history 1 p.hand (Real.sqrt 360) k (phaseAdvance k)) := by
  intro n
  apply free_wave
  · cases p <;> norm_num [ApprovedLight.Probe.hand,ApprovedLight.Probe.rightHand]
  · rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤360)]; norm_num
  · exact native_dispersion k

theorem continuum_speed :
    HasDerivAt (fun k => phaseAdvance k/h) (Real.sqrt 12) 0 := by
  have u := (Real.hasDerivAt_sin (0/2)).comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).div_const 2)
  have v := u.const_mul (Real.sqrt 12*h)
  have a : HasDerivAt Real.arcsin 1 (Real.sqrt 12*h*Real.sin ((0:ℝ)/2)) := by
    simpa using (Real.hasDerivAt_arcsin (x:=0) (by norm_num) (by norm_num))
  have c := ((a.comp 0 v).const_mul 2).div_const h
  convert c using 1
  · rfl
  · simp [h,ApprovedLight.step]; ring

theorem approved_pitch : phaseAdvance ApprovedLight.pitch₀=ApprovedLight.angle₀ := by
  let k := ApprovedLight.pitch₀
  have pos : 0≤Real.sin (k/2) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by dsimp [k,ApprovedLight.pitch₀]; positivity)
    (by dsimp [k,ApprovedLight.pitch₀]; linarith [Real.pi_pos])
  have lo : 0≤phaseAdvance k := by
    unfold phaseAdvance; apply mul_nonneg (by norm_num) (Real.arcsin_nonneg.mpr _)
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by norm_num [h,ApprovedLight.step])) pos
  have hi : phaseAdvance k≤Real.pi := by
    unfold phaseAdvance
    linarith [Real.arcsin_le_pi_div_two (Real.sqrt 12*h*Real.sin (k/2))]
  have co := native_dispersion k
  change phaseAdvance k=Real.arccos (1-12*h^2*(1-Real.cos k))
  rw [show 1-12*h^2*(1-Real.cos k)=Real.cos (phaseAdvance k) by linarith,Real.arccos_cos lo hi]

/-- The two actual native face differences at a given wave phase, divided by
physical mesh size, converge to the continuum electric and curl amplitudes.
The time step shrinks with the spatial mesh; the pitch is not held at π/2. -/
def profile (p : ApprovedLight.Probe) (j : Fin 3) (θ : ℝ) :=
  (Corkscrew.field 1 p.hand (Real.sqrt 360) θ j).re

/-- Derivative of the transverse circular profile with respect to phase. -/
def tangent (p : ApprovedLight.Probe) (j : Fin 3) (θ : ℝ) : ℝ :=
  ![-Real.sin θ,p.hand*Real.cos θ,0] j

private theorem profile_deriv (p : ApprovedLight.Probe) (j : Fin 3) (θ : ℝ) :
    HasDerivAt (profile p j) (tangent p j θ) θ := by
  unfold profile
  fin_cases j
  · simpa [tangent,Corkscrew.field,-Complex.ofReal_cos] using Real.hasDerivAt_cos θ
  · simpa [tangent,Corkscrew.field,-Complex.ofReal_sin] using (Real.hasDerivAt_sin θ).const_mul
      p.hand
  · simpa [tangent,Corkscrew.field] using hasDerivAt_const θ (Real.sqrt 360)

theorem continuum_face_limits (p : ApprovedLight.Probe) (j : Fin 3) (θ k : ℝ) :
    Tendsto (fun ε : ℝ => -(profile p j (θ-phaseAdvance (k*ε))-profile p j θ)/(ε*h))
      (𝓝[≠] 0) (𝓝 (Real.sqrt 12*k*tangent p j θ)) ∧
    Tendsto (fun ε : ℝ => (profile p j (θ+k*ε)-profile p j θ)/ε)
      (𝓝[≠] 0) (𝓝 (k*tangent p j θ)) := by
  have hn : h≠0 := by norm_num [h,ApprovedLight.step]
  have da : HasDerivAt phaseAdvance (Real.sqrt 12*h) 0 := by
    simpa [hn] using continuum_speed.mul_const h
  have dk := (hasDerivAt_id' (0:ℝ)).const_mul k
  have dk' : HasDerivAt phaseAdvance (Real.sqrt 12*h) (k*0) := by simpa using da
  have df := (dk'.comp 0 dk).const_sub θ
  have dg := dk.const_add θ
  have zero : phaseAdvance 0=0 := by simp [phaseAdvance]
  have pa : HasDerivAt (profile p j) (tangent p j θ) (θ-phaseAdvance (k*0)) := by
    simpa [zero] using profile_deriv p j θ
  have pb : HasDerivAt (profile p j) (tangent p j θ) (θ+k*0) := by simpa using profile_deriv p j θ
  have u := pa.comp 0 (h:=fun ε : ℝ => θ-phaseAdvance (k*ε)) df
  have v := pb.comp 0 (h:=fun ε : ℝ => θ+k*ε) dg
  constructor
  · convert u.tendsto_slope_zero.neg.div_const h using 1
    · funext ε; simp [zero,div_eq_mul_inv]; ring
    · field_simp
  · convert v.tendsto_slope_zero using 1
    · funext ε; simp [div_eq_mul_inv]; ring
    · simp [mul_comm]

/-- The continuum observations obtained from the native differences above.
The wave is uniform in x and y, so curl is the axial derivative followed by
the cross product with the unit z vector. -/
def electricField (p : ApprovedLight.Probe) (k t z : ℝ) (j : Fin 3) :=
  Real.sqrt 12*k*tangent p j (k*z-Real.sqrt 12*k*t)
/-- Continuum magnetic field read from the two transverse profile derivatives. -/
def magneticField (p : ApprovedLight.Probe) (k t z : ℝ) : Fin 3 → ℝ :=
  let θ := k*z-Real.sqrt 12*k*t
  ![-k*tangent p 1 θ,k*tangent p 0 θ,0]

/-- At a fixed macroscopic phase, the native difference readings converge to
the electric and magnetic fields used in the continuum curl equations. -/
def MeasuredFields (p : ApprovedLight.Probe) (k t z : ℝ) (j : Fin 3) : Prop :=
    let θ := k*z-Real.sqrt 12*k*t
    let spatial (a : Fin 3) (ε : ℝ) := (profile p a (θ+k*ε)-profile p a θ)/ε
    Tendsto (fun ε => -(profile p j (θ-phaseAdvance (k*ε))-profile p j θ)/(ε*h))
      (𝓝[≠] 0) (𝓝 (electricField p k t z j)) ∧
    Tendsto (fun ε => (![-spatial 1 ε,spatial 0 ε,0] : Fin 3 → ℝ) j)
      (𝓝[≠] 0) (𝓝 (magneticField p k t z j))

theorem measured_fields (p : ApprovedLight.Probe) (k t z : ℝ) (j : Fin 3) :
    MeasuredFields p k t z j := by
  unfold MeasuredFields
  intro θ spatial
  refine ⟨(continuum_face_limits p j θ k).1,?_⟩
  fin_cases j
  · simpa [magneticField,θ,spatial] using (continuum_face_limits p 1 θ k).2.neg
  · exact (continuum_face_limits p 0 θ k).2
  · exact tendsto_const_nhds
/-- Curl of a three-component field depending on the axial coordinate alone. -/
def axialCurl (f : ℝ → Fin 3 → ℝ) (z : ℝ) : Fin 3 → ℝ :=
  ![-deriv (fun s => f s 1) z,deriv (fun s => f s 0) z,0]

private def second (p : ApprovedLight.Probe) (j : Fin 3) (θ : ℝ) : ℝ :=
  ![-Real.cos θ,-p.hand*Real.sin θ,0] j
private theorem tangent_deriv (p : ApprovedLight.Probe) (j : Fin 3) (θ : ℝ) :
    HasDerivAt (tangent p j) (second p j θ) θ := by
  unfold tangent
  fin_cases j
  · change HasDerivAt (fun x : ℝ => -Real.sin x) (-Real.cos θ) θ
    exact (Real.hasDerivAt_sin θ).neg
  · simpa [second] using (Real.hasDerivAt_cos θ).const_mul p.hand
  · simpa [second] using hasDerivAt_const θ (0:ℝ)

/-- Source-free divergence and curl equations for the axial continuum fields. -/
def ContinuumMaxwell (p : ApprovedLight.Probe) (k t z : ℝ) : Prop :=
    deriv (fun s => electricField p k t s 2) z=0 ∧
    deriv (fun s => magneticField p k t s 2) z=0 ∧
    (∀ j,deriv (fun s => magneticField p k s z j) t= -axialCurl (electricField p k t) z j) ∧
    ∀ j,deriv (fun s => electricField p k s z j) t=12*axialCurl (magneticField p k t) z j

theorem continuum_maxwell (p : ApprovedLight.Probe) (k t z : ℝ) : ContinuumMaxwell p k t z := by
  unfold ContinuumMaxwell
  let θ := k*z-Real.sqrt 12*k*t
  have T (a : ℝ) (j : Fin 3) : deriv (fun s => a*tangent p j (k*z-Real.sqrt 12*k*s)) t=
      a*(second p j θ*(-(Real.sqrt 12*k))) := by
    have u := (((hasDerivAt_id' t).const_mul (Real.sqrt 12*k)).const_sub (k*z))
    simpa only [Function.comp_def,mul_one] using (((tangent_deriv p j θ).comp t u).const_mul
      a).deriv
  have Z (a : ℝ) (j : Fin 3) : deriv (fun s => a*tangent p j (k*s-Real.sqrt 12*k*t)) z=
      a*(second p j θ*k) := by
    have u := (((hasDerivAt_id' z).const_mul k).sub_const (Real.sqrt 12*k*t))
    simpa only [Function.comp_def,mul_one] using (((tangent_deriv p j θ).comp z u).const_mul
      a).deriv
  refine ⟨by simp [electricField,tangent],by simp [magneticField],?_,?_⟩
  · intro j; fin_cases j <;> simp [magneticField,electricField,axialCurl,T,Z] <;> ring
  · intro j; fin_cases j <;> simp [magneticField,electricField,axialCurl,T,Z,second] <;>
      ring_nf <;> norm_num <;> ring

end
end LeanEinstein.Stage2.CorkscrewMaxwell
