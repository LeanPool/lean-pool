/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanDarkMatterDerivation. -/
module

public import LeanPool.C19FieldSectors.Stage2.PointSource
public import LeanPool.LatticeDiracDerivation.Core.Incident

/-! # Local clock inference on C19. Dynamics -/

@[expose] public section

noncomputable section
namespace Dent
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate

/-- Site of the infinite cubic lattice. -/
abbrev Site := CubicSite

/-- A scalar complex component at each site. -/
abbrev Field := Site → ℂ

/-- A transverse subspace. Prove stationarity against all three complex coordinates below. -/
structure Slice where
  /-- Complex amplitude of the material field Ψ at each site on this layer. -/
  p : Field
  /-- Complex amplitude of the substrate field χ at each site on this layer. -/
  c : Field

/-- First-axis embedding for the transverse comparison. -/
def px (z : ℂ) : C3 := fun j => if j = 0 then z else 0

/-- Third-axis embedding used for both fields in the aligned solution. -/
def cz (z : ℂ) : C3 := fun j => if j = 2 then z else 0

/-- Transverse embedding used to evaluate the spring row. -/
def native (s : Slice) : State Site := ⟨fun i => px (s.p i), fun i => cz (s.c i)⟩

/-- Oriented C19 neighbor. -/
abbrev nb := infiniteGeometry.neighbor

/-- Unnormalized weighted difference from the adjacent sites. -/
def lap (f : Field) (i : Site) : ℂ := scalarC19Laplacian infiniteGeometry f i

/-- Nonzero area component up to orientation in the transverse sector. -/
def area (s : Slice) (i : Site) := s.c i * s.p i

/-- Squared modulus of one complex component. -/
def wt (z : ℂ) := Complex.normSq z

/-- Transverse material acceleration used in the locality argument. -/
def ap (s : Slice) (i : Site) : ℂ :=
  -((wt (s.c i) + wt (s.p i) : ℝ) : ℂ) * s.p i -
    (2/361) * star (s.c i) * lap (area s) i

/-- Transverse substrate acceleration including the direct spring. -/
def ac (s : Slice) (i : Site) : ℂ :=
  -((wt (s.p i) + 3 * (wt (s.c i) - 361)^5 / 19^8 : ℝ) : ℂ) * s.c i -
    (2/361) * star (s.p i) * lap (area s) i - 2 * lap s.c i

/-- Transverse comparison update for the finite-support lemma. -/
def step (h : ℝ) (old s : Slice) : Slice :=
  ⟨fun i => 2*s.p i - old.p i + (h:ℂ)^2 * ap s i,
   fun i => 2*s.c i - old.c i + (h:ℂ)^2 * ac s i⟩

@[simp] theorem den_c (z : ℂ) : density (cz z) = wt z := by
  simp [density, cz, Fin.sum_univ_succ, wt]

theorem spring_row (s : Slice) (i : Site) :
    (fun l => scalarC19Laplacian infiniteGeometry (fun j => (native s).chi j l) i) =
      cz (lap s.c i) := by
  funext l
  fin_cases l <;> simp [native, cz, lap, scalarC19Laplacian]

theorem pair_step_c (h : ℝ) (x y a : ℂ) (u : C3) :
    c3RealPair (fun j => cz (2*y-x+(h:ℂ)^2*a) j - 2*cz y j + cz x j) u =
      h^2 * c3RealPair (cz a) u := by
  simp [cz, LeanDirac.c3RealPair, Fin.sum_univ_succ, pow_two, Complex.mul_re, Complex.mul_im]
  ring

/-- Signed area of successive material samples. -/
def charge (x y : Slice) (i : Site) := (star (x.p i) * y.p i).im

theorem total_weight : ∑ d : C19Neighbor, c19Weight d = 24 := by
  norm_num [Fin.sum_univ_succ, c19Weight, LeanDirac.c19Weight]

theorem mean_lap (f : Field) (i : Site) :
    lap f i = 24 * f i - ∑ d, (c19Weight d : ℂ) * f (nb i d) := by
  have ew : ∑ d : C19Neighbor, (c19Weight d : ℂ) = 24 := by exact_mod_cast total_weight
  simp only [lap, scalarC19Laplacian, nb, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ew]

/-- Center of the supported perturbation. -/
def O : Site := 0

/-- One face neighbor used in the reference comparison. -/
def R : Site := nb O 0

theorem face0 (d : C19Neighbor) : nb O d ≠ O := by
  have ht : ∀ n : C19Neighbor, ∃ j, c19Coord j n ≠ 0 := by decide
  obtain ⟨j,hj⟩ := ht d
  intro e
  apply hj
  simpa [nb, O, infiniteGeometry] using congrFun e j

theorem faceR (d : C19Neighbor) : nb O d = R ↔ d = 0 := by
  constructor
  · intro h
    have ht : ∀ n : C19Neighbor, (∀ j, c19Coord j n = c19Coord j 0) → n = 0 := by decide
    apply ht d
    intro j
    simpa [nb, O, R, infiniteGeometry] using congrFun h j
  · rintro rfl
    rfl

theorem R_ne : R ≠ O := face0 0

theorem pair_mean (f : Field) (u v : ℂ)
    (h : ∀ d, f (nb O d) = if d = 0 then u else v) :
    lap f O = 24 * f O - (2 * u + 22 * v) := by
  rw [mean_lap]
  have hw : ∑ d : C19Neighbor, (c19Weight d : ℂ) = 24 := by exact_mod_cast total_weight
  have aux (d : C19Neighbor) : (c19Weight d : ℂ)*f (nb O d) =
      (c19Weight d : ℂ)*v + if d = 0 then 2*(u-v) else 0 := by
    rw [h]
    by_cases hd : d = 0
    · subst d; norm_num [c19Weight, LeanDirac.c19Weight]; ring
    · simp [hd]
  simp only [aux, Finset.sum_add_distrib, ← Finset.sum_mul, hw, Finset.sum_ite_eq',
    Finset.mem_univ,
    ite_true]
  ring

/-- Committed interval in lattice units. -/
def h : ℝ := 1/19

namespace Point
theorem nb_unique (i : Site) : Function.Injective (nb i) := by
  have k : ∀ d e : C19Neighbor, (∀ j, c19Coord j d = c19Coord j e) → d = e := by decide
  intro d e h
  apply k
  intro j
  have u := congrFun h j
  change i j + c19Coord j d = i j + c19Coord j e at u
  exact add_left_cancel u

end Point

end Dent

namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

/-- Aligned embedding into the original two complex vector fields. -/
def state (s : Slice) : State Dent.Site := ⟨fun j => cz (s.p j),fun j => cz (s.c j)⟩

/-- Centered aligned update, checked against unrestricted variations below. -/
def advance (x y : Slice) : Slice :=
  ⟨fun i => 2*y.p i - x.p i + (h:ℂ)^2 *
      (-((wt (y.c i)+wt (y.p i) : ℝ) : ℂ) * y.p i),
   fun i => 2*y.c i - x.c i + (h:ℂ)^2 *
      (-((wt (y.p i)+w (wt (y.c i)) : ℝ) : ℂ)*y.c i - 2*lap y.c i)⟩

theorem aligned_step (x y : Slice) :
    EulerStepForSitePotential (Stage1.incidentPotential infiniteGeometry) 1 h
      (state x) (state y) (state (advance x y)) := by
  intro i u v
  simp only [← Stage1.incident_is_native]
  have hd := v37_site_slope 19 (state y) i u v
  dsimp only at hd
  have zero : (fun l => scalarC19Laplacian infiniteGeometry
      (fun j => wedge ((state y).chi j) ((state y).psi j) l) i) = c3Zero := by
    funext l; fin_cases l <;> simp [state,cz,wedge,scalarC19Laplacian,LeanDirac.c3Zero]
  rw [spring_empty_force_pair,zero] at hd
  have hw := (((density_line_hasDerivAt ((state y).chi i) v).sub_const ((19:ℝ)^2)).pow 6).div_const
    (4*(19:ℝ)^8)
  refine ⟨_,hd.fun_add hw,?_⟩
  have line : c3Line ((state y).chi i) v 0 = (state y).chi i := by
    funext k; simp [LeanDirac.c3Line,LeanDirac.c3Add,LeanDirac.c3ScaleReal]
  rw [line]
  have f (r : ℝ) (p : ℂ) (b : C3) :
      c3RealPair (cz (-(r:ℂ)*p)) b = -r*c3RealPair (cz p) b := by
    simp [cz,LeanDirac.c3RealPair,Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im]; ring
  have g (r : ℝ) (p l : ℂ) (b : C3) :
      c3RealPair (cz (-(r:ℂ)*p-2*l)) b =
      -r*c3RealPair (cz p) b - 2*c3RealPair (cz l) b := by
    simp [cz,LeanDirac.c3RealPair,Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im]; ring
  have zz (b : C3) : LeanDirac.c3RealPair LeanDirac.c3Zero b = 0 := by
    simp [LeanDirac.c3RealPair,LeanDirac.c3Zero]
  have sr := spring_row y i
  simp only [native] at sr
  simp only [state,advance,pair_step_c,den_c,zz,sr,g,f,w]
  ring

/-- Free recurrence from two committed initial layers. -/
def stream (x y : Slice) : ℕ → Slice
  | 0 => x
  | 1 => y
  | n+2 => advance (stream x y n) (stream x y (n+1))

theorem free_stream (x y : Slice) :
    Stage1.FreelyEvolves h (fun n => state (stream x y n)) := by
  intro n
  have e : stream x y (n+2) = advance (stream x y n) (stream x y (n+1)) := by rw [stream]
  simp only [e]
  exact aligned_step _ _

theorem bill (x y : Slice) (i : Dent.Site) :
    nativeEnergy (state x) (state y) i =
    (wt (y.p i-x.p i)+wt (y.c i-x.c i))/(2*h^2) +
    ((wt (x.c i)-361)^6/(4*19^8) + wt (x.c i)*wt (x.p i)/2 + wt (x.p i)^2/4) +
    ∑ d, c19Weight d/2 * wt (x.c (nb i d)-x.c i) := by
  have cd (p q : ℂ) : density (difference (cz p) (cz q)) = wt (q-p) := by
    simp [density,difference,cz,Fin.sum_univ_succ,wt]
  have ar (p q : ℂ) : wedge (cz p) (cz q) = c3Zero := by
    funext l; fin_cases l <;> simp [wedge,cz,LeanDirac.c3Zero]
  have z : density (difference LeanDirac.c3Zero LeanDirac.c3Zero) = 0 := by
    simp [density,difference]
  norm_num [nativeEnergy,state,Stage1.onsite,Stage1.bond,cd,ar,z,h,
    V37Substrate.chi0,V37Substrate.radialWell,nb]

end Dent.Inference

namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

/-- Reference substrate phase step. -/
def z : ℂ := V2.harmonicPhaseStep h K

/-- Reference substrate magnitude. -/
def r : ℝ := χref

/-- Positive material amplitude on the populated background. -/
def P := Real.sqrt bath

/-- Restoring coefficient of the material wave at the reference intensity. -/
def f := r^2+bath

/-- Reference material phase step. -/
def wave := V2.harmonicPhaseStep h f

/-- Real part of the material phase step. -/
def a := 1-h^2*f/2

/-- Real part of the substrate phase step. -/
def b := 1-h^2*K/2

/-- Squared imaginary part of the material phase step. -/
def j := h^2 * V2.centeredPhaseRateSq h f
theorem p2 : P^2 = bath := Real.sq_sqrt background_interior.1.le
theorem wz : wt z = 1 := (V2.harmonic_phase_step_laws h K background_interior.2.2.1.le).1
theorem wp : wt wave = 1 := (V2.harmonic_phase_step_laws h f background_interior.2.2.2.le).1
theorem im2 : wave.im^2 = j := by
  unfold wave V2.harmonicPhaseStep j
  rw [mul_pow,Real.sq_sqrt (show 0 ≤ V2.centeredPhaseRateSq h f from background_interior.2.2.2.le)]

/-- Initial amplitude change supported at the origin. -/
def mark (i : Dent.Site) (s : ℝ) := if i = O then s else 0

/-- Complex material displacement with signed phase parameter. -/
def boost (q s : ℝ) : ℂ := ⟨1+s,wave.im*q*s⟩

/-- Magnitude of the real-axis correction in units of the substrate radius. -/
def shift (q s : ℝ) := h^2*bath*((1+s)^2+j*q^2*s^2-1)

/-- Initial sample chosen to give a return of the material amplitude at release. -/
def prevP (q s : ℝ) : ℂ :=
  ((2-h^2*(r^2+wt (P*boost q s)):ℝ):ℂ)*(P*boost q s)-P*wave

/-- First initial layer with spatially uniform substrate. -/
def pre (q s : ℝ) : Slice := ⟨fun i => prevP q (mark i s),fun _ => r*star z⟩

/-- Second initial layer with a single material disturbance. -/
def hit (q s : ℝ) : Slice := ⟨fun i => P*boost q (mark i s),fun _ => r⟩

/-- Predicted release layer whose equality with the native update is proved below. -/
def after (q s : ℝ) : Slice :=
  ⟨fun _ => P*wave,fun i => r*(z-(shift q (mark i s):ℂ))⟩

/-- Entire solution obtained from the two launch layers. -/
def path (q s : ℝ) := stream (pre q s) (hit q s)

theorem boost_norm (q s) : wt (P*boost q s) = bath*((1+s)^2+j*q^2*s^2) := by
  rw [← p2,← im2]
  rw [wt,Complex.normSq_mul,Complex.normSq_ofReal]
  simp only [boost,Complex.normSq_apply]
  ring

theorem phase : z + star z = ((2-h^2*K : ℝ):ℂ) := by
  apply Complex.ext <;> simp only [z,V2.harmonicPhaseStep,Complex.add_re,Complex.add_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
    Complex.ofReal_im] <;> ring

theorem release (q s) : path q s 2 = after q s := by
  change advance (pre q s) (hit q s) = _
  have eq (i) : lap (fun _ => (r:ℂ)) i = 0 := by simp [lap,scalarC19Laplacian]
  have den : wt (r:ℂ) = r^2 := by simp [wt,pow_two]
  have kk : K = bath+w (r^2) := rfl
  unfold advance
  simp only [eq,hit,pre,after,den]
  apply congrArg₂ Slice.mk
  · funext i; unfold prevP; push_cast; ring
  · funext i
    rw [boost_norm,show star z = ((2-h^2*K:ℝ):ℂ) - z by rw [← phase]; ring,kk]
    unfold shift; push_cast; ring

theorem native_free (q s) :
    Stage1.FreelyEvolves h (fun n => state (path q s n)) := free_stream _ _

theorem unmarked (q s i) :
    (path q s 0).c i = (path q 0 0).c i ∧ (path q s 1).c i = (path q 0 1).c i ∧
    (path q s 2).p i = (path q 0 2).p i := by
  rw [release,release]; exact ⟨rfl,rfl,rfl⟩

theorem untouched (q s i) (e : i ≠ O) :
    (path q s 0).p i = (path q 0 0).p i ∧ (path q s 1).p i = (path q 0 1).p i := by
  simp [path,stream,pre,hit,mark,e]

theorem atCenter (q s) : lap (after q s).c O = -24*(r:ℂ)*shift q s := by
  rw [pair_mean _ ((r:ℂ)*z) ((r:ℂ)*z) (by intro d; simp [after,mark,face0,shift])]
  simp [after,mark]; ring

end Dent.Inference
