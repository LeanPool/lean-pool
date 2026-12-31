/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.FiniteAperture

/-! # SampledModes for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open Ehrenfest Stage1Native.SharedAction LeanDirac UnitAddTorus LeanEinstein.V37Substrate

/-- A single exact C19 Fourier character, with no continuum dispersion inserted. -/
noncomputable def sampledMode (dt : ℝ) (x : Torus) (n : ℕ) (s : CubicSite) : ℂ :=
  Ehrenfest.timeRoot dt (Ehrenfest.energySq x) ^ n * mFourier s x

private theorem character_stiffness (x : Torus) (s : CubicSite) :
    Ehrenfest.stiffness (fun t => mFourier t x) s =
      (Ehrenfest.energySq x : ℂ) * mFourier s x := by
  have hn (d : LeanDirac.C19Neighbor) :
      mFourier (infiniteGeometry.neighbor s d) x =
        mFourier s x * Ehrenfest.bond d x := by
    have he : infiniteGeometry.neighbor s d = s + Ehrenfest.offset d := by
      funext a
      fin_cases a <;> fin_cases d <;> rfl
    rw [he, mFourier_add]
    rfl
  unfold Ehrenfest.stiffness Ehrenfest.difference19
    Stage1Native.scalarC19Laplacian
  simp_rw [hn]
  change (LeanEinstein.V37Substrate.chi0 : ℂ) ^ 2 * mFourier s x +
      2 * ∑ d, (LeanEinstein.V37Substrate.c19Weight d : ℂ) *
        (mFourier s x - mFourier s x * Ehrenfest.bond d x) =
      (Ehrenfest.energySq x : ℂ) * mFourier s x
  rw [Ehrenfest.energySq, Complex.ofReal_add, Complex.ofReal_pow,
    Ehrenfest.complex_spatial, add_mul]
  congr 1
  calc
    2 * ∑ d, (LeanEinstein.V37Substrate.c19Weight d : ℂ) *
        (mFourier s x - mFourier s x * Ehrenfest.bond d x) =
      2 * ∑ d, (LeanEinstein.V37Substrate.c19Weight d : ℂ) *
        ((1 - Ehrenfest.bond d x) * mFourier s x) := by
          congr 1
          apply Finset.sum_congr rfl
          intro d _
          ring
    _ = (2 * ∑ d, (LeanEinstein.V37Substrate.c19Weight d : ℂ) *
        (1 - Ehrenfest.bond d x)) * mFourier s x := by
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          apply Finset.sum_congr rfl
          intro d _
          ring

private theorem stiffness_scale (c : ℂ) (f : ScalarField) (s : CubicSite) :
    stiffness (fun t => c * f t) s = c * stiffness f s := by
  unfold stiffness difference19 Stage1Native.scalarC19Laplacian
  simp only [mul_add, mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro d _
    ring

private theorem stiffness_add (f g : ScalarField) (s : CubicSite) :
    stiffness (fun t => f t + g t) s = stiffness f s + stiffness g s := by
  unfold stiffness difference19 Stage1Native.scalarC19Laplacian
  simp only [add_sub_add_comm, mul_add, Finset.sum_add_distrib]
  ring

private theorem transverseStep_add (a b c d : ScalarField) (s : CubicSite)
    (dt : ℝ) :
    transverseStep dt (fun t => a t + c t) (fun t => b t + d t) s =
      transverseStep dt a b s + transverseStep dt c d s := by
  unfold transverseStep
  rw [stiffness_add]
  ring

private theorem transverseStep_scale (a b : ScalarField) (s : CubicSite)
    (dt : ℝ) (c : ℂ) :
    transverseStep dt (fun t => c * a t) (fun t => c * b t) s =
      c * transverseStep dt a b s := by
  unfold transverseStep
  rw [stiffness_scale]
  ring

theorem sampled_mode_native_step (dt : ℝ) (hs : StableStep dt)
    (x : Torus) (n : ℕ) (s : CubicSite) :
    sampledMode dt x (n + 2) s =
      transverseStep dt (sampledMode dt x n)
        (sampledMode dt x (n + 1)) s := by
  let z := timeRoot dt (energySq x)
  have hz := (timeRoot_laws dt (energySq x) (rate_nonneg dt hs x)).2
  unfold sampledMode transverseStep
  rw [stiffness_scale, character_stiffness]
  simp only [pow_succ]
  change z ^ 2 = ((2 - dt ^ 2 * energySq x : ℝ) : ℂ) * z - 1 at hz
  push_cast at hz ⊢
  calc
    _ = z ^ n * (z ^ 2 * mFourier s x) := by ring
    _ = _ := by rw [hz]; ring

/-- A finite sampled angular spectrum is an explicit native field, unlike a
delta distribution inserted into the continuous torus `Spectrum`. -/
noncomputable def sampledBeam {ι : Type*} (modes : Finset ι)
    (momentum : ι → Torus) (amplitude : ι → ℂ)
    (dt : ℝ) (n : ℕ) (s : CubicSite) : ℂ :=
  ∑ j ∈ modes, amplitude j * sampledMode dt (momentum j) n s

theorem sampled_beam_native_step {ι : Type*} (modes : Finset ι)
    (momentum : ι → Torus) (amplitude : ι → ℂ)
    (dt : ℝ) (hs : StableStep dt) (n : ℕ) (s : CubicSite) :
    sampledBeam modes momentum amplitude dt (n + 2) s =
      transverseStep dt (sampledBeam modes momentum amplitude dt n)
        (sampledBeam modes momentum amplitude dt (n + 1)) s := by
  classical
  induction modes using Finset.induction_on with
  | empty =>
      simp [sampledBeam, transverseStep, stiffness, difference19,
        Stage1Native.scalarC19Laplacian]
  | @insert j modes hj ih =>
      have hsum (k : ℕ) (t : CubicSite) :
          sampledBeam (insert j modes) momentum amplitude dt k t =
            amplitude j * sampledMode dt (momentum j) k t +
              sampledBeam modes momentum amplitude dt k t := by
        simp [sampledBeam, Finset.sum_insert hj]
      have hsum_fun (k : ℕ) :
          sampledBeam (insert j modes) momentum amplitude dt k =
            fun t => amplitude j * sampledMode dt (momentum j) k t +
              sampledBeam modes momentum amplitude dt k t :=
        funext (hsum k)
      rw [hsum (n + 2) s, hsum_fun n, hsum_fun (n + 1)]
      rw [transverseStep_add, transverseStep_scale]
      rw [← sampled_mode_native_step dt hs, ← ih]

/-- Four actual transverse directions on a circle with an axial carrier. -/
def fourTurn (kt kz : ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![![kt, 0, kz], ![0, kt, kz], ![-kt, 0, kz], ![0, -kt, kz]]

theorem four_turn_transverse_radius (kt kz : ℝ) (j : Fin 4) :
    transverseRadiusSq (fourTurn kt kz j) = (2 * Real.pi * kt) ^ 2 := by
  fin_cases j <;> simp [fourTurn, transverseRadiusSq, Ehrenfest.radians]

theorem four_turn_axial_carrier (kt kz : ℝ) (j : Fin 4) :
    Ehrenfest.radians (fourTurn kt kz j) 2 = 2 * Real.pi * kz := by
  fin_cases j <;> simp [fourTurn, Ehrenfest.radians]

/-- Finite four-mode beam used as a sampled wave comparison. -/
noncomputable def fourBeam (kt kz dt : ℝ) (n : ℕ) (s : CubicSite) : ℂ :=
  sampledBeam Finset.univ (fun j => Ehrenfest.toTorus (fourTurn kt kz j))
    (fun _ => (1 / 4 : ℂ)) dt n s

theorem four_beam_native_step (kt kz dt : ℝ) (hs : StableStep dt)
    (n : ℕ) (s : CubicSite) :
    fourBeam kt kz dt (n + 2) s =
      transverseStep dt (fourBeam kt kz dt n) (fourBeam kt kz dt (n + 1)) s :=
  sampled_beam_native_step Finset.univ
    (fun j => Ehrenfest.toTorus (fourTurn kt kz j))
    (fun _ => (1 / 4 : ℂ)) dt hs n s

theorem four_beam_nonzero (kt kz dt : ℝ) :
    fourBeam kt kz dt 0 0 = 1 := by
  have hm (x : Torus) : mFourier (0 : CubicSite) x = 1 := by
    simp [mFourier_zero]
  simp [fourBeam, sampledBeam, sampledMode, hm]

theorem sampled_beam_pair {ι : Type*} (modes : Finset ι)
    (momentum : ι → Torus) (amplitude : ι → ℂ)
    (dt : ℝ) (hs : StableStep dt) (n : ℕ) :
    runPair dt (sampledBeam modes momentum amplitude dt 0)
      (sampledBeam modes momentum amplitude dt 1) n =
      (sampledBeam modes momentum amplitude dt n,
        sampledBeam modes momentum amplitude dt (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [runPair, ih]
      congr 1
      funext s
      exact (sampled_beam_native_step modes momentum amplitude dt hs n s).symm

/-- Truncating both initial layers to a finite spatial box leaves the central
sampled beam exactly unchanged until the C19 causal cone reaches the edge. -/
theorem sampled_aperture_cone {ι : Type*} (modes : Finset ι)
    (momentum : ι → Torus) (amplitude : ι → ℂ)
    (dt : ℝ) (hs : StableStep dt) (R : ℤ) (n : ℕ)
    (s : CubicSite) (h : interior R n s) :
    (runPair dt
      (apertureField R (sampledBeam modes momentum amplitude dt 0))
      (apertureField R (sampledBeam modes momentum amplitude dt 1)) n).1 s =
        sampledBeam modes momentum amplitude dt n s := by
  have hp := finite_aperture_domain dt R
    (apertureField R (sampledBeam modes momentum amplitude dt 0))
    (apertureField R (sampledBeam modes momentum amplitude dt 1))
    (sampledBeam modes momentum amplitude dt 0)
    (sampledBeam modes momentum amplitude dt 1)
    (by intro x hx; simp [apertureField, hx])
    (by intro x hx; simp [apertureField, hx]) n s h
  rw [sampled_beam_pair modes momentum amplitude dt hs n] at hp
  exact hp.1

theorem four_beam_aperture_cone (kt kz dt : ℝ) (hs : StableStep dt)
    (R : ℤ) (n : ℕ) (s : CubicSite) (h : interior R n s) :
    (runPair dt (apertureField R (fourBeam kt kz dt 0))
      (apertureField R (fourBeam kt kz dt 1)) n).1 s =
        fourBeam kt kz dt n s :=
  sampled_aperture_cone Finset.univ
    (fun j => Ehrenfest.toTorus (fourTurn kt kz j))
    (fun _ => (1 / 4 : ℂ)) dt hs R n s h

end C19Bessel
