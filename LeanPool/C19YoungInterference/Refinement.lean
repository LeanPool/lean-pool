/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Port of the MIT-licensed upstream proof by G. D. Partin. -/
module

public import LeanPool.C19YoungInterference.Spring
public import LeanPool.C19YoungInterference.LocalDetector
public import LeanPool.C19Core.Extensions.CoarseGraining.LongWaveEquations

/-! # Fixed-scale scalar optical sampling and a uniform site error -/

@[expose] public section

namespace YoungInterference.Refinement

noncomputable section
open Native Amplitude Spring
open scoped Topology BigOperators
open Filter
open C19Core.CoarseGraining

/-- The C19 neighbor geometry with periodic site coordinates. -/
def periodicGeometry (N : ℕ) : LeanDirac.C19Lattice (Torus N) where
  neighbor := shift
  neighbor_reverse x d := by
    have he : LeanDirac.c19Reverse d = Stage1Native.c19Reverse d := by
      fin_cases d <;> rfl
    rw [he]
    exact back_shift x d

theorem spring_native {N : ℕ} (f : Scalar N) (x : Torus N) :
    spring (periodicGeometry N) f x = -(2 * scalarLap f x) := by
  have hwt (v : LeanDirac.C19Neighbor) : LeanDirac.c19Weight v = Stage1Native.c19Weight v := by
    fin_cases v <;> rfl
  unfold spring scalarLap
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [hwt]
  change 2 * (Stage1Native.c19Weight d * (f (shift x d) - f x)) = _
  ring

/-- Defect obtained by inserting three sampled layers into the centered spring step. -/
def positionResidual {N : ℕ} (h : ℝ) (f : ℕ → Scalar N) (n : ℕ) (x : Torus N) : ℝ :=
  (f (n + 2) x - f (n + 1) x) - (f (n + 1) x - f n x) + h ^ 2 * (2 * scalarLap (f (n + 1)) x)

/-- Smooth-reference hypotheses are expressed as spatial and temporal Taylor
bounds, with the 12 from the C19 isotropic second moment in the wave equation.
The optical step h is in native coordinates; physical time step is h*eps. -/
theorem residual_bound {N : ℕ} (h eps Mx Mt : ℝ)
    (f : ℕ → Scalar N) (H : ℕ → Torus N → Hessian) (n : ℕ)
    (hx : SpatialTaylor (periodicGeometry N) eps Mx (f (n + 1)) (H n))
    (ht : ∀ x, |(f (n + 2) x - f (n + 1) x) - (f (n + 1) x - f n x) -
      (h * eps) ^ 2 * (12 * trace (H n x))| ≤ Mt * (h * eps) ^ 4) (x : Torus N) :
    |positionResidual h f n x| ≤ (Mt * h ^ 4 + 24 * h ^ 2 * Mx) * eps ^ 4 := by
  have hs := spring_consistency (periodicGeometry N) eps Mx (f (n + 1)) (H n) hx x
  rw [spring_native] at hs
  let accel := (f (n + 2) x - f (n + 1) x) - (f (n + 1) x - f n x)
  let s := -(2 * scalarLap (f (n + 1)) x)
  let c := 12 * eps ^ 2 * trace (H n x)
  have ht' : |accel - h ^ 2 * c| ≤ Mt * (h * eps) ^ 4 := by
    convert ht x using 1
    congr 1
    dsimp [accel, c]
    ring
  have hs' : |s - c| ≤ 24 * Mx * eps ^ 4 := hs
  have he : positionResidual h f n x = (accel - h ^ 2 * c) - h ^ 2 * (s - c) := by
    unfold positionResidual
    dsimp [accel,s]
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
  calc
    _ ≤ Mt * (h * eps) ^ 4 + h ^ 2 * (24 * Mx * eps ^ 4) :=
      add_le_add ht' (mul_le_mul_of_nonneg_left hs' (sq_nonneg _))
    _ = _ := by ring

/-- Real transverse history of the weak-launch spring dynamics. -/
def tangentScalar {N : ℕ} (h : ℝ) (u v : Scalar N) (n : ℕ) : Scalar N :=
  fun x => tangent h (transverse u) (transverse v) n x 1

theorem tangentScalar_step {N : ℕ} (h : ℝ) (u v : Scalar N) (n : ℕ) :
    tangentScalar h u v (n + 2) =
      springStep h (tangentScalar h u v n) (tangentScalar h u v (n + 1)) := rfl

theorem residual_stability {N : ℕ} [NeZero N] (h R : ℝ) (hCFL : 96 * h ^ 2 ≤ 3) (hR : 0 ≤ R)
    (f : ℕ → Scalar N) (hres : ∀ n x, |positionResidual h f n x| ≤ R)
    (n : ℕ) (x : Torus N) :
    |tangentScalar h (f 0) (f 1) (n + 1) x - f (n + 1) x| ≤
      2 * (n : ℝ) * (n + 1) * (Real.sqrt ((N : ℝ) ^ 3) * R) := by
  let u : ℕ → Grid N := fun j => WithLp.toLp 2
    (fun x => tangentScalar h (f 0) (f 1) j x - f j x)
  let r : ℕ → Grid N := fun j => WithLp.toLp 2 (fun x => -positionResidual h f j x)
  have h₀ : u 0 = 0 := by
    ext y
    simp [u,tangentScalar,tangent,transverse]
  have h₁ : u 1 = 0 := by
    ext y
    simp [u,tangentScalar,tangent,transverse]
  have he (j : ℕ) :
      (u (j + 2) - u (j + 1)) - (u (j + 1) - u j) = r j - operator h (u (j + 1)) := by
    ext y
    change (tangentScalar h (f 0) (f 1) (j + 2) y - f (j + 2) y -
      (tangentScalar h (f 0) (f 1) (j + 1) y - f (j + 1) y)) -
      (tangentScalar h (f 0) (f 1) (j + 1) y - f (j + 1) y -
        (tangentScalar h (f 0) (f 1) j y - f j y)) =
      -positionResidual h f j y -
        h ^ 2 * (2 * scalarLap (fun x => tangentScalar h (f 0) (f 1) (j + 1) x - f (j + 1) x) y)
    rw [tangentScalar_step]
    have hl (a b : Scalar N) : scalarLap (fun x => a x - b x) y =
        scalarLap a y - scalarLap b y := by
      unfold scalarLap
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hl]
    unfold springStep positionResidual
    ring
  have hc : (Fintype.card (Torus N) : ℝ) = (N : ℝ) ^ 3 := by
    simp
  have hn (j : ℕ) : ‖r j‖ ≤ Real.sqrt ((N : ℝ) ^ 3) * R := by
    have hsq : ‖r j‖ ^ 2 ≤ (N : ℝ) ^ 3 * R ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, ← hc]
      rw [show (Fintype.card (Torus N) : ℝ) * R ^ 2 = ∑ _ : Torus N, R ^ 2 by simp]
      apply Finset.sum_le_sum
      intro y _
      have hxy := pow_le_pow_left₀ (abs_nonneg _) (hres j y) 2
      simpa [r, sq_abs] using hxy
    have hs := Real.sq_sqrt (show 0 ≤ (N : ℝ) ^ 3 by positivity)
    have hp : (Real.sqrt ((N : ℝ) ^ 3) * R) ^ 2 = (N : ℝ) ^ 3 * R ^ 2 := by rw [mul_pow, hs]
    rw [← hp] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hb := stable_residual h (Real.sqrt ((N : ℝ) ^ 3) * R) hCFL (by positivity)
    u r h₀ h₁ he hn n
  have hp : |u (n + 1) x| ≤ ‖u (n + 1)‖ := by
    have hrs : (u (n + 1) x) ^ 2 ≤ ‖u (n + 1)‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun y _ => sq_nonneg (u (n + 1) y)) (Finset.mem_univ _)
    rw [← sq_abs] at hrs
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hrs
  exact hp.trans hb

/-- m² cells per side give a convenient explicit refinement sequence. The
source, receiver and period are held fixed in physical coordinates. -/
def meshSize (m : ℕ) : ℕ := (m + 1) ^ 2

instance meshSize_neZero (m : ℕ) : NeZero (meshSize m) :=
  ⟨by unfold meshSize; positivity⟩

/-- Physical pitch of the square-index refinement of a fixed box. -/
def spacing (L : ℝ) (m : ℕ) : ℝ := L / ((m + 1 : ℕ) : ℝ) ^ 2

theorem fixed_scale_bound (h L C T : ℝ) (_hL : 0 ≤ L) (hC : 0 ≤ C)
    (hCFL : 96 * h ^ 2 ≤ 3) (m n : ℕ) (hn : (n : ℝ) + 1 ≤ T * ((m + 1 : ℕ) : ℝ) ^ 2)
    (f : ℕ → Scalar (meshSize m))
    (hres : ∀ j x, |positionResidual h f j x| ≤ C * (spacing L m) ^ 4)
    (x : Torus (meshSize m)) :
    |tangentScalar h (f 0) (f 1) (n + 1) x - f (n + 1) x| ≤
      (2 * T ^ 2 * C * L ^ 4) / ((m + 1 : ℕ) : ℝ) := by
  have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hroot : Real.sqrt ((meshSize m : ℝ) ^ 3) = ((m + 1 : ℕ) : ℝ) ^ 3 := by
    rw [meshSize, Nat.cast_pow,
      show (((m + 1 : ℕ) : ℝ) ^ 2) ^ 3 = (((m + 1 : ℕ) : ℝ) ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hb := residual_stability h (C * (spacing L m) ^ 4) hCFL (by positivity) f hres n x
  rw [hroot] at hb
  refine hb.trans ?_
  have hnn : (n : ℝ) * (n + 1) ≤ (T * ((m + 1 : ℕ) : ℝ) ^ 2) ^ 2 := by
    have ht : 0 ≤ T * ((m + 1 : ℕ) : ℝ) ^ 2 := (by positivity : 0 ≤ (n : ℝ) + 1).trans hn
    have hh := mul_le_mul
      (show (n : ℝ) ≤ T * ((m + 1 : ℕ) : ℝ) ^ 2 by linarith) hn (by positivity) ht
    simpa [pow_two] using hh
  calc
    _ ≤ 2 * (T * ((m + 1 : ℕ) : ℝ) ^ 2) ^ 2 *
        (((m + 1 : ℕ) : ℝ) ^ 3 * (C * (spacing L m) ^ 4)) := by
      have hp := mul_le_mul_of_nonneg_right hnn
        (show 0 ≤ 2 * (((m + 1 : ℕ) : ℝ) ^ 3 * (C * (spacing L m) ^ 4)) by positivity)
      linarith
    _ = _ := by unfold spacing; field_simp


/-- For a finite observation window only, extend the reference afterward by
the spring recurrence. The extension imposes no additional hypotheses on
the physical reference beyond the last sampled layer. -/
def continueAfter {N : ℕ} (h : ℝ) (last : ℕ) (f : ℕ → Scalar N) : ℕ → Scalar N
  | 0 => f 0
  | 1 => f 1
  | n + 2 => if n + 2 ≤ last then f (n + 2) else
      springStep h (continueAfter h last f n) (continueAfter h last f (n + 1))

theorem continueAfter_prefix {N : ℕ} (h : ℝ) (last : ℕ) (f : ℕ → Scalar N)
    (n : ℕ) (hn : n ≤ last) : continueAfter h last f n = f n := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      change (if n + 2 ≤ last then f (n + 2) else _) = f (n + 2)
      simp [hn]

theorem continueAfter_residual {N : ℕ} (h : ℝ) (last : ℕ) (f : ℕ → Scalar N)
    (R : ℝ) (hR : 0 ≤ R)
    (hf : ∀ n, n + 2 ≤ last → ∀ x, |positionResidual h f n x| ≤ R) (n : ℕ) (x : Torus N) :
    |positionResidual h (continueAfter h last f) n x| ≤ R := by
  by_cases hn : n + 2 ≤ last
  · unfold positionResidual
    rw [continueAfter_prefix _ _ _ _ hn, continueAfter_prefix _ _ _ _ (by omega : n + 1 ≤ last),
      continueAfter_prefix _ _ _ _ (by omega : n ≤ last)]
    exact hf n hn x
  · have he : positionResidual h (continueAfter h last f) n x = 0 := by
      unfold positionResidual
      rw [show continueAfter h last f (n + 2) =
        springStep h (continueAfter h last f n) (continueAfter h last f (n + 1)) from by
          change (if n + 2 ≤ last then f (n + 2) else _) = _
          simp [hn]]
      unfold springStep
      ring
    simpa [he]

end
end YoungInterference.Refinement
