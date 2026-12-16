/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMetricDerivation at commit
8b01b216ff3f9ea58f01e04bce61d60f05f3f103.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.Metric.Rotation

/-! # Phase evolution on the aligned background -/

@[expose] public section
namespace LeanMetric
open LeanGauge LeanDirac
noncomputable section
variable {S : Type}

/-- Sitewise phase accumulated after `n` steps. -/
def phaseLayer (z : S → ℂ) (n : ℕ) := fun i => z i ^ n

/-- Amplitude field multiplied by its accumulated phase at time layer `n`. -/
def layer (z : S → ℂ) (n : ℕ) (u : S → ℂ) := dress (phaseLayer z n) u

/-- Temporal and spatial comparisons both retain the phases of the background. -/
theorem rotating_step (h : ℝ) (G : C19Lattice S) (a b r p U V u v : S → ℂ)
    (n : ℕ) (i : S) (ha : unit (a i)) (hb : unit (b i)) :
    let c := phaseLayer a (n + 1)
    let d := phaseLayer b (n + 1)
    let out := step h G (dress c r) (dress d p) (layer a n U) (layer b n V)
      (dress c u) (dress d v)
    let F := rotating G c d r p u v
    star (c i) * out.chi i 0 = 2 * u i - star (a i) * U i + (h : ℂ) ^ 2 * F.chi i 0 ∧
    star (d i) * out.psi i 0 = 2 * v i - star (b i) * V i + (h : ℂ) ^ 2 * F.psi i 0 := by
  intro c d out F
  obtain ⟨hc,hd⟩ := rotate_force G c d r p u v i (unit_pow ha _) (unit_pow hb _)
  dsimp only [F]
  rw [← hc, ← hd]
  exact ⟨adjacent h _ _ _ _ n ha, adjacent h _ _ _ _ n hb⟩

theorem uniform_transport (G : C19Lattice S) (a : ℂ) (ha : unit a) (f : S → ℂ)
    (i : S) : transport G (fun _ => a) f i = lap G f i := by
  rw [relative G _ _ i ha]
  unfold unit at ha
  simp only [ha, one_mul, lap]

/-- A signed spatial eigenvalue convention, with positive L for waves. -/
def Eigen (G : C19Lattice S) (f : S → ℂ) (L : ℝ) :=
  ∀ i, lap G f i = -(L : ℂ) * f i

theorem eigen_scale (G : C19Lattice S) (f : S → ℂ) (L : ℝ) (hf : Eigen G f L)
    (z : ℂ) (i : S) : lap G (fun x => z * f x) i = -(L : ℂ) * (z * f i) := by
  rw [← mul_assoc, mul_comm (-(L:ℂ)), mul_assoc, ← hf]
  simp only [lap, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

/-- First diagonal coefficient of the transverse spatial response at background amplitude `p`. -/
def m11 (p : ℝ) := 1 + p ^ 2 / 361

/-- Second diagonal coefficient of the transverse spatial response at background amplitude `r`. -/
def m22 (r : ℝ) := r ^ 2 / 361

/-- Coupling coefficient of the transverse spatial response at background amplitudes `r` and `p`. -/
def mix (r p : ℝ) := p * r / 361

/-- Local load of the first field on an aligned background with zero transverse components. -/
def massA (r p : ℝ) := loadR r p 0 0

/-- Local load of the second field on an aligned background with zero transverse components. -/
def massB (r p : ℝ) := loadP r p 0 0

theorem uniform_symbol (G : C19Lattice S) (f : S → ℂ) (L : ℝ) (hf : Eigen G f L)
    (a b U V : ℂ) (r p : ℝ) (ha : unit a) (hb : unit b) (i : S) :
    let F := rotating G (fun _ => a) (fun _ => b) (fun _ => r) (fun _ => p)
      (fun x => U * f x) (fun x => V * f x)
    F.chi i 0 = (-massA r p * U - L * (m11 p * U - mix r p * V)) * f i ∧
    F.psi i 0 = (-massB r p * V - L * (m22 r * V - mix r p * U)) * f i := by
  have hab : unit (a*b) := by
    unfold unit at *
    rw [star_mul]
    linear_combination star b * b * ha + hb
  have j : area (fun _ => (r:ℂ)) (fun _ => (p:ℂ)) (fun x => U*f x) (fun x => V*f x) =
      fun x => (U*p-r*V)*f x := by
    funext x
    unfold area
    ring
  simp only [rotating, fields, Matrix.cons_val_zero, j]
  unfold dress
  rw [uniform_transport G (a*b) hab, uniform_transport G a ha, eigen_scale G f L hf,
    eigen_scale G f L hf]
  simp [massA, massB, m11, m22, mix]
  constructor <;> ring

end
end LeanMetric
