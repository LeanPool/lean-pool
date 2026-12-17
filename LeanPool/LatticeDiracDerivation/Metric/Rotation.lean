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

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Metric.Tangent

/-! # Changing to a rotating frame -/

@[expose] public section
namespace LeanMetric
open LeanGauge LeanDirac
noncomputable section
variable {S : Type} [Fintype S]

/-- Pointwise multiplication of an amplitude field by its site phases. -/
def dress (a u : S → ℂ) := fun i => a i * u i

/-- Condition that a complex phase has modulus one. -/
def unit (a : ℂ) := star a * a = 1

/-- Lattice Laplacian on a phase-dressed field transported back by the conjugate local phase. -/
def transport (G : C19Lattice S) (a f : S → ℂ) (i : S) :=
  star (a i) * lap G (dress a f) i

omit [Fintype S] in
theorem relative (G : C19Lattice S) (a f : S → ℂ) (i : S) (h : unit (a i)) :
    transport G a f i = 2 * ∑ n, (c19Weight n : ℂ) *
      (star (a i) * a (G.neighbor i n) * f (G.neighbor i n) - f i) := by
  simp only [transport, lap, dress, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  unfold unit at h
  linear_combination -2 * (c19Weight n : ℂ) * f i * h

theorem norm_unit {a : ℂ} (h : unit a) : Complex.normSq a = 1 := by
  have q := congrArg Complex.re h
  simpa [Complex.normSq_apply] using q

/-- Linearized transverse force expressed in the rotating frame of the two background fields. -/
def rotating (G : C19Lattice S) (a b r p u v : S → ℂ) : State S :=
  let j := transport G (dress a b) (area r p u v)
  fields 0 0
    (fun i => transport G a u i + j i * star (p i) / 361 - (loadR (r i) (p i) 0 0 : ℂ) * u i)
    (fun i => -j i * star (r i) / 361 - (loadP (r i) (p i) 0 0 : ℂ) * v i)

omit [Fintype S] in
theorem rotate_force (G : C19Lattice S) (a b r p u v : S → ℂ) (i : S)
    (ha : unit (a i)) (hb : unit (b i)) :
    let F := tangent G (dress a r) (dress b p) (dress a u) (dress b v)
    star (a i) * F.chi i 0 = (rotating G a b r p u v).chi i 0 ∧
    star (b i) * F.psi i 0 = (rotating G a b r p u v).psi i 0 := by
  have eq : area (dress a r) (dress b p) (dress a u) (dress b v) =
      dress (dress a b) (area r p u v) := by
    funext x
    unfold area dress
    ring
  simp only [tangent, eq, rotating, transport, fields, loadR, loadP]
  have h1 := norm_unit ha
  have h2 := norm_unit hb
  unfold unit at ha hb
  simp only [dress, Matrix.cons_val_zero, map_mul, h1, h2, one_mul, star_mul]
  constructor
  · linear_combination -(↑(radial (Complex.normSq (r i) + Complex.normSq 0) +
        (Complex.normSq (p i) + Complex.normSq 0)) : ℂ)*u i*ha
  · linear_combination -(↑(Complex.normSq (r i) + Complex.normSq 0 +
        Complex.normSq (p i) + Complex.normSq 0) : ℂ)*v i*hb

theorem unit_pow {z : ℂ} (h : unit z) (n : ℕ) : unit (z ^ n) := by
  unfold unit at *
  rw [star_pow, ← mul_pow, h, one_pow]

/-- Complex phase factor for the discrete oscillator with time step `h` and local load `k`. -/
def rotor (h k : ℝ) : ℂ :=
  ⟨1 - h ^ 2 * k / 2, h * Real.sqrt (k * (1 - h ^ 2 * k / 4))⟩

theorem rotor_laws (h k : ℝ) (hs : 0 ≤ k * (1 - h ^ 2 * k / 4)) :
    unit (rotor h k) ∧ rotor h k + star (rotor h k) = 2 - (h : ℂ) ^ 2 * k := by
  constructor
  · unfold unit
    apply Complex.ext <;> simp [rotor, Complex.mul_re, Complex.mul_im]
    · linear_combination h^2 * Real.sq_sqrt hs
    · ring
  · apply Complex.ext <;> simp [rotor, Complex.mul_re, sq]
    ring

/-- The two adjacent layers are compared in the middle layer's frame. -/
theorem adjacent (h : ℝ) (z x y f : ℂ) (n : ℕ) (hz : unit z) :
    star (z ^ (n + 1)) * (2 * (z ^ (n + 1) * y) - z ^ n * x + (h : ℂ) ^ 2 * f) =
      2 * y - star z * x + (h : ℂ) ^ 2 * (star (z ^ (n + 1)) * f) := by
  have h1 := unit_pow hz n
  have h2 := unit_pow hz (n+1)
  unfold unit at h1 h2
  have e : star (z^(n+1))*z^n = star z := by
    rw [pow_succ, star_mul, mul_assoc, h1, mul_one]
  linear_combination 2*y*h2 - x*e

end
end LeanMetric
