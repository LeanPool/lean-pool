/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanTunnelingDerivation. -/
module

public import LeanPool.C19Tunneling.Barrier

/-! # Live bulk references and an obstruction to joining flat leads -/

@[expose] public section
namespace Tunneling

noncomputable section

open LeanEinstein.Stage1.InfiniteDynamics
open scoped ComplexConjugate

/-- Complex phase with given real part and nonnegative imaginary part. -/
def phase (g : ℝ) : ℂ := ⟨g, Real.sqrt (1 - g ^ 2)⟩

theorem phase_unit {g : ℝ} (hg : g ^ 2 ≤ 1) : Complex.normSq (phase g) = 1 := by
  simp only [phase, Complex.normSq_apply]
  nlinarith [Real.sq_sqrt (sub_nonneg.mpr hg)]

/-- Homogeneous regulator-only history with radius R and one phase step z. -/
def reference (R : ℝ) (z : ℂ) (n : ℕ) : Field :=
  planarState (fun _ => 0) (fun _ => (R : ℂ) * z ^ n)

/-- An exact nonzero-energy homogeneous regulator reference when `R > 19`.
No matter or regulator mode is held fixed by the update. -/
theorem reference_step (h R : ℝ) {z : ℂ} (hz : Complex.normSq z = 1)
    (rate : z.re = 1 - h ^ 2 * wellSlope (R ^ 2) / 2) (n : ℕ) :
    next h (reference R z n) (reference R z (n + 1)) = reference R z (n + 2) := by
  unfold reference
  rw [native_planar_step]
  apply congrArg₂ planarState
  · funext i
    simp [step, matterGrad, weighted, lineLap]
  · funext i
    have characteristic : z * z + 1 = (2 - (h : ℂ) ^ 2 * (wellSlope (R ^ 2) : ℂ)) * z := by
      rw [trace_of_unit hz, rate]
      push_cast
      ring
    have modulus : Complex.normSq ((R : ℂ) * z ^ (n + 1)) = R ^ 2 := by
      rw [Complex.normSq_mul, map_pow, hz, one_pow, mul_one, Complex.normSq_ofReal]
      ring
    unfold step regulatorGrad weighted lineLap
    simp only [modulus, zero_add, mul_zero, map_zero, zero_mul, zero_div, add_zero]
    rw [pow_succ z (n + 1), pow_succ z n]
    linear_combination -(R : ℂ) * z ^ n * characteristic

theorem bulk_tangent_phase {z : ℂ} (hz : Complex.normSq z = 1)
    (R : ℝ) (p : Profile) (i : ℤ) :
    tangentGrad p (fun _ => (R : ℂ) * z) i =
      ((R ^ 2 : ℝ) : ℂ) * (p i + lineLap p i / 361) := by
  unfold tangentGrad
  rw [show weighted p (fun _ => (R : ℂ) * z) = scale ((R : ℂ) * z) p by rfl, lineLap_scale]
  have hu : conj z * z = 1 := by rw [mul_comm, Complex.mul_conj, hz, Complex.ofReal_one]
  simp only [Complex.normSq_ofReal, hz, mul_one, map_mul, Complex.conj_ofReal,
    Complex.ofReal_pow]
  rw [show (R : ℂ) * conj z * ((R : ℂ) * z * lineLap p i) =
      (R : ℂ) ^ 2 * (conj z * z) * lineLap p i by ring, hu, mul_one]
  push_cast
  ring

/-- Both chosen bulk media have exact live histories, but each history is
homogeneous. This is a band witness, without any junction claim. -/
theorem separated_live_bands :
    let h : ℝ := 1 / 19
    let z₁ := phase (1 - h ^ 2 * wellSlope (20 ^ 2) / 2)
    let z₂ := phase (1 - h ^ 2 * wellSlope (21 ^ 2) / 2)
    (∀ n, next h (reference 20 z₁ n) (reference 20 z₁ (n + 1)) = reference 20 z₁ (n + 2)) ∧
    (∀ n, next h (reference 21 z₂ n) (reference 21 z₂ (n + 1)) = reference 21 z₂ (n + 2)) ∧
    -2 < spatialTrace 20 420 ∧ spatialTrace 20 420 < 2 ∧ 2 < spatialTrace 21 420 := by
  dsimp only
  refine ⟨?_, ?_, bulk_phase_window (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)⟩
  · intro n
    apply reference_step _ _ (phase_unit ?_) rfl
    norm_num [wellSlope]
  · intro n
    apply reference_step _ _ (phase_unit ?_) rfl
    norm_num [wellSlope]

/-- A single common rotation and no background Psi leave a second-order
spatial recurrence. Two adjacent exact exterior samples fix its entire
rightward continuation. -/
theorem no_compact_regulator_plateau (a : Profile) (R : ℂ) (K : ℝ) (start : ℤ)
    (stationary : ∀ i, backgroundGrad a i = (K : ℂ) * a i)
    (root : (wellSlope (Complex.normSq R) : ℂ) * R = (K : ℂ) * R)
    (here : a start = R) (previous : a (start - 1) = R) :
    ∀ n : ℕ, a (start + n) = R := by
  have forward i (hi : a i = R) (hp : a (i - 1) = R) : a (i + 1) = R := by
    have h := stationary i
    unfold backgroundGrad lineLap at h
    rw [hi, hp, root] at h
    linear_combination -(1 / 12 : ℂ) * h
  have pair (n : ℕ) : a (start + n) = R ∧ a (start + n - 1) = R := by
    induction n with
    | zero => simpa using And.intro here previous
    | succ n ih =>
        have hn := forward (start + n) ih.1 ih.2
        constructor
        · rw [show start + ((n + 1 : ℕ) : ℤ) = start + (n : ℤ) + 1 by omega]
          exact hn
        · rw [show start + ((n + 1 : ℕ) : ℤ) - 1 = start + (n : ℤ) by omega]
          exact ih.1
  exact fun n => (pair n).1

end

end Tunneling
