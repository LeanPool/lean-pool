/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Area

/-! The common-pole harmonic is orthogonal to all lower-degree forms.
This makes the determinant integral independent of the chosen rows. -/

@[expose] public section
noncomputable section
open Real MvPolynomial Finset
open scoped Polynomial
namespace ForgetDB.Harmonics.Angular.Cartesian

variable {n : ℕ} {f : R} {A : Fin n → Coeff}

theorem average_projection (A : Fin n → Coeff) (i : Fin n) (a : Coeff) (h : ℝ) :
    average (fun t => harmonic A h t * mode a (i.val + 1) t) =
      amplitude 1 h i * diagonal (A i) a (i.val + 1) := by
  have he : (fun t => harmonic A h t * mode a (i.val + 1) t) = fun t =>
      ∑ j, amplitude 1 h j * (mode (A j) (j.val + 1) t * mode a (i.val + 1) t) := by
    funext t
    rw [harmonic, wave, sum_mul]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [he, average_sum (fun _ => by fun_prop), sum_eq_single i]
  · rw [average_mul, modes_product, ite_eq_left rfl]
  · intro j _ hj
    have hn : j.val + 1 ≠ i.val + 1 := fun h => hj (Fin.ext (Nat.add_right_cancel h))
    rw [average_mul, modes_product, ite_eq_right hn, mul_zero]
  · simp

theorem angular_atom (ha : Represents n f A) (m j b : ℕ) (a : Coeff)
    {h : ℝ} (hh : h ∈ Set.Icc (-1 : ℝ) 1) :
    average (trace (f * atom m j b a) h) =
      (h ^ j * radius h ^ m) * average (fun t => harmonic A h t * mode a m t) := by
  have he : trace (f * atom m j b a) h =
      fun t => (h ^ j * radius h ^ m) * (harmonic A h t * mode a m t) := by
    funext t
    rw [trace, map_mul, ha h hh t, atom_eval _ _ _ _ hh]
    ring
  rw [he, average_mul]

theorem orthogonal_atom (hf : f.IsHomogeneous n) (ha : Represents n f A)
    (m j b : ℕ) (a : Coeff) (hdeg : m + j + 2 * b < n) :
    Signed.average (f * atom m j b a) = 0 := by
  rw [sphere_average (hf.mul (atom_degree _ _ _ _)), sphere]
  cases m with
  | zero =>
    have he : (∫ h in (-1 : ℝ)..1, average (trace (f * atom 0 j b a) h)) =
        ∫ _ in (-1 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      intro h hh
      dsimp only
      rw [angular_atom ha _ _ _ _ hh]
      have h₀ : (fun t => harmonic A h t * mode a 0 t) = fun t => a.a * harmonic A h t := by
        funext t
        simp [mode, mul_comm]
      rw [h₀, average_mul]
      unfold harmonic
      rw [average_wave, mul_zero, mul_zero]
    rw [he]
    simp
  | succ k =>
    let i : Fin n := ⟨k, by omega⟩
    let p : ℝ[X] := v ^ (k + 1) * q i * Polynomial.X ^ j
    have hl : Below (n - (k + 1)) (Polynomial.X ^ j) := by
      intro l h
      rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)]
    have hi : I p = 0 := (base_orthogonal (n - (k + 1)) k).lower _ hl
    have he : (∫ h in (-1 : ℝ)..1, average (trace (f * atom (k + 1) j b a) h)) =
        ∫ h in (-1 : ℝ)..1, diagonal (A i) a (k + 1) * p.eval h := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      intro h hh
      dsimp only
      rw [angular_atom ha _ _ _ _ hh, average_projection A i a]
      have hr : radius h ^ (k + 1) * radius h ^ (k + 1) = (1 - h ^ 2) ^ (k + 1) := by
        rw [← mul_pow, ← sq, radius, Real.sq_sqrt (by nlinarith [hh.1, hh.2])]
      simp only [p, v, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X, amplitude, radialPart]
      change _ * (radius h ^ (k + 1) * _ * diagonal _ _ (k + 1)) = _
      rw [← hr]
      ring
    rw [he, intervalIntegral.integral_const_mul, ← I, hi, mul_zero, zero_div]

theorem orthogonal_lower {d : ℕ} {p : R} (hf : f.IsHomogeneous n) (ha : Represents n f A)
    (hp : p.IsHomogeneous d) (hd : d < n) :
    Signed.average (f * p) = 0 := by
  have hs := span_all hp
  clear hp
  induction hs using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m, j, b, a, rfl, rfl⟩ := hp
    exact orthogonal_atom hf ha m j b a hd
  | zero => rw [mul_zero, mean_zero]
  | add p r _ _ hp hr => rw [mul_add, mean_add, hp, hr, add_zero]
  | smul a p _ hp => rw [smul_eq_C_mul, mul_left_comm, mean_const, hp, mul_zero]

end ForgetDB.Harmonics.Angular.Cartesian
