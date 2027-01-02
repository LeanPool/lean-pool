/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Lower

/-! # The harmonic integral kills every lower degree

Here the pole is arbitrary. The zonal term requires the Rodrigues
orthogonality with exponent zero. -/

@[expose] public section
noncomputable section
open Real MvPolynomial Finset
open scoped Polynomial
namespace ForgetDB.Harmonics.Signed
open Angular.Cartesian
variable {n d : ℕ} {f p : Form}

private theorem zonal_atom (hf : f.IsHomogeneous n)
    (he : ∀ h ∈ Set.Icc (-1 : ℝ) 1, ∀ t, eval (point h t) f = (Angular.base n 0).eval h)
    (m j b : ℕ) (a : Angular.Coeff) (hd : m + j + 2 * b < n) :
    average (f * atom m j b a) = 0 := by
  let c := Angular.average (Angular.mode a m)
  have he' (h : ℝ) (hh : h ∈ Set.Icc (-1 : ℝ) 1) :
      Angular.average (trace (f * atom m j b a) h) =
        ((Angular.base n 0).eval h * h ^ j * Angular.radius h ^ m) * c := by
    have hh' : trace (f * atom m j b a) h = fun t =>
        ((Angular.base n 0).eval h * h ^ j * Angular.radius h ^ m) * Angular.mode a m t := by
      funext t
      rw [trace, map_mul, he h hh t, atom_eval _ _ _ _ hh]
      ring
    rw [hh', Angular.average_mul]
  rw [sphere_average (hf.mul (atom_degree _ _ _ _)), Angular.sphere]
  by_cases hm : m = 0
  · subst m
    let r : ℝ[X] := Polynomial.X ^ j
    have hl : Angular.Below n r := by
      intro i hi
      unfold r
      rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)]
    have hi := Angular.raw_lower n 0 r hl
    have hx : Angular.I (Angular.base n 0 * r) = 0 := by
      rw [pow_zero, one_mul] at hi
      rw [Angular.base, mul_assoc, Angular.I_const, hi, mul_zero]
    have hz : (∫ h in (-1 : ℝ)..1, Angular.average (trace (f * atom 0 j b a) h)) =
        ∫ h in (-1 : ℝ)..1, c * (Angular.base n 0 * r).eval h := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      intro h hh
      simp only [he' h hh, pow_zero, mul_one, Polynomial.eval_mul, r,
        Polynomial.eval_pow, Polynomial.eval_X, mul_comm c]
    rw [hz, intervalIntegral.integral_const_mul, ← Angular.I, hx, mul_zero, zero_div]
  · have hc : c = 0 := Angular.average_mode _ _ hm
    have hz : (∫ h in (-1 : ℝ)..1, Angular.average (trace (f * atom m j b a) h)) =
        ∫ _ in (-1 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      intro h hh
      simp only [he' h hh, hc, mul_zero]
    rw [hz]
    simp

private theorem zonal_lower (hf : f.IsHomogeneous n)
    (he : ∀ h ∈ Set.Icc (-1 : ℝ) 1, ∀ t, eval (point h t) f = (Angular.base n 0).eval h)
    (hp : p.IsHomogeneous d) (hd : d < n) : average (f * p) = 0 := by
  have hs := span_all hp
  clear hp
  induction hs using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m, j, b, a, rfl, rfl⟩ := hp
    exact zonal_atom hf he m j b a hd
  | zero => rw [mul_zero, mean_zero]
  | add p r _ _ hp hr => rw [mul_add, mean_add, hp, hr, add_zero]
  | smul a p _ hp => rw [smul_eq_C_mul, mul_left_comm, mean_const, hp, mul_zero]

theorem Harmonic.lower (hf : Harmonic n f) (hp : p.IsHomogeneous d) (hd : d < n) :
    average (f * p) = 0 := by
  obtain ⟨F, he⟩ := Angular.Cartesian.expand hf.1 hf.2
  obtain ⟨Z, hz, ez⟩ := lift_base n 0
  have ha : Represents n (f - C F.zonal * Z) F.modes := by
    intro h hh t
    rw [map_sub, map_mul, eval_C, he h hh t, ez h hh t, Angular.Expansion.value,
      add_sub_cancel_left]
  have hi := orthogonal_lower (hf.1.sub (hz.C_mul _)) ha hp hd
  rw [sub_mul, mean_sub, mul_assoc, mean_const, zonal_lower hz ez hp hd,
    mul_zero, sub_zero] at hi
  exact hi

theorem mean_sum {ι : Type} (s : Finset ι) (v : ι → Form) :
    average (∑ i ∈ s, v i) = ∑ i ∈ s, average (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mean_zero]
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, mean_add, ih]

/-- Orthogonality to every polynomial of strictly smaller total degree. -/
theorem Harmonic.orthogonal (hf : Harmonic n f) (hd : p.totalDegree < n) :
    average (f * p) = 0 := by
  conv_lhs => arg 1; rhs; rw [← sum_homogeneousComponent p]
  rw [mul_sum, mean_sum]
  exact sum_eq_zero fun i hi => hf.lower (homogeneousComponent_isHomogeneous _ _)
    (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hi)) hd)

theorem Harmonic.mean_zero (hf : Harmonic n f) (hn : 0 < n) : average f = 0 := by
  simpa using hf.lower (isHomogeneous_one _ _) hn

end ForgetDB.Harmonics.Signed
