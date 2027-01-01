/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Goldstone.Spectrum
public import Mathlib.Tactic.ComputeDegree

/-! # Quartic completeness of the real temporal spectrum -/

@[expose] public section
namespace C19Goldstone

open C19Jeans C19Bogoliubov C19Core.CoarseGraining Polynomial
noncomputable section

/-- The temporal spectral determinant at spatial symbol `k`, as a polynomial. -/
def determinantPoly (k : ℝ) : ℝ[X] :=
  ((C (carrierCos seed) * X + C (matterSpatial seed k + 2 * occupation seed)) *
      (X + C (chiSpatial seed k + chiRadial seed)) -
      C (occupation seed * seed * (2 + gamma * k) ^ 2)) *
    ((C (carrierCos seed) * X + C (matterSpatial seed k)) *
      (X + C (chiSpatial seed k)) -
      C (occupation seed * seed * (gamma * k) ^ 2)) +
    C (carrierSinSq seed) * X * (C (4 / timeStep ^ 2) + X) *
      (X + C (chiSpatial seed k + chiRadial seed)) *
      (X + C (chiSpatial seed k))

theorem determinantPoly_eval (k d : ℝ) :
    (determinantPoly k).eval d = determinant seed k d := by
  simp [determinantPoly, determinant, radialMinor, phaseMinor,
    radialDiagonal, phaseDiagonal]
  ring

theorem determinantPoly_degree_le (k : ℝ) :
    (determinantPoly k).natDegree ≤ 4 := by
  unfold determinantPoly
  compute_degree!

/-- The four disjoint certified roots exhaust the real quartic spectrum.
Every real temporal parameter of this four-row live tangent is in the strict
centered-step unit band. This is linear spectral stability of the specified
occupied sector, not a nonlinear orbital bound. -/
theorem all_real_temporal_roots_in_unit_band {k d : ℝ}
    (hk : 0 < k) (hmax : k < 48)
    (hd : determinant seed k d = 0) :
    -1444 < d ∧ d < 0 := by
  obtain ⟨d₁, d₂, d₃, d₄, hz₁, h₁, hz₂, h₂, hz₃, h₃, hz₄, h₄⟩ :=
    four_stable_root_intervals hk hmax
  have h12 : d₁ < d₂ := by linarith [h₁.2, h₂.1]
  have h23 : d₂ < d₃ := by linarith [h₂.2, h₃.1, hmax]
  have h34 : d₃ < d₄ := by linarith [h₃.2, h₄.1, hk]
  have h13 : d₁ < d₃ := lt_trans h12 h23
  have h14 : d₁ < d₄ := lt_trans h13 h34
  have h24 : d₂ < d₄ := lt_trans h23 h34
  let S : Finset ℝ := {d₁, d₂, d₃, d₄}
  have hcard : S.card = 4 := by
    dsimp [S]
    simp [ne_of_lt h12, ne_of_lt h13, ne_of_lt h14,
      ne_of_lt h23, ne_of_lt h24, ne_of_lt h34]
  have hp0 : determinantPoly k ≠ 0 := by
    intro he
    have h := sign_left_outer hk hmax
    rw [← determinantPoly_eval, he] at h
    simp at h
  have hroots (x : ℝ) (hx : x ∈ S) : (determinantPoly k).eval x = 0 := by
    rw [determinantPoly_eval]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hz₁
    · exact hz₂
    · exact hz₃
    · exact hz₄
  have hcomplete := (determinantPoly k).roots_eq_of_natDegree_le_card_of_ne_zero
    hroots (by rw [hcard]; exact determinantPoly_degree_le k) hp0
  have hmem : d ∈ S := by
    have he : (determinantPoly k).eval d = 0 := by rw [determinantPoly_eval]; exact hd
    have hm : d ∈ (determinantPoly k).roots := ((determinantPoly k).mem_roots hp0).2 he
    rw [hcomplete] at hm
    exact hm
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · constructor <;> linarith [h₁.1, h₁.2]
  · constructor <;> linarith [h₂.1, h₂.2]
  · constructor <;> linarith [h₃.1, h₃.2, hmax, hk]
  · constructor
    · linarith [h₄.1, hmax]
    · by_contra! hh
      have he : d = 0 := by linarith [h₄.2]
      rw [he] at hz₄
      exact (sign_right_phase hk hmax).ne hz₄.symm

theorem all_real_temporal_roots_unit {k d : ℝ}
    (hk : 0 < k) (hmax : k < 48)
    (hd : determinant seed k d = 0) :
    MultiplierLaw d (unitMultiplier d) ∧
    Complex.normSq (unitMultiplier d) = 1 := by
  obtain ⟨hlo, hhi⟩ := all_real_temporal_roots_in_unit_band hk hmax hd
  exact centered_unit_multiplier hlo hhi

end
end C19Goldstone
