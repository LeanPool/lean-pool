/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SamplingData
public import LeanPool.Hilbert16.Proof.Geometry.HeightControl
public import LeanPool.Hilbert16.Paper.ChebyshevLevels
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Full real fibers of the prescribed sampling rows

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 219–221.
DAG node: `G04R_SamplingRows`. These results count every real abscissa, without
assuming that it belongs to a boundary edge. The only unproved inputs are the
existing height-control and Chebyshev-level theorems.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData

/-- The midpoint formula for the A sampling row, source §2.3, line 219. -/
theorem d_formula (s : ℕ) (i : Fin s) :
    d s i = 9 / 10 + (2 * (i.val : ℝ) + 3 / 2) / (40 * s + 20) := by
  unfold d level
  push_cast
  ring

/-- The midpoint formula for an interior B row, source §2.3, line 220. -/
theorem e_formula (s : ℕ) (i : Fin (s + 1)) (h0 : i.val ≠ 0) (hs : i.val ≠ s) :
    e s i = 9 / 10 + (2 * (i.val : ℝ) + 1 / 2) / (40 * s + 20) := by
  simp only [e, dite_eq_right h0, dite_eq_right hs, level]
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * i.val)]
  push_cast
  ring

/-- A rows lie strictly between 0.9 and 0.95, source §2.3, line 219. -/
theorem d_bounds (s : ℕ) (i : Fin s) : (9 / 10 : ℝ) < d s i ∧ d s i < 19 / 20 := by
  rw [d_formula]
  have hi : (i.val : ℝ) < s := by exact_mod_cast i.isLt
  have hn : (i.val : ℝ) + 1 ≤ s := by exact_mod_cast i.isLt
  have hd : (0 : ℝ) < 40 * s + 20 := by positivity
  constructor
  · exact lt_add_of_pos_right _ (div_pos (by positivity) hd)
  · apply (lt_sub_iff_add_lt').mp
    apply (div_lt_iff₀ hd).mpr
    linarith

/-- Interior B rows lie strictly between 0.9 and 0.95, source §2.3, line 220. -/
theorem e_interior_bounds (s : ℕ) (i : Fin (s + 1)) (h0 : i.val ≠ 0)
    (hs : i.val ≠ s) : (9 / 10 : ℝ) < e s i ∧ e s i < 19 / 20 := by
  rw [e_formula s i h0 hs]
  have hi : (i.val : ℝ) < s := by exact_mod_cast (show i.val < s by omega)
  have hd : (0 : ℝ) < 40 * s + 20 := by positivity
  constructor
  · exact lt_add_of_pos_right _ (div_pos (by positivity) hd)
  · apply (lt_sub_iff_add_lt').mp
    apply (div_lt_iff₀ hd).mpr
    linarith

/-- Including both extreme rows, B heights lie in [0.89,0.97]. -/
theorem e_bounds (s : ℕ) (i : Fin (s + 1)) :
    (89 / 100 : ℝ) ≤ e s i ∧ e s i ≤ 97 / 100 := by
  by_cases h0 : i.val = 0
  · simp [e, h0]
    norm_num
  by_cases hs : i.val = s
  · simp only [e, dite_eq_right h0, dite_eq_left hs]
    norm_num
  have h := e_interior_bounds s i h0 hs
  constructor <;> linarith

/-- The A, B and bottom heights are pairwise distinct, source §2.3, lines 219–221. -/
theorem sampling_distinct_heights (s : ℕ) :
    Function.Injective (d s) ∧ Function.Injective (e s) ∧
    (∀ i j, d s i ≠ e s j) ∧
    (∀ i, d s i ≠ bottomLevel) ∧ (∀ i, e s i ≠ bottomLevel) := by
  have hd : (0 : ℝ) < 40 * s + 20 := by positivity
  have hd0 := ne_of_gt hd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [d_formula, d_formula] at hij
    have he := (div_left_inj₀ hd0).mp (add_left_cancel hij)
    apply Fin.ext
    exact_mod_cast (show (i.val : ℝ) = j.val by linarith)
  · intro i j hij
    by_cases hi0 : i.val = 0
    · by_cases hj0 : j.val = 0
      · exact Fin.ext (hi0.trans hj0.symm)
      by_cases hjs : j.val = s
      · simp only [e, dite_eq_left hi0, dite_eq_right hj0, dite_eq_left hjs] at hij
        norm_num at hij
      have h := (e_interior_bounds s j hj0 hjs).1
      rw [← hij] at h
      simp [e, hi0] at h
      norm_num at h
    by_cases hj0 : j.val = 0
    · by_cases his : i.val = s
      · simp only [e, dite_eq_right hi0, dite_eq_left hj0, dite_eq_left his] at hij
        norm_num at hij
      have h := (e_interior_bounds s i hi0 his).1
      rw [hij] at h
      simp [e, hj0] at h
      norm_num at h
    by_cases his : i.val = s
    · by_cases hjs : j.val = s
      · exact Fin.ext (his.trans hjs.symm)
      have h := (e_interior_bounds s j hj0 hjs).2
      rw [← hij] at h
      simp only [e, dite_eq_right hi0, dite_eq_left his] at h
      norm_num at h
    by_cases hjs : j.val = s
    · have h := (e_interior_bounds s i hi0 his).2
      rw [hij] at h
      simp only [e, dite_eq_right hj0, dite_eq_left hjs] at h
      norm_num at h
    rw [e_formula s i hi0 his, e_formula s j hj0 hjs] at hij
    have he := (div_left_inj₀ hd0).mp (add_left_cancel hij)
    apply Fin.ext
    exact_mod_cast (show (i.val : ℝ) = j.val by linarith)
  · intro i j hij
    have hi := d_bounds s i
    by_cases hj0 : j.val = 0
    · rw [hij] at hi
      simp [e, hj0] at hi
      norm_num at hi
    by_cases hjs : j.val = s
    · rw [hij] at hi
      simp only [e, dite_eq_right hj0, dite_eq_left hjs] at hi
      norm_num at hi
    rw [d_formula, e_formula s j hj0 hjs] at hij
    have he := (div_left_inj₀ hd0).mp (add_left_cancel hij)
    have he' : 2 * i.val + 1 = 2 * j.val := by
      exact_mod_cast (show 2 * (i.val : ℝ) + 1 = 2 * j.val by linarith)
    omega
  · intro i he
    have h := (d_bounds s i).1
    rw [he] at h
    norm_num [bottomLevel] at h
  · intro i he
    have h := (e_bounds s i).1
    rw [he] at h
    norm_num [bottomLevel] at h

/-- Each full real A row has exactly `2s` simple intersections, source §2.3, line 219.
Use the regular Chebyshev level `1-d_l²`, which lies strictly between 0 and 1/4. -/
theorem sampling_a_rows (s : ℕ) (hs : 2 ≤ s) (i : Fin s) :
    {x : ℝ | A s (x, d s i) = 0}.Finite ∧
    {x : ℝ | A s (x, d s i) = 0}.ncard = 2 * s ∧
    ∀ x : ℝ, A s (x, d s i) = 0 → x ∈ Set.Ioo (-1 : ℝ) 1 ∧ deriv (q s) x ≠ 0 := by
  have hb := d_bounds s i
  have hlo : 0 < 1 - d s i ^ 2 := by nlinarith
  have hhi : 1 - d s i ^ 2 < 1 / 4 := by nlinarith
  have h := (chebyshev_levels s (by omega)).2.2.1 (1 - d s i ^ 2) hlo hhi
  change {x | q s x = 1 - d s i ^ 2}.Finite ∧
    {x | q s x = 1 - d s i ^ 2}.ncard = 2 * s ∧ _ at h
  have heq : {x : ℝ | A s (x, d s i) = 0} = {x | q s x = 1 - d s i ^ 2} := by
    ext x
    simp only [Set.mem_ofPred_eq, A]
    constructor <;> intro h <;> linarith
  refine ⟨heq ▸ h.1, heq ▸ h.2.1, ?_⟩
  intro x hx
  have hx' : q s x = 1 - d s i ^ 2 := by dsimp [A] at hx; linarith
  exact ⟨(h.2.2 x hx').1, (h.2.2 x hx').2.1⟩

/-- Each full real B row, including both extreme rows, has `2s` simple intersections.
Source §2.3, line 220. Monotonicity of H and its endpoint bounds put `1-H(e_l)`
strictly between 0 and 1/4, so the full regular-fiber theorem applies. -/
theorem sampling_b_rows (s : ℕ) (hs : 2 ≤ s) (i : Fin (s + 1)) :
    {x : ℝ | B s (x, e s i) = 0}.Finite ∧
    {x : ℝ | B s (x, e s i) = 0}.ncard = 2 * s ∧
    ∀ x : ℝ, B s (x, e s i) = 0 → x ∈ Set.Ioo (-1 : ℝ) 1 ∧ deriv (q s) x ≠ 0 := by
  rcases heightControl s hs with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _, _, hlo, _, hhi, _⟩
  have hb := e_bounds s i
  have he : e s i ∈ Set.Ici bottomLevel := by
    simp only [Set.mem_Ici, bottomLevel]
    linarith [hb.1]
  have h0 : (89 / 100 : ℝ) ∈ Set.Ici bottomLevel := by norm_num [bottomLevel]
  have h1 : (97 / 100 : ℝ) ∈ Set.Ici bottomLevel := by norm_num [bottomLevel]
  have hh0 := hm.monotoneOn h0 he hb.1
  have hh1 := hm.monotoneOn he h1 hb.2
  have h := (chebyshev_levels s (by omega)).2.2.1 (1 - H s (e s i))
    (by linarith) (by linarith)
  change {x | q s x = 1 - H s (e s i)}.Finite ∧
    {x | q s x = 1 - H s (e s i)}.ncard = 2 * s ∧ _ at h
  have heq : {x : ℝ | B s (x, e s i) = 0} = {x | q s x = 1 - H s (e s i)} := by
    ext x
    simp only [Set.mem_ofPred_eq, B]
    constructor <;> intro h <;> linarith
  refine ⟨heq ▸ h.1, heq ▸ h.2.1, ?_⟩
  intro x hx
  have hx' : q s x = 1 - H s (e s i) := by dsimp [B] at hx; linarith
  exact ⟨(h.2.2 x hx').1, (h.2.2 x hx').2.1⟩

/-- Polynomial regularity and the determinant of the active normal with `(0,1)`.
Source §2.3, lines 219–222. The horizontal derivative is exactly q′ because all
remaining terms depend only on the vertical coordinate. -/
theorem horizontal_normal (s : ℕ) (F : PerturbationFamily.Component)
    (hF : F = .A ∨ F = .B) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (componentValue s F) p ∧
    Matrix.det !![deriv (fun x : ℝ ↦ componentValue s F (x, p.2)) p.1,
      deriv (fun y : ℝ ↦ componentValue s F (p.1, y)) p.2; 0, 1] = deriv (q s) p.1 := by
  rcases hF with rfl | rfl
  · constructor
    · unfold componentValue A q f
      fun_prop
    · simp [componentValue, A, Matrix.det_fin_two, deriv_sub_const, deriv_add_const]
  · constructor
    · unfold componentValue B q f H
      fun_prop
    · simp [componentValue, B, Matrix.det_fin_two, deriv_sub_const, deriv_add_const]

end Hilbert16.SamplingData
