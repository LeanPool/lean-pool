/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Complex
import Mathlib.Tactic.LinearCombination

/-! # Exact interpolation at distinct simple complex zeros

For each root a homogeneous determinant of degree 2n−2 vanishes at all
the other roots and evaluates to the local Jacobian at its own root. -/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed
open MvPolynomial Division Finset

/-- A common zero in the complex affine chart with nonvanishing Jacobian determinant. -/
def SimpleAt (f g : Form) (z : CPoint) : Prop :=
  atC z f = 0 ∧ atC z g = 0 ∧ jacC f g z ≠ 0

variable {n : ℕ} {f g : Form} {z : CPoint}

private theorem complex_row (hf : f.IsHomogeneous n) (hz : atC z f = 0) :
    ∃ a b : CForm, a.IsHomogeneous (n - 1) ∧ b.IsHomogeneous (n - 1) ∧
      extend f = a * (X 0 - C z.1 * X 2) + b * (X 1 - C z.2 * X 2) := by
  obtain ⟨a, b, _, _, ha, hb, _, h⟩ := express (show (extend f).IsHomogeneous n from hf.map _)
  exact ⟨a z, b z, ha z, hb z, by
    simpa only [atC_extend, hz, map_zero, zero_mul, add_zero] using h z⟩

private theorem complex_partial {a b : CForm}
    (h : extend f = a * (X 0 - C z.1 * X 2) + b * (X 1 - C z.2 * X 2)) :
    atC z (pderiv 0 f) = eval (pt z) a ∧ atC z (pderiv 1 f) = eval (pt z) b := by
  have he (i : Fin 3) : atC z (pderiv i f) = eval (pt z) (pderiv i (extend f)) := by
    rw [← atC_extend, extend, pderiv_map]
  rw [he, he, h]
  simp [pt, pderiv_X, Derivation.leibniz]

theorem complex_separator (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hz : SimpleAt f g z) :
    ∃ h : CForm, h.IsHomogeneous (n - 1 + (n - 1)) ∧ eval (pt z) h = 1 ∧
      ∀ w, w ≠ z → atC w f = 0 → atC w g = 0 → eval (pt w) h = 0 := by
  obtain ⟨a, b, ha, hb, h₁⟩ := complex_row hf hz.1
  obtain ⟨c, d, hc, hd, h₂⟩ := complex_row hg hz.2.1
  let Δ := a * d - b * c
  have hs : eval (pt z) Δ = jacC f g z := by
    obtain ⟨h₃, h₄⟩ := complex_partial h₁
    obtain ⟨h₅, h₆⟩ := complex_partial h₂
    simp only [jacC, h₃, h₄, h₅, h₆, Δ, map_sub, map_mul]
  refine ⟨C (jacC f g z)⁻¹ * Δ, ((ha.mul hd).sub (hb.mul hc)).C_mul _, ?_, ?_⟩
  · rw [map_mul, eval_C, hs, inv_mul_cancel₀ hz.2.2]
  intro w hw hwf hwg
  have h₃ := congrArg (eval (pt w)) h₁
  have h₄ := congrArg (eval (pt w)) h₂
  rw [atC_extend, hwf] at h₃
  rw [atC_extend, hwg] at h₄
  simp only [pt, Fin.isValue, map_add, map_mul, map_sub, eval_X, Matrix.cons_val_zero,
    eval_C, Matrix.cons_val, mul_one, Matrix.cons_val_one] at h₃ h₄
  let e := eval (pt w)
  have he : e a * (w.1 - z.1) + e b * (w.2 - z.2) = 0 := h₃.symm
  have he' : e c * (w.1 - z.1) + e d * (w.2 - z.2) = 0 := h₄.symm
  have hx : (w.1 - z.1) * e Δ = 0 := by
    rw [show Δ = a * d - b * c from rfl, map_sub, map_mul, map_mul]
    linear_combination (e d) * he - (e b) * he'
  have hy : (w.2 - z.2) * e Δ = 0 := by
    rw [show Δ = a * d - b * c from rfl, map_sub, map_mul, map_mul]
    linear_combination (e a) * he' - (e c) * he
  rw [map_mul]
  apply mul_eq_zero_of_right
  by_contra hn
  exact hw (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hn))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hn)))

theorem complex_interpolate (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    {ι : Type} [Finite ι] {z : ι → CPoint} (hi : Function.Injective z)
    (hs : ∀ i, SimpleAt f g (z i)) (y : ι → ℂ) :
    ∃ p : CForm, p.IsHomogeneous (n - 1 + (n - 1)) ∧ ∀ i, eval (pt (z i)) p = y i := by
  let := Fintype.ofFinite ι
  classical
  choose h hd he hz using fun i => complex_separator hf hg (hs i)
  refine ⟨∑ i, C (y i) * h i, IsHomogeneous.sum _ _ _ (fun i _ => (hd i).C_mul _), ?_⟩
  intro i
  rw [map_sum, sum_eq_single i]
  · rw [map_mul, eval_C, he, mul_one]
  · intro j _ hj
    rw [map_mul, hz j _ (mt (@hi i j) (Ne.symm hj)) (hs i).1 (hs i).2.1, mul_zero]
  · simp

end ForgetDB.Harmonics.Signed
