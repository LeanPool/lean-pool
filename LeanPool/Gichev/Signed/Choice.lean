/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Division
public import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Tactic.LinearCombination

/-! # The determinant at any affine center

The matrix exists at every common zero and its class modulo (f, g)
is independent of the two polynomial rows chosen there. -/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed
open MvPolynomial Division

variable {n : ℕ} {f g : Form} {p : Point}

/-- A row of divided differences, valid for all centers. -/
structure Row (n : ℕ) (f : Form) where
  /-- The coefficient of `X - p₁ Z` in the homogeneous expansion of `f` about `p`. -/
  a : Point → Form
  /-- The coefficient of `Y - p₂ Z` in the homogeneous expansion of `f` about `p`. -/
  b : Point → Form
  ha : Family a
  hb : Family b
  deg_a : ∀ p, (a p).IsHomogeneous (n - 1)
  deg_b : ∀ p, (b p).IsHomogeneous (n - 1)
  decompose : ∀ p, f = a p * U p + b p * V p + C (onChart f p) * X 2 ^ n

theorem row_nonempty (hf : f.IsHomogeneous n) : Nonempty (Row n f) := by
  obtain ⟨a, b, ha, hb, h₁, h₂, _, he⟩ := express hf
  exact ⟨⟨a, b, ha, hb, h₁, h₂, he⟩⟩

/-- A choice of two continuously varying coefficients for the expansion of `f` at each center. -/
def row (hf : f.IsHomogeneous n) : Row n f := Classical.choice (row_nonempty hf)

theorem Row.exactAt (A : Row n f) (hf : onChart f p = 0) : f = A.a p * U p + A.b p * V p := by
  simpa only [hf, map_zero, zero_mul, add_zero] using A.decompose p

/-- The two coefficient rows of `f` and `g` specialized at their common zero `p`. -/
def Row.matrix (A : Row n f) (B : Row n g) (hf : onChart f p = 0)
    (hg : onChart g p = 0) : Rows n f g p :=
  ⟨A.a p, A.b p, B.a p, B.b p, A.deg_a _, A.deg_b _, B.deg_a _, B.deg_b _,
    A.exactAt hf, B.exactAt hg⟩

/-- The determinant of the coefficient rows `A` and `B` evaluated at the same center. -/
def Row.det (A : Row n f) (B : Row n g) (p : Point) : Form :=
  A.a p * B.b p - A.b p * B.a p

theorem Row.family_det (A : Row n f) (B : Row n g) : Family (A.det B) :=
  (A.ha.mul B.hb).sub (A.hb.mul B.ha)

private def shift (p : Point) : Form →ₐ[ℝ] Form :=
  aeval ![X 0 + C p.1 * X 2, X 1 + C p.2 * X 2, X 2]

private theorem shift_V (p : Point) : shift p (V p) = X 1 := by simp [V, shift]

private theorem shift_U (p : Point) : shift p (U p) = X 0 := by simp [U, shift]

private theorem shift_inv (p : Point) (f : Form) : shift (-p) (shift p f) = f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [shift]
  | add q r h k => rw [map_add, map_add, h, k]
  | mul_X q i h =>
    rw [map_mul, map_mul, h]
    fin_cases i <;> simp [shift]

private theorem row_difference {a b c d : Form}
    (h : a * U p + b * V p = c * U p + d * V p) :
    ∃ r : Form, a = c + V p * r ∧ b = d - U p * r := by
  have he : (a - c) * U p = (d - b) * V p := by linear_combination h
  have hd : X 1 ∣ shift p (a - c) * X 0 := by
    rw [← shift_U p, ← map_mul, he, map_mul, shift_V]
    exact dvd_mul_left _ _
  have hn : ¬ (X 1 : Form) ∣ X 0 := fun hy => (by decide : (1 : Fin 3) ≠ 0) (X_dvd_X.mp hy)
  obtain ⟨r, hr⟩ := (X_dvd_mul_iff.mp hd).resolve_right hn
  have hu : a - c = V p * shift (-p) r := by
    rw [← shift_inv p (a - c), hr, ← shift_V p, map_mul, shift_inv]
  have hv : V p ≠ 0 := fun h => X_ne_zero (R := ℝ) (1 : Fin 3)
    ((shift_V p).symm.trans (by rw [h, map_zero]))
  refine ⟨shift (-p) r, by linear_combination hu, ?_⟩
  apply mul_right_cancel₀ hv
  rw [hu] at he
  linear_combination he

theorem Rows.diff_mem (D E : Rows n f g p) :
    D.det - E.det ∈ Ideal.span ({f, g} : Set Form) := by
  obtain ⟨r, h₁, h₂⟩ := row_difference (p := p) (D.first.symm.trans E.first)
  obtain ⟨s, h₃, h₄⟩ := row_difference (p := p) (D.second.symm.trans E.second)
  refine Ideal.mem_span_pair.mpr ⟨-s, r, ?_⟩
  have hf : f = E.a * U p + E.b * V p := E.first
  have hg : g = E.c * U p + E.d * V p := E.second
  rw [Rows.det, Rows.det, h₁, h₂, h₃, h₄]
  linear_combination -s * hf + r * hg

theorem Rows.independent (D E : Rows n f g p) (hf : Harmonic n f) (hg : Harmonic n g)
    (hn : 0 < n) : average D.det = average E.det := by
  apply sub_eq_zero.mp
  rw [← Angular.Cartesian.mean_sub]
  exact kills_ideal hf hg hn (D.homogeneous.sub E.homogeneous) (D.diff_mem E)

end ForgetDB.Harmonics.Signed
