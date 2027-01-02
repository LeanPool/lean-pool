/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Forms

/-! # Harmonic bases, local frames and determinant weights -/

@[expose] public section

open Finset
open ForgetDB.Harmonics.Signed

noncomputable section
namespace ForgetDB.Harmonics.Law

/-- Half of the degree-`n` spherical Laplacian eigenvalue in absolute value. -/
def rate (n : ℕ) : ℝ := n * ((n : ℝ) + 1) / 2

/-- Indices for the `2n + 1` real spherical harmonics in a degree-`n` basis. -/
abbrev Modes (n : ℕ) := Fin (2 * n + 1)
/-- Two rows of coefficients in the degree-`n` basis. -/
abbrev Sample (n : ℕ) := (Bool × Modes n) → ℝ

variable {n : ℕ}

/-- The form with coefficients in the row selected by `i`. -/
def expansion (b : Modes n → Form) (x : Sample n) (i : Bool) : Form :=
  ∑ j, (x (i, j)) • b j

/-- An orthonormal basis for the degree-n harmonic forms. -/
structure Basis (n : ℕ) where
  /-- Harmonic form associated with each basis index. -/
  mode : Modes n → Form
  harmonic : ∀ i, Harmonic n (mode i)
  ortho : ∀ i j, average (mode i * mode j) = if i = j then 1 else 0
  spans : ∀ f, Harmonic n f → ∃ x : Modes n → ℝ, f = ∑ j, x j • mode j

/-- The third basis vector is the pole and the first two are tangent. -/
structure Frames where
  /-- Three frame vectors at each point of the sphere. -/
  axis : Sphere → Fin 3 → Space
  ortho : ∀ z, Orthonormal ℝ (axis z)
  north : ∀ z, axis z 2 = z.val

/-- Express the form in coordinates relative to the orthonormal frame at `z`. -/
def inFrame (T : Frames) (z : Sphere) (f : Form) : Form :=
  MvPolynomial.aeval (fun i => ∑ j,
    MvPolynomial.C (T.axis z j i) * MvPolynomial.X j) f

/-- Average of the row determinant at the chart origin, with value zero when no row expansion
exists. -/
def determinantMoment (n : ℕ) (f g : Form) : ℝ := by
  classical
  exact if h : Nonempty (Rows n f g 0) then average (Classical.choice h).det else 0

/-- On a simple real zero this is the determinant moment divided by the
Jacobian in the selected orthonormal frame. -/
def weight (n : ℕ) (T : Frames) (f g : Form) (z : Sphere) : ℝ :=
  let u := inFrame T z f
  let v := inFrame T z g
  determinantMoment n u v / jacobian u v 0

end ForgetDB.Harmonics.Law
