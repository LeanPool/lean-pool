/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Basis

/-!
# The angular formula for homogeneous harmonic polynomials in three variables

We express the spherical average of the row determinant and the Jacobian
at a common zero in terms of the angular expansion.
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Angular

open Cartesian
variable {n : ℕ} [NeZero n] {f g : Signed.Form}

/-- The conclusions in an orthonormal frame where the common zero is
the north pole. Both the actual determinant integral and the formal
Jacobian are evaluated without any simplicity assumption. -/
structure AtPole (n : ℕ) [NeZero n] (f g : Signed.Form) (A B : Fin n → Coeff) : Prop where
  first : Represents n f A
  second : Represents n g B
  matrix_exists : Nonempty (Signed.Rows n f g 0)
  primitive : ∀ z φ, HasDerivAt (inverse A z) (harmonic A z φ) φ
  primitive_mean : ∀ z, average (inverse A z) = 0
  integral : ∀ D : Signed.Rows n f g 0, Signed.average D.det = N n * T A B
  pairing : ∀ D : Signed.Rows n f g 0, Signed.average D.det = N n * inner (inverse A) (harmonic B)
  jacobian : Signed.jacobian f g 0 = N n * (lambda n / 2) * det (A 0) (B 0)
  ratio : Signed.jacobian f g 0 ≠ 0 →
    Law.rate n * (Law.determinantMoment n f g / Signed.jacobian f g 0) =
      T A B / det (A 0) (B 0)

theorem AtPole.unique {A B A' B' : Fin n → Coeff} (h : AtPole n f g A B)
    (h' : AtPole n f g A' B') : A = A' ∧ B = B' :=
  ⟨h.first.unique h'.first, h.second.unique h'.second⟩

theorem atPole_of_coordinates (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    {A B : Fin n → Coeff} (ha : Represents n f A) (hb : Represents n g B) :
    AtPole n f g A B := by
  obtain ⟨hex, hi, hj⟩ := shared_formulas hf hg ha hb
  refine ⟨ha, hb, hex, inverse_derivative _, inverse_zero_mean _, ?_, ?_, ?_, ?_⟩
  · intro D
    exact (hi D).trans (moment_formula _ _)
  · intro D
    rw [hi, inverse_pairing, moment_formula]
  · rw [hj, jacobian_formula]
  · intro hs
    have hm : Law.determinantMoment n f g = moment A B := by
      unfold Law.determinantMoment
      split
      · exact hi _
      · contradiction
    rw [hm, hj]
    exact normalized_formula A B (hj ▸ hs)

theorem atPole (hf : Signed.Harmonic n f) (hg : Signed.Harmonic n g)
    (hf₀ : Signed.onChart f 0 = 0) (hg₀ : Signed.onChart g 0 = 0) :
    ∃ A B, AtPole n f g A B := by
  obtain ⟨A, ha⟩ := represents_of_zero hf hf₀
  obtain ⟨B, hb⟩ := represents_of_zero hg hg₀
  exact ⟨A, B, atPole_of_coordinates hf.1 hg.1 ha hb⟩

/-- The determinant and weight formulas in a frame centered at any common zero. -/
theorem theorem7 (F : Law.Frames) (u : Signed.Sphere)
    (hf : Signed.Harmonic n f) (hg : Signed.Harmonic n g)
    (hf₀ : Signed.value f u = 0) (hg₀ : Signed.value g u = 0) :
    ∃ A B, AtPole n (Law.inFrame F u f) (Law.inFrame F u g) A B ∧
      (Signed.jacobian (Law.inFrame F u f) (Law.inFrame F u g) 0 ≠ 0 →
        Law.rate n * Law.weight n F f g u = T A B / det (A 0) (B 0)) := by
  obtain ⟨A, B, h⟩ := atPole (frame_harmonic F u hf) (frame_harmonic F u hg)
    ((frame_value F u f).trans hf₀) ((frame_value F u g).trans hg₀)
  exact ⟨A, B, h, h.ratio⟩

end ForgetDB.Harmonics.Angular
