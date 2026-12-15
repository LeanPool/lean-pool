/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualGuestExpandingDiagonal
public import LeanPool.C179Clock.C179Cover.ActualGuestMatchedLorentzPropagation
public import LeanPool.C179Clock.C179Cover.ActualConjugateDiagonalPolynomial
import Mathlib.Data.List.Induction

/-! Appendix E: Actual Comparison Translated Diagonal Words. -/

@[expose] public section
namespace C179Cover

open Matrix Set UpperHalfPlane A62U5.Deck C179Cover.CalibratedAcquisition
open scoped MatrixGroups UpperHalfPlane
noncomputable section

/-- The predicate that the image of one native deck matrix preserves the Lorentz pairing. -/
def c179ComparedLorentz (T : CoverMatrix →ₗ[ℝ] CoverMatrix) (g : PGL(2, ℝ)) : Prop :=
  ∀ x y : CoverVector,
    lorentzPair ((T (actualDeckMatrix g)).mulVec x) ((T (actualDeckMatrix g)).mulVec y) =
      lorentzPair x y

/-- The real-linear comparison after fixed native left and right deck translations. -/
def c179TranslatedComparison (T : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (a b : PGL(2, ℝ)) : CoverMatrix →ₗ[ℝ] CoverMatrix :=
  T.comp ((LinearMap.mulRight ℝ (actualDeckMatrix b)).comp
    (LinearMap.mulLeft ℝ (actualDeckMatrix a)))

theorem c179_translated_comparison_at_actual_deck (T : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (a g b : PGL(2, ℝ)) :
    c179TranslatedComparison T a b (actualDeckMatrix g) =
      T (actualDeckMatrix (a * g * b)) := by
  change T (actualDeckMatrix a * actualDeckMatrix g * actualDeckMatrix b) = _
  rw [actual_deck_mul, actual_deck_mul]

theorem c179_original_comparison_lorentz_diagonal_words
    (Λ : Subgroup PGL(2, ℝ)) (T : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (hGuest : ∀ g : Λ, c179ComparedLorentz T (g : PGL(2, ℝ)))
    (q : PGL(2, ℝ)) (r : ℝˣ) (hr : 1 < (r : ℝ))
    (hg : q * c179NativeDiagonalLabel r * q⁻¹ ∈ Λ)
    (w : List PGL(2, ℝ))
    (hw : ∀ a ∈ w, a ∈ Λ ∨ ∃ s : ℝˣ, a = q * c179NativeDiagonalLabel s * q⁻¹) :
    ∀ b : Λ, c179ComparedLorentz T (w.prod * (b : PGL(2, ℝ))) := by
  induction w using List.reverseRecOn with
  | nil =>
    intro b
    simpa only [List.prod_nil, one_mul] using hGuest b
  | append_singleton w a ih =>
    have ha : a ∈ Λ ∨ ∃ s : ℝˣ, a = q * c179NativeDiagonalLabel s * q⁻¹ :=
      hw a (by simp)
    have hPrev (b : Λ) : c179ComparedLorentz T (w.prod * (b : PGL(2, ℝ))) :=
      ih (fun z hz => hw z (List.mem_append.2 (Or.inl hz))) b
    intro b
    rw [List.prod_append, List.prod_singleton]
    rcases ha with ha | ⟨s, rfl⟩
    · simpa only [Subgroup.coe_mul, mul_assoc] using hPrev ((⟨a, ha⟩ : Λ) * b)
    · let V := c179TranslatedComparison T w.prod (b : PGL(2, ℝ))
      have hV (g : Λ) : c179ComparedLorentz V (g : PGL(2, ℝ)) := by
        unfold c179ComparedLorentz
        intro x y
        change lorentzPair
          ((c179TranslatedComparison T w.prod (b : PGL(2, ℝ))
            (actualDeckMatrix (g : PGL(2, ℝ)))).mulVec x)
          ((c179TranslatedComparison T w.prod (b : PGL(2, ℝ))
            (actualDeckMatrix (g : PGL(2, ℝ)))).mulVec y) =
          lorentzPair x y
        rw [c179_translated_comparison_at_actual_deck]
        simpa only [Subgroup.coe_mul, mul_assoc] using hPrev (g * b) x y
      intro x y
      have hS := c179_original_comparison_lorentz_on_conjugate_diagonal
        Λ V hV q r hr hg s x y
      change lorentzPair
        ((c179TranslatedComparison T w.prod (b : PGL(2, ℝ))
          (actualDeckMatrix (q * c179NativeDiagonalLabel s * q⁻¹))).mulVec x)
        ((c179TranslatedComparison T w.prod (b : PGL(2, ℝ))
          (actualDeckMatrix (q * c179NativeDiagonalLabel s * q⁻¹))).mulVec y) =
        lorentzPair x y at hS
      simpa only [c179_translated_comparison_at_actual_deck] using hS

theorem c179_original_matched_same_T_actual_expanding_diagonal_words
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    (u v u' v₀ : ℍ) {D : ℝ} (hΛ : DiamLe Λ D) (h0 : 0 ≤ D)
    (t : Λ) (T : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (hMatch : ∀ g ∈ wordBall (alphabet Λ v₀ D) 85,
      ∃ a : Γ, dist u' ((g * t) • v₀) = dist u (a • v) ∧
        T (actualDeckMatrix (g : PGL(2, ℝ))) = actualDeckMatrix (a : PGL(2, ℝ))) :
    ∃ (g : Λ) (q : PGL(2, ℝ)) (r : ℝˣ), 1 < (r : ℝ) ∧
      (g : PGL(2, ℝ)) = q * c179NativeDiagonalLabel r * q⁻¹ ∧
      ∀ (w : List PGL(2, ℝ)),
        (∀ a ∈ w, a ∈ Λ ∨ ∃ s : ℝˣ, a = q * c179NativeDiagonalLabel s * q⁻¹) →
        c179ComparedLorentz T w.prod := by
  obtain ⟨g, q, r, hr, hLabel⟩ := c179_original_guest_has_actual_conjugate_diagonal Λ hΛ h0
  have hMem : q * c179NativeDiagonalLabel r * q⁻¹ ∈ Λ := hLabel ▸ g.property
  have hGuest (a : Λ) : c179ComparedLorentz T (a : PGL(2, ℝ)) :=
    c179_original_matched_comparison_lorentz_all_guest Γ Λ u v u' v₀ hΛ h0 t T hMatch a
  refine ⟨g, q, r, hr, hLabel, ?_⟩
  intro w hw
  have hh := c179_original_comparison_lorentz_diagonal_words Λ T hGuest q r hr hMem w hw 1
  simpa only [Subgroup.coe_one, mul_one] using hh

end
end C179Cover
