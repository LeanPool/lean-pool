/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import LeanPool.MoebiusSymmetry.SphereGeometry

/-!
# Möbius maps preserving `{0, ∞}`

The Möbius maps that preserve the pair `{0, ∞}` are exactly the diagonal and antidiagonal
matrices, acting respectively by dilation and inversion.

Vendored from `carlok/curve-symmetry-lean` at `ad8d394`.
-/

@[expose] public section

namespace CurveSymmetry

open OnePoint

lemma mobius_zero_to_infinity_iff (g : MobiusMatrix) :
    g • ((0 : ℂ) : Sphere) = ∞ ↔ g 1 1 = 0 := by
  rw [mobius_finite_formula]
  simp

lemma mobius_infinity_to_zero_iff (g : MobiusMatrix) :
    g • (∞ : Sphere) = ((0 : ℂ) : Sphere) ↔ g 0 0 = 0 := by
  rw [mobius_infinity_formula]
  by_cases hc : g 1 0 = 0
  · have ha : g 0 0 ≠ 0 := by
      intro ha
      have hn := g.det_ne_zero
      simp [Matrix.det_fin_two, hc, ha] at hn
    simp [hc, ha]
  · simp [hc]

/-- The stabilizer of the unordered pair `0,∞` is exactly the diagonal and
antidiagonal matrices. Applying this lemma to our curve will require a proof
that an arbitrary curve equivalence preserves its singular pair. -/
theorem mobius_pair_matrix_iff (g : MobiusMatrix) :
    (fun p : Sphere => g • p) '' {((0 : ℂ) : Sphere), ∞} = {((0 : ℂ) : Sphere), ∞} ↔
      (g 0 1 = 0 ∧ g 1 0 = 0) ∨ (g 1 1 = 0 ∧ g 0 0 = 0) := by
  rw [Set.image_pair, Set.pair_eq_pair_iff, mobius_fixes_zero_iff,
    OnePoint.smul_infty_eq_self_iff, mobius_zero_to_infinity_iff, mobius_infinity_to_zero_iff]

/-- A conditional group-theoretic reduction, not the missing curve-completeness
theorem: pair preservation is explicit here and must later be derived. -/
theorem mobius_forms_of_preserves_pair (g : MobiusMatrix)
    (hpair : (fun p : Sphere => g • p) '' {((0 : ℂ) : Sphere), ∞} = {((0 : ℂ) : Sphere), ∞}) :
    ∃ c : ℂ, c ≠ 0 ∧ ((∀ p : Sphere, g • p = sphereDilation c p) ∨
      (∀ p : Sphere, g • p = sphereInversion c p)) := by
  rcases (mobius_pair_matrix_iff g).mp hpair with ⟨hb, hc⟩ | ⟨hd, ha⟩
  · obtain ⟨hn, he⟩ := mobius_diagonal_action g hb hc
    exact ⟨g 0 0 / g 1 1, hn, Or.inl he⟩
  · obtain ⟨hn, he⟩ := mobius_antidiagonal_action g ha hd
    exact ⟨g 0 1 / g 1 0, hn, Or.inr he⟩

end CurveSymmetry
