/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.WordSpanStabilization
public import LeanPool.C179Clock.C179Cover.NativeDeckAction
public import LeanPool.C179Clock.C179Cover.ActualHostField

/-! Appendix E: Native Guest Word Span. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane Set Module A62U5.Deck C179Cover.CalibratedAcquisition
open scoped MatrixGroups UpperHalfPlane
noncomputable section

/-- The host-field linear span of guest deck matrices represented by words in the short
alphabet. -/
def nativeGuestWordSpan (Γ Λ : Subgroup PGL(2, ℝ)) (v : ℍ) (D : ℝ) (n : ℕ) :
    Submodule (actualHostField Γ) CoverMatrix :=
  wordReachSpan (actualHostField Γ) (alphabet Λ v D)
    (fun g : Λ => actualDeckMatrix (g : PGL(2, ℝ))) n

/-- Use the inherited module structure without unfolding the word span during synthesis. -/
scoped instance (priority := high) nativeGuestWordSpanModule
    (Γ Λ : Subgroup PGL(2, ℝ)) (v : ℍ) (D : ℝ) (n : ℕ) :
    Module (actualHostField Γ) (nativeGuestWordSpan Γ Λ v D n) :=
  Submodule.module (nativeGuestWordSpan Γ Λ v D n)

theorem native_guest_depth81_eq_full (Γ Λ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Λ ℍ] (v : ℍ) {D : ℝ}
    (hD : DiamLe Λ D) (h0 : 0 ≤ D)
    [FiniteDimensional (actualHostField Γ) (nativeGuestWordSpan Γ Λ v D 81)]
    (h81 : finrank (actualHostField Γ) (nativeGuestWordSpan Γ Λ v D 81) ≤ 81) :
    nativeGuestWordSpan Γ Λ v D 81 =
      Submodule.span (actualHostField Γ) (Set.range (fun g : Λ =>
        actualDeckMatrix (g : PGL(2, ℝ)))) := by
  obtain ⟨_, hSym, hGen⟩ := actual_short_alphabet Λ hD h0 v
  let R (a : Λ) : CoverMatrix →ₗ[actualHostField Γ] CoverMatrix :=
    { toFun := fun X => X * actualDeckMatrix (a : PGL(2, ℝ))
      map_add' := fun X Y => add_mul X Y _
      map_smul' := fun r X => Matrix.smul_mul r X _ }
  have hR (a g : Λ) : R a (actualDeckMatrix (g : PGL(2, ℝ))) =
      actualDeckMatrix ((g * a : Λ) : PGL(2, ℝ)) := by
    change actualDeckMatrix (g : PGL(2, ℝ)) * actualDeckMatrix (a : PGL(2, ℝ)) =
      actualDeckMatrix ((g * a : Λ) : PGL(2, ℝ))
    rw [Subgroup.coe_mul, actual_deck_mul]
  have hone : actualDeckMatrix ((1 : Λ) : PGL(2, ℝ)) ≠ 0 := by
    rw [Subgroup.coe_one, actual_deck_one]
    exact one_ne_zero
  let _ : FiniteDimensional (actualHostField Γ)
      (wordReachSpan (actualHostField Γ) (alphabet Λ v D)
        (fun g : Λ => actualDeckMatrix (g : PGL(2, ℝ))) 81) :=
    inferInstanceAs (FiniteDimensional (actualHostField Γ) (nativeGuestWordSpan Γ Λ v D 81))
  exact word_span_eq_all_from_rank_cap (actualHostField Γ) (alphabet Λ v D)
    (fun g : Λ => actualDeckMatrix (g : PGL(2, ℝ))) R hR hSym hGen
    (d := 81) (r := 81) hone h81 (by decide)

end
end C179Cover
