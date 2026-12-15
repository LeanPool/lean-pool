/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalWeakResolvent
public import LeanPool.C187.C187ReducedAntiDual
import all LeanPool.C187.C187PhysicalWeakResolvent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The weak ground-complement inverse on the actual oscillator form graph.
The forcing lies in the real form dual. -/

@[expose] public section

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

namespace C187.PassB


private noncomputable def pullbackMass {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (J : X →L[ℝ] H) :
    X →L[ℝ] X →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp J J

private theorem exists_reducedInverse_of_shiftedData {X H : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : X →L[ℝ] H) (q : X → X → ℝ) (hSym : ∀ x y, q x y = q y x)
    (shift E gap : ℝ) (hgap : 0 < gap) (B : X →L[ℝ] X →L[ℝ] ℝ)
    (hBco : IsCoercive B) (hB : ∀ x y, B x y = q x y + shift * ⟪J x, J y⟫_ℝ)
    (base : X) (hNorm : ‖J base‖ = 1)
    (hWeak : ∀ y, q base y = E * ⟪J base, J y⟫_ℝ)
    (hGapForm : ∀ x, ⟪J base, J x⟫_ℝ = 0 → (E + gap) * ‖J x‖ ^ 2 ≤ q x x) :
    ∃ K : StrongDual ℝ X →L[ℝ] X, ∀ f,
      ⟪J base, J (K f)⟫_ℝ = 0 ∧
      (∀ y : X, q (K f) y - E * ⟪J (K f), J y⟫_ℝ = f y - f base * ⟪J base, J y⟫_ℝ) ∧
      ∀ x : X, ⟪J base, J x⟫_ℝ = 0 →
        (∀ y : X, q x y - E * ⟪J x, J y⟫_ℝ = f y - f base * ⟪J base, J y⟫_ℝ) → x = K f := by
  obtain ⟨c, hc, hco⟩ := hBco
  let mass := pullbackMass J
  let A := B - (shift + E) • mass
  let P : StrongDual ℝ X := (innerSL ℝ (J base)).comp J
  have hP (x : X) : P x = ⟪J base, J x⟫_ℝ := rfl
  have hMass (x y : X) : mass x y = ⟪J x, J y⟫_ℝ := rfl
  have hA (x y : X) : A x y = q x y - E * ⟪J x, J y⟫_ℝ := by
    change B x y - (shift + E) * mass x y = _
    rw [hB x y, hMass]
    ring
  have hAco : ∃ c' > (0 : ℝ), ∀ x, P x = 0 → c' * ‖x‖ ^ 2 ≤ A x x := by
    have hDen : 0 < 1 + |shift + E| / gap :=
      zero_lt_one.trans_le (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hgap.le))
    refine ⟨c / (1 + |shift + E| / gap), div_pos hc hDen, fun x hx ↦ ?_⟩
    have hgap' := hGapForm x ((hP x).symm.trans hx)
    have hgapA : gap * ‖J x‖ ^ 2 ≤ A x x := by
      rw [hA, real_inner_self_eq_norm_sq]
      rw [add_mul, add_comm (E * ‖J x‖ ^ 2) (gap * ‖J x‖ ^ 2)] at hgap'
      exact le_sub_iff_add_le.mpr hgap'
    have hcBx : c * ‖x‖ ^ 2 ≤ B x x := by
      simpa only [pow_two, mul_assoc] using hco x
    have hShifted : B x x = A x x + (shift + E) * ‖J x‖ ^ 2 := calc
      _ = A x x + (shift + E) * mass x x := by
        change B x x = B x x - (shift + E) * mass x x + (shift + E) * mass x x
        exact (sub_add_cancel _ _).symm
      _ = _ := congrArg (fun r : ℝ ↦ A x x + (shift + E) * r)
        ((hMass x x).trans (real_inner_self_eq_norm_sq (J x)))
    exact graph_coercivity_of_mass_gap hgap (sq_nonneg _) hgapA (hcBx.trans_eq hShifted)
  have hPbase : P base = 1 := by
    rw [hP, real_inner_self_eq_norm_sq, hNorm, one_pow]
  have hAkill (x : X) : A x base = 0 := by
    rw [hA, hSym x base, real_inner_comm (J base) (J x), hWeak, sub_self]
  obtain ⟨K, hK⟩ := exists_antiDualInverse_on_ker P A hAco base hPbase hAkill
  refine ⟨K, fun f ↦ ?_⟩
  obtain ⟨hOrth, hTest, hUnique⟩ := hK f
  refine ⟨(hP _).symm.trans hOrth, ?_, ?_⟩
  · intro y
    exact (hA _ y).symm.trans ((hTest y).trans (congrArg (fun r : ℝ ↦ f y - f base * r) (hP y)))
  · intro x hx he
    refine hUnique x ((hP x).trans hx) fun y ↦ ?_
    exact (hA x y).trans ((he y).trans (congrArg (fun r : ℝ ↦ f y - f base * r) (hP y).symm))

variable {N M : ℕ} {ωx ωy : ℝ}

local notation "FormGraph" => oscillatorHilbertGraph N M ωx ωy
local notation "State" => oscillatorHilbertState N M ωx ωy

/-- The ground-complement oscillator form has a bounded inverse on its real
form dual, with the exact rank-one dual correction for all physical graph tests. -/
theorem exists_physicalReducedFormInverse_of_bilinData
    {w : KatoPlane → ℝ} {E gap shift : ℝ} (hgap : 0 < gap)
    (B : FormGraph →L[ℝ] FormGraph →L[ℝ] ℝ) (hBco : IsCoercive B)
    (hB : ∀ x y : FormGraph, B x y =
      physicalForm ωx ωy 0 w (State x) (State y) + shift * ⟪State x, State y⟫_ℝ)
    (base : FormGraph) (hNorm : ‖State base‖ = 1)
    (hWeak : ∀ y : FormGraph, physicalForm ωx ωy 0 w (State base) (State y) = E * ⟪State base,
        State y⟫_ℝ)
    (hGapForm : ∀ x : FormGraph, ⟪State base, State x⟫_ℝ = 0 →
      (E + gap) * ‖State x‖ ^ 2 ≤ physicalForm ωx ωy 0 w (State x) (State x)) :
    ∃ K : StrongDual ℝ FormGraph →L[ℝ] FormGraph, ∀ f,
      ⟪State base, State (K f)⟫_ℝ = 0 ∧
      (∀ y : FormGraph,
        physicalForm ωx ωy 0 w (State (K f)) (State y) - E * ⟪State (K f), State y⟫_ℝ =
          f y - f base * ⟪State base, State y⟫_ℝ) ∧
      ∀ x : FormGraph, ⟪State base, State x⟫_ℝ = 0 →
        (∀ y : FormGraph, physicalForm ωx ωy 0 w (State x) (State y) - E * ⟪State x, State y⟫_ℝ =
          f y - f base * ⟪State base, State y⟫_ℝ) → x = K f := by
  let q (x y : FormGraph) : ℝ := physicalForm ωx ωy 0 w (State x) (State y)
  exact exists_reducedInverse_of_shiftedData State q
    (fun x y ↦ physicalForm_symmetric ωx ωy 0 w (State x) (State y))
    shift E gap hgap B hBco hB base hNorm hWeak hGapForm

/-- The literal pair-weight pairing used in the physical weak form. -/
noncomputable def physicalPairFormValue (w : KatoPlane → ℝ) (u v : ConfigurationL2 N M) : ℝ :=
  ∫ q : Configuration N M, configurationPairWeight w q * u q * v q

/-- Evaluating the difference of the two exact bounded physical forms at
a common shift gives the literal pair interaction. -/
theorem exists_physicalKatoPairForm_of_bilinData {w : KatoPlane → ℝ} {shift : ℝ}
    (B₀ B₁ : FormGraph →L[ℝ] FormGraph →L[ℝ] ℝ)
    (hB₀ : ∀ x y : FormGraph, B₀ x y =
      physicalForm ωx ωy 0 w (State x) (State y) + shift * ⟪State x, State y⟫_ℝ)
    (hB₁ : ∀ x y : FormGraph, B₁ x y =
      physicalForm ωx ωy 1 w (State x) (State y) + shift * ⟪State x, State y⟫_ℝ) :
    ∃ V : FormGraph →L[ℝ] FormGraph →L[ℝ] ℝ, ∀ x y,
      V x y = physicalPairFormValue w (State x) (State y) := by
  refine ⟨B₁ - B₀, fun x y ↦ ?_⟩
  change B₁ x y - B₀ x y = _
  let u : ConfigurationL2 N M := State x
  let v : ConfigurationL2 N M := State y
  calc
    _ = (physicalForm ωx ωy 1 w u v + shift * ⟪u, v⟫_ℝ) -
        (physicalForm ωx ωy 0 w u v + shift * ⟪u, v⟫_ℝ) :=
      congrArg₂ (fun a b : ℝ ↦ a - b) (hB₁ x y) (hB₀ x y)
    _ = _ := by
      change _ = physicalPairFormValue w u v
      unfold physicalPairFormValue physicalForm weightedSchrodingerForm
      ring

end C187.PassB

end
