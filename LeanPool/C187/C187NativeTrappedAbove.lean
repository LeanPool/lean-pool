/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187ClosedFormExports
public import LeanPool.C187.C187NativeMassAbove
public import LeanPool.C187.C187ShiftedWeakResolvent
public import LeanPool.C187.C187UniformPhysicalShift
public import Mathlib.Tactic

/-! The exact compact physical weak inverse at all sufficiently large shifts. -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}

local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "L2" => ConfigurationL2 N M
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "Bilin" => G →L[ℝ] G →L[ℝ] ℝ

theorem oscillatorHilbertState_opNorm_le_one : ‖J‖ ≤ (1 : ℝ) := by
  refine (J).opNorm_le_bound zero_le_one fun x => ?_
  change ‖x.val.fst‖ ≤ (1 : ℝ) * ‖x‖
  rw [one_mul]
  exact WithLp.norm_fst_le _ x.val

/-- The ambient inverse of a quarter-coercive graph with a contractive state map
has norm at most four. -/
theorem quarter_graph_ambient_norm_le_four {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {B : E →L[ℝ] E →L[ℝ] ℝ}
    (j : E →L[ℝ] H) (hJ : ‖j‖ ≤ 1) (S : H →L[ℝ] E)
    (hB : ∀ z, (1 / 4 : ℝ) * ‖z‖ * ‖z‖ ≤ B z z)
    (hS : ∀ f y, B (S f) y = ⟪f, j y⟫_ℝ) : ‖j.comp S‖ ≤ (4 : ℝ) := by
  have hs : ‖j‖ ^ 2 ≤ (1 : ℝ) ^ 2 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hJ
  calc
    _ ≤ ‖j‖ ^ 2 / (1 / 4 : ℝ) := weakGraph_resolvent_norm_le (by norm_num) hB j S hS
    _ ≤ (1 : ℝ) ^ 2 / (1 / 4 : ℝ) := div_le_div_of_nonneg_right hs (by norm_num)
    _ = 4 := by norm_num

private noncomputable def fullGraphPair (g : ℝ) (w : KatoPlane → ℝ) (s : ℝ)
    (x y : G) : ℝ := physicalForm ωx ωy g w (J x) (J y) + s * ⟪J x, J y⟫_ℝ

private theorem fullGraphPair_add_mass (g : ℝ) (w : KatoPlane → ℝ) (s q : ℝ) (x y : G) :
    fullGraphPair g w s x y + q * ⟪J x, J y⟫_ℝ = fullGraphPair g w (s + q) x y := by
  unfold fullGraphPair
  ring

attribute [local irreducible] physicalForm oscillatorHilbertState in
/-- The exact native form has a base shift with an explicit quarter bound. -/
private theorem exists_fullGraphQuarterBase {w : KatoPlane → ℝ} (hw : Measurable w)
    (hrel : PhysicalRelativePairBound N M w) (g : ℝ) :
    ∃ s₀ > (0 : ℝ), ∃ B : Bilin,
      (∀ x y, B x y = physicalForm ωx ωy g w (J x) (J y) + s₀ * ⟪J x, J y⟫_ℝ) ∧
      (∀ x y, B x y = B y x) ∧
      (∀ x, (1 / 4 : ℝ) * ‖x‖ * ‖x‖ ≤ B x x) := by
  have hExists := exists_continuous_nativeShiftedForm (N := N) (M := M) hw hrel ωx ωy g
  rcases hExists with ⟨b, hb, A, _, hAread⟩
  have hEnergy := exists_uniform_physicalCoerciveShift (N := N) (M := M) hrel ωx ωy (abs_nonneg g)
  rcases hEnergy with ⟨c, _, hC⟩
  let s₀ := max b c
  let B := addGraphMass (E := G) (H := L2) A J (s₀ - b)
  have hBRead (x y : G) : B x y = fullGraphPair g w s₀ x y := by
    calc
      _ = A x y + (s₀ - b) * ⟪J x, J y⟫_ℝ := addGraphMass_apply A J (s₀ - b) x y
      _ = fullGraphPair g w b x y + (s₀ - b) * ⟪J x, J y⟫_ℝ :=
        congrArg (· + (s₀ - b) * ⟪J x, J y⟫_ℝ) (hAread x y)
      _ = _ := by rw [fullGraphPair_add_mass, show b + (s₀ - b) = s₀ by ring]
  refine ⟨s₀, hb.trans_le (le_max_left _ _), B, hBRead, ?_, ?_⟩
  · intro x y
    have hsxy : fullGraphPair g w s₀ x y = fullGraphPair g w s₀ y x :=
      congrArg₂ (fun a b : ℝ => a + s₀ * b)
        (symmetric_nativePhysicalForm ωx ωy g w (J x) (J y)) (real_inner_comm (J y) (J x))
    exact (hBRead x y).trans (hsxy.trans (hBRead y x).symm)
  · intro x
    have h := hC g le_rfl x
    have hm := mul_le_mul_of_nonneg_right (le_max_right b c : c ≤ s₀) (sq_nonneg ‖J x‖)
    calc
      _ = (1 / 4 : ℝ) * ‖x‖ ^ 2 := by ring
      _ ≤ shiftedPhysicalEnergy ωx ωy g w c (J x) := h
      _ ≤ fullGraphPair g w s₀ x x := by
        let p := physicalForm ωx ωy g w (J x) (J x)
        have hPair : fullGraphPair g w s₀ x x = p + s₀ * ‖J x‖ ^ 2 :=
          congrArg (fun r : ℝ => p + s₀ * r) (real_inner_self_eq_norm_sq (J x))
        exact (add_le_add_right hm p).trans_eq hPair.symm
      _ = _ := (hBRead x x).symm

attribute [local irreducible] physicalForm oscillatorHilbertState in
/-- Each sufficiently large shift admits the exact trapped weak inverse. -/
theorem exists_nativeTrappedInverse_above {w : KatoPlane → ℝ} (hw : Measurable w)
    (hrel : PhysicalRelativePairBound N M w) (g : ℝ) :
    ∃ s₀ > (0 : ℝ), ∀ s ≥ s₀, ∃ B : Bilin, ∃ S : L2 →L[ℝ] G,
      (∀ x y, B x y = physicalForm ωx ωy g w (J x) (J y) + s * ⟪J x, J y⟫_ℝ) ∧
      (∀ x y, B x y = B y x) ∧
      (∀ x, (1 / 4 : ℝ) * ‖x‖ * ‖x‖ ≤ B x x) ∧
      (∀ f y, B (S f) y = ⟪f, J y⟫_ℝ) := by
  have hBase := exists_fullGraphQuarterBase (N := N) (M := M) (ωx := ωx) (ωy := ωy) hw hrel g
  rcases hBase with ⟨s₀, hs₀, A, hAread, hAsym, hAlo⟩
  refine ⟨s₀, hs₀, fun s hs => ?_⟩
  have hNext := exists_native_cutoff_mass_inverse (N := N) (M := M) (ωx := ωx) (ωy := ωy)
    (B := A) hAlo hAsym (sub_nonneg.mpr hs)
  rcases hNext with ⟨B, S, hBMass, hBsym, hBlo, hS⟩
  refine ⟨B, S, ?_, hBsym, hBlo, hS⟩
  intro x y
  calc
    _ = A x y + (s - s₀) * ⟪J x, J y⟫_ℝ := hBMass x y
    _ = fullGraphPair g w s₀ x y + (s - s₀) * ⟪J x, J y⟫_ℝ :=
      congrArg (· + (s - s₀) * ⟪J x, J y⟫_ℝ) (hAread x y)
    _ = fullGraphPair g w s x y := by
      rw [fullGraphPair_add_mass, show s₀ + (s - s₀) = s by ring]

end C187.PassB
