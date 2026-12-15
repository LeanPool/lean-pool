/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187HilbertFormGraph

/-! The bounded multiplication pairing on the exact real weak-gradient graph. -/

@[expose] public section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ}

local notation "X" => Configuration N M
local notation "Graph" => oscillatorHilbertGraph N M 0 0
local notation "J" => oscillatorHilbertState N M 0 0

theorem integrable_boundedLpMultiplier {W : X → ℝ} {C : ℝ}
    (hW : Measurable W) (hC : ∀ x, ‖W x‖ ≤ C) (z y : ConfigurationL2 N M) :
    Integrable (fun x => W x * z x * y x) := by
  have h : Integrable (fun x => z x * y x) := (Lp.memLp z).integrable_mul (Lp.memLp y)
  have h' := h.mul_bdd (c := C) hW.aestronglyMeasurable (ae_of_all _ hC)
  exact h'.congr (ae_of_all _ fun x => by
    change (z x * y x) * W x = W x * z x * y x
    ring)

private theorem compatible_bounded_graphMultiplier_symm {W : X → ℝ} (z y : Graph) :
    (∫ x, W x * J z x * J y x) = ∫ x, W x * J y x * J z x := by
  apply integral_congr_ae
  exact ae_of_all _ fun x => by ring

/-- The real L² bilinear form of multiplication by a bounded measurable potential. -/
noncomputable def boundedLpPotentialBilin {W : X → ℝ} {C : ℝ}
    (hW : Measurable W) (hC : ∀ x, ‖W x‖ ≤ C) :
    LinearMap.BilinForm ℝ (ConfigurationL2 N M) := by
  let P (z y : ConfigurationL2 N M) : ℝ := ∫ x, W x * z x * y x
  have hInt := integrable_boundedLpMultiplier hW hC
  have hSym (z y : ConfigurationL2 N M) : P z y = P y z := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp [P]; ring
  have hAdd (z y v : ConfigurationL2 N M) : P (z + y) v = P z v + P y v := by
    unfold P
    calc
      _ = ∫ x, W x * z x * v x + W x * y x * v x := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add z y] with x hx
        rw [show (z + y) x = z x + y x from hx]
        ring
      _ = _ := integral_add (hInt z v) (hInt y v)
  have hSmul (a : ℝ) (z v : ConfigurationL2 N M) : P (a • z) v = a • P z v := by
    change (∫ x, W x * (a • z) x * v x) = a * ∫ x, W x * z x * v x
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul a z] with x hx
    change W x * (a • z) x * v x = a * (W x * z x * v x)
    rw [show (a • z) x = a * z x from hx]
    ring
  exact LinearMap.mk₂ ℝ P hAdd hSmul
    (fun z y v => by rw [hSym z (y + v), hAdd, hSym y z, hSym v z])
    (fun a z y => by rw [hSym z (a • y), hSmul, hSym y z])

/-- The bounded real multiplier pairing on the antisymmetric weak-gradient graph. -/
noncomputable def boundedGraphPotentialBilin {W : X → ℝ} {C : ℝ}
    (hW : Measurable W) (hC : ∀ x, ‖W x‖ ≤ C) : LinearMap.BilinForm ℝ Graph :=
  (boundedLpPotentialBilin hW hC).compl₁₂ (J).toLinearMap (J).toLinearMap

theorem boundedGraphPotentialBilin_apply {W : X → ℝ} {C : ℝ}
    (hW : Measurable W) (hC : ∀ x, ‖W x‖ ≤ C) (z y : Graph) :
    boundedGraphPotentialBilin hW hC z y = ∫ x, W x * J z x * J y x := rfl

theorem boundedGraphPotentialBilin_symm {W : X → ℝ} {C : ℝ}
    (hW : Measurable W) (hC : ∀ x, ‖W x‖ ≤ C) (z y : Graph) :
    boundedGraphPotentialBilin hW hC z y = boundedGraphPotentialBilin hW hC y z := by
  rw [boundedGraphPotentialBilin_apply, boundedGraphPotentialBilin_apply]
  exact compatible_bounded_graphMultiplier_symm z y

private theorem integral_lp_mul_self {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} (v : Lp ℝ 2 μ) : (∫ x, v x * v x ∂μ) = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [RCLike.inner_apply, RCLike.conj_to_real]

theorem boundedGraphPotentialBilin_diag_le {W : X → ℝ} {C : ℝ}
    (hW : Measurable W) (hC : ∀ x, ‖W x‖ ≤ C) (z : Graph) :
    boundedGraphPotentialBilin hW hC z z ≤ C * ‖J z‖ ^ 2 := by
  let u : ConfigurationL2 N M := J z
  change boundedGraphPotentialBilin hW hC z z ≤ C * ‖u‖ ^ 2
  have hB : boundedGraphPotentialBilin hW hC z z = ∫ x, W x * u x * u x :=
    boundedGraphPotentialBilin_apply hW hC z z
  rw [hB]
  have hi : Integrable (fun x => u x * u x) :=
    (Lp.memLp (u)).integrable_mul (Lp.memLp (u))
  calc
    _ ≤ ∫ x, C * (u x * u x) := by
      apply integral_mono (integrable_boundedLpMultiplier hW hC (u) (u)) (hi.const_mul C)
      intro x
      change W x * u x * u x ≤ C * (u x * u x)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC x))
      simpa only [pow_two] using sq_nonneg (u x)
    _ = C * ∫ x, u x * u x := integral_const_mul C _
    _ = _ := congrArg (fun t : ℝ ↦ C * t) (integral_lp_mul_self u)

end C187.PassB
