/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BoundedGraphPotential
public import LeanPool.C187.C187WeakGraphBilinear
public import LeanPool.C187.C187ClosedFormExports
public import LeanPool.C187.C187ShiftedWeakResolvent
public import Mathlib.Tactic

/-! A monotone clipped harmonic trap on the native zero-trap graph with the full signed pair
    term. -/

@[expose] public section

open Filter InnerProductSpace MeasureTheory
open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ}

local notation "Cfg" => Configuration N M
local notation "Graph" => oscillatorHilbertGraph N M 0 0
local notation "J" => oscillatorHilbertState N M 0 0

private noncomputable def clippedTrapWeight (ωx ωy : ℝ) (n : ℕ) (x : Cfg) : ℝ :=
  min (oscillatorWeight ωx ωy x) n

private theorem clippedTrapWeight_nonneg (ωx ωy : ℝ) (n : ℕ) (x : Cfg) :
    0 ≤ clippedTrapWeight ωx ωy n x :=
  le_min (oscillatorWeight_nonneg ωx ωy x) (Nat.cast_nonneg n)

private theorem measurable_clippedTrapWeight (ωx ωy : ℝ) (n : ℕ) :
    Measurable (clippedTrapWeight (N := N) (M := M) ωx ωy n) :=
  (continuous_oscillatorWeight ωx ωy).measurable.min measurable_const

private theorem norm_clippedTrapWeight_le (ωx ωy : ℝ) (n : ℕ) (x : Cfg) :
    ‖clippedTrapWeight ωx ωy n x‖ ≤ (n : ℝ) := by
  rw [Real.norm_of_nonneg (clippedTrapWeight_nonneg ωx ωy n x)]
  exact min_le_right _ _

private theorem integrable_clippedTrap_pair (ωx ωy : ℝ) (n : ℕ) (z y : Graph) :
    Integrable (fun x => clippedTrapWeight ωx ωy n x * J z x * J y x) := by
  have hprod : Integrable (fun x => J z x * J y x) :=
    (Lp.memLp (J z)).integrable_mul (Lp.memLp (J y))
  have hclip := measurable_clippedTrapWeight (N := N) (M := M) ωx ωy n
  exact (hprod.mul_bdd (c := (n : ℝ)) hclip.aestronglyMeasurable
    (ae_of_all _ (norm_clippedTrapWeight_le ωx ωy n))).congr
      (ae_of_all _ fun x => by ring)

/-- The zero-trap form keeps the complete signed pair integral with its original coefficient. -/
theorem physicalForm_zero_trap_pairing (g : ℝ) (w : KatoPlane → ℝ)
    (u v : ConfigurationL2 N M) :
    physicalForm 0 0 g w u v =
      (1 / 2 : ℝ) * (∑ i : Fin (N + M) × Fin 2,
        ∫ x, formPartials u i x * formPartials v i x) +
      g * (∫ x, configurationPairWeight w x * u x * v x) := by
  have hzero (x : Cfg) : oscillatorWeight 0 0 x = 0 := by
    simp [oscillatorWeight]
  simp [physicalForm, weightedSchrodingerForm, hzero]

/-- The exact signed pair term is held fixed as the clipped trap increases. One positive
coercivity constant works for every clipping index and every larger mass shift. -/
theorem exists_monotone_clippedTrap_exactPair_forms {w : KatoPlane → ℝ}
    (hw : Measurable w) (hrel : PhysicalRelativePairBound N M w) (ωx ωy g : ℝ) :
    ∃ s > (0 : ℝ), ∃ c > (0 : ℝ), ∀ shift ≥ s,
      ∃ B : ℕ → Graph →L[ℝ] Graph →L[ℝ] ℝ,
        (∀ n z y, B n z y = physicalForm 0 0 g w (J z) (J y) +
          (∫ x, (min (oscillatorWeight ωx ωy x) (n : ℝ)) * J z x * J y x) +
          shift * ⟪J z, J y⟫_ℝ) ∧
        (∀ n z y, B n z y = B n y z) ∧
        (∀ n z, c * ‖z‖ ^ 2 ≤ B n z z) ∧
        (∀ z, Monotone (fun n => B n z z)) := by
  have hBase := exists_continuous_nativeShiftedForm (N := N) (M := M) hw hrel 0 0 g
  rcases hBase with ⟨s, hs, A, hA, hAeq⟩
  obtain ⟨c, hc, hAlo⟩ := hA
  refine ⟨s, hs, c, hc, fun shift hsShift => ?_⟩
  let trapBilin (n : ℕ) : LinearMap.BilinForm ℝ Graph :=
    boundedGraphPotentialBilin (measurable_clippedTrapWeight ωx ωy n)
      (norm_clippedTrapWeight_le ωx ωy n)
  have hTrapRead (n : ℕ) (z y : Graph) : trapBilin n z y =
      ∫ x, clippedTrapWeight ωx ωy n x * J z x * J y x :=
    boundedGraphPotentialBilin_apply _ _ z y
  have hTrapSym (n : ℕ) (z y : Graph) : trapBilin n z y = trapBilin n y z :=
    boundedGraphPotentialBilin_symm _ _ z y
  have hTrapPos (n : ℕ) (z : Graph) : 0 ≤ trapBilin n z z := by
    rw [hTrapRead]
    apply integral_nonneg
    intro x
    change 0 ≤ clippedTrapWeight ωx ωy n x * J z x * J z x
    rw [mul_assoc]
    exact mul_nonneg (clippedTrapWeight_nonneg ωx ωy n x) (mul_self_nonneg _)
  have hTrapUpper (n : ℕ) (z : Graph) :
      trapBilin n z z ≤ (n : ℝ) * ‖z‖ ^ 2 := by
    have hProj : ‖J z‖ ≤ ‖z‖ := by
      change ‖z.val.fst‖ ≤ ‖z.val‖
      exact WithLp.norm_fst_le _ z.val
    have hNorm := (sq_le_sq₀ (norm_nonneg (J z)) (norm_nonneg z)).mpr hProj
    exact (boundedGraphPotentialBilin_diag_le (measurable_clippedTrapWeight ωx ωy n)
      (norm_clippedTrapWeight_le ωx ωy n) z).trans
      (mul_le_mul_of_nonneg_left hNorm (Nat.cast_nonneg n))
  let trapB (n : ℕ) : Graph →L[ℝ] Graph →L[ℝ] ℝ :=
    (trapBilin n).mkContinuous₂ (n : ℝ)
      (weakGraphBilin_bound_of_diag (trapBilin n) (hTrapSym n) (hTrapPos n) (hTrapUpper n))
  let B (n : ℕ) : Graph →L[ℝ] Graph →L[ℝ] ℝ :=
    addGraphMass (E := Graph) (H := ConfigurationL2 N M) (A + trapB n) J (shift - s)
  have hExpand (n : ℕ) (z y : Graph) : B n z y =
      A z y + trapBilin n z y + (shift - s) * ⟪J z, J y⟫_ℝ := by
    exact addGraphMass_apply (A + trapB n) J (shift - s) z y
  have hRead (n : ℕ) (z y : Graph) : B n z y = physicalForm 0 0 g w (J z) (J y) +
      (∫ x, (min (oscillatorWeight ωx ωy x) (n : ℝ)) * J z x * J y x) +
      shift * ⟪J z, J y⟫_ℝ := by
    let Q : ℝ := physicalForm 0 0 g w (J z) (J y)
    let L : ℝ := ∫ x : Cfg, (min (oscillatorWeight ωx ωy x) (n : ℝ)) * J z x * J y x
    let M : ℝ := ⟪J z, J y⟫_ℝ
    change B n z y = Q + L + shift * M
    have hA' : A z y = Q + s * M := hAeq z y
    have hT' : trapBilin n z y = L := hTrapRead n z y
    calc
      _ = A z y + trapBilin n z y + (shift - s) * M := hExpand n z y
      _ = Q + s * M + L + (shift - s) * M :=
        congrArg (fun u : ℝ => u + (shift - s) * M) (congrArg₂ (· + ·) hA' hT')
      _ = _ := by ring
  have hASym (z y : Graph) : A z y = A y z := by
    have hForm := symmetric_nativePhysicalForm 0 0 g w (J z) (J y)
    have hMass : s * ⟪J z, J y⟫_ℝ = s * ⟪J y, J z⟫_ℝ := congrArg (s * ·) (real_inner_comm _ _)
    exact (hAeq z y).trans ((congrArg₂ (· + ·) hForm hMass).trans (hAeq y z).symm)
  have hMono (z : Graph) : Monotone (fun n => trapBilin n z z) := by
    intro n m hnm
    have hI : (∫ x : Cfg, clippedTrapWeight ωx ωy n x * J z x * J z x) ≤
        ∫ x : Cfg, clippedTrapWeight ωx ωy m x * J z x * J z x := by
      apply integral_mono (integrable_clippedTrap_pair ωx ωy n z z)
        (integrable_clippedTrap_pair ωx ωy m z z)
      intro x
      change clippedTrapWeight ωx ωy n x * J z x * J z x ≤
        clippedTrapWeight ωx ωy m x * J z x * J z x
      simp only [mul_assoc]
      exact mul_le_mul_of_nonneg_right (min_le_min_left _ (Nat.cast_le.mpr hnm)) (mul_self_nonneg _)
    exact (hTrapRead n z z).le.trans (hI.trans_eq (hTrapRead m z z).symm)
  refine ⟨B, hRead, ?_, ?_, ?_⟩
  · intro n z y
    have hz := hExpand n z y
    have hy := hExpand n y z
    have hmass : (shift - s) * ⟪J z, J y⟫_ℝ = (shift - s) * ⟪J y, J z⟫_ℝ :=
      congrArg ((shift - s) * ·) (real_inner_comm _ _)
    exact hz.trans ((congrArg₂ (· + ·) (congrArg₂ (· + ·) (hASym z y) (hTrapSym n z y))
      hmass).trans hy.symm)
  · intro n z
    have hMass : 0 ≤ ⟪J z, J z⟫_ℝ := real_inner_self_nonneg
    have hTerms := add_nonneg (hTrapPos n z) (mul_nonneg (sub_nonneg.mpr hsShift) hMass)
    have hlo : c * ‖z‖ ^ 2 ≤ A z z := by simpa only [pow_two, mul_assoc] using hAlo z
    have he := hExpand n z z
    linarith only [he, hlo, hTerms]
  · intro z n m hnm
    have he := hExpand n z z
    have hf := hExpand m z z
    have hle : trapBilin n z z ≤ trapBilin m z z := hMono z hnm
    linarith only [he, hf, hle]

end C187.PassB
