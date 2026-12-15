/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187OrderedTrapForms
public import LeanPool.C187.C187CutoffIntegralSplit
public import LeanPool.C187.C187PhysicalCutoffResidual

/-! Compare the exact two physical cutoff forms on their shared gradient graph. -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ}
local notation "Cfg" => Configuration N M
local notation "Graph" => oscillatorHilbertGraph N M 0 0
local notation "J" => oscillatorHilbertState N M 0 0

theorem physicalForm_zero_trap_graph (g : ℝ) (w : KatoPlane → ℝ) (x y : Graph) :
    physicalForm 0 0 g w (J x) (J y) =
      (1 / 2 : ℝ) * (∑ i : Fin (N + M) × Fin 2, ⟪weakGraphDerivative i x, weakGraphDerivative i
          y⟫_ℝ) +
        g * ∫ a, configurationPairWeight w a * J x a * J y a := by
  have hda (z : Graph) :
      HasWeakPartials (J z) (fun i => weakGraphDerivative i z) := z.property.1
  have hW (z : Graph) (i : Fin (N + M) × Fin 2) :
      formPartials (J z) i =ᵐ[volume] weakGraphDerivative i z :=
    formPartials_ae_eq (ae_eq_refl _) (hda z) (fun j => Lp.memLp (weakGraphDerivative j z)) i
  have hK (i : Fin (N + M) × Fin 2) :
      (∫ a, formPartials (J x) i a * formPartials (J y) i a) =
        ⟪weakGraphDerivative i x, weakGraphDerivative i y⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hW x i, hW y i] with a hxa hya
    exact (congrArg₂ (fun a b : ℝ => a * b) hxa hya).trans (Real.inner_apply _ _).symm
  exact (physicalForm_zero_trap_pairing g w (J x) (J y)).trans (congrArg (fun k : ℝ =>
    (1 / 2 : ℝ) * k + g * ∫ a, configurationPairWeight w a * J x a * J y a)
    (Finset.sum_congr rfl fun i _ => hK i))

attribute [local irreducible] physicalForm configurationPairWeight physicalPairCutoffResidual in
/-- Their exact discrepancy is the literal discarded signed pair tail. -/
theorem physical_clipped_fullPair_minus_jointCutoff {w : KatoPlane → ℝ}
    (hw : Measurable w) (hrel : PhysicalRelativePairBound N M w) (ωx ωy g s : ℝ)
    (n : ℕ) (x y : Graph) :
    (physicalForm 0 0 g w (J x) (J y) +
      (∫ a : Cfg, min (oscillatorWeight ωx ωy a) n * J x a * J y a) + s * ⟪J x, J y⟫_ℝ) -
      ((1 / 2 : ℝ) * (∑ i : Fin (N + M) × Fin 2,
        ⟪weakGraphDerivative i x, weakGraphDerivative i y⟫_ℝ) +
        (∫ a : Cfg, signedTrapPairCutoff (oscillatorWeight ωx ωy)
          (configurationPairWeight w) g n a * J x a * J y a) + s * ⟪J x, J y⟫_ℝ) =
        g * physicalPairCutoffResidual w n (J x) (J y) := by
  let U := oscillatorWeight (N := N) (M := M) ωx ωy
  let V := configurationPairWeight (N := N) (M := M) w
  let p (a : Cfg) := J x a * J y a
  have hp : Integrable p := (Lp.memLp (J x)).integrable_mul (Lp.memLp (J y))
  have hV : Measurable V := measurable_configurationPairWeight hw
  have hwp : Integrable (fun a => V a * p a) := by
    have hx := (oscillatorHilbertState_mem_formDomain hrel x).2.2.1
    have hy := (oscillatorHilbertState_mem_formDomain hrel y).2.2.1
    exact (WeightFinite.integrable_mul hx hy hV.aemeasurable (Lp.memLp (J x)) (Lp.memLp
        (J y))).congr
      (ae_of_all _ fun a : Cfg => mul_assoc (V a) (J x a) (J y a))
  have hSplit := trap_pair_cutoff_integral_split (U := U) (V := V) (f := p)
    (continuous_oscillatorWeight ωx ωy).measurable hV (oscillatorWeight_nonneg ωx ωy)
    hp hwp g n
  have hSplit' : ((∫ a, min (U a) n * J x a * J y a) + g * (∫ a, V a * J x a * J y a)) -
      (∫ a, signedTrapPairCutoff U V g n a * J x a * J y a) =
      g * physicalPairCutoffResidual w n (J x) (J y) := by
    unfold physicalPairCutoffResidual
    simpa only [p, ← mul_assoc] using hSplit
  let K : ℝ := (1 / 2 : ℝ) * (∑ i : Fin (N + M) × Fin 2,
    ⟪weakGraphDerivative i x, weakGraphDerivative i y⟫_ℝ)
  let I : ℝ := ∫ a, V a * J x a * J y a
  let T : ℝ := ∫ a, min (U a) n * J x a * J y a
  let A : ℝ := ∫ a, signedTrapPairCutoff U V g n a * J x a * J y a
  let L : ℝ := s * ⟪J x, J y⟫_ℝ
  have hForm : physicalForm 0 0 g w (J x) (J y) = K + g * I := physicalForm_zero_trap_graph g w x y
  change (physicalForm 0 0 g w (J x) (J y) + T + L) - (K + A + L) = _
  have hEq : T + g * I - A = g * physicalPairCutoffResidual w n (J x) (J y) := hSplit'
  linarith only [hForm, hEq]

end C187.PassB
