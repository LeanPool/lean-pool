/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187HarmonicMehlerAxis
public import LeanPool.C187.C187MehlerSectorKernelModes
public import LeanPool.C187.C187KernelSchurOperator

/-! Bounded kernel action on the concrete oscillator configuration space. -/

@[expose] public section

open MeasureTheory Real
open scoped ENNReal InnerProductSpace

namespace C187.PassB

variable {N M : ℕ}
local notation "X" => Configuration N M
local notation "State" => ConfigurationL2 N M
local notation "I" => (Fin (N + M) × Fin 2)

noncomputable section

/-- The all-coordinate harmonic kernel in the native oscillator order. -/
def configurationHarmonicMehler (ωx ωy t : ℝ) (x y : X) : ℝ :=
  configurationAxisProductKernel ωx ωy (fun ω => harmonicMehlerAxis ω t) x y

private theorem harmonicAxis_kernel_nonnegative (ω t x y : ℝ) : 0 ≤ harmonicMehlerAxis ω t x y := by
  unfold harmonicMehlerAxis Mehler.axis Mehler.density
  positivity

private theorem harmonicAxis_kernel_continuous (ω t : ℝ) :
    Continuous (fun z : ℝ × ℝ => harmonicMehlerAxis ω t z.1 z.2) := by
  unfold harmonicMehlerAxis Mehler.axis Mehler.density
  fun_prop

/-- Scalar symmetry and row mass bounds provide the bounded operator with the exact
all-coordinate kernel pairing. The construction uses the native Lebesgue measure. -/
theorem exists_configurationHarmonicMehler_operator (ωx ωy t : ℝ) {c : ℝ}
    (hSymm : ∀ (axis : Fin 2) x y,
      harmonicMehlerAxis (hermiteAxisFrequency ωx ωy axis) t x y =
        harmonicMehlerAxis (hermiteAxisFrequency ωx ωy axis) t y x)
    (hMass : ∀ (axis : Fin 2) x,
      Integrable (harmonicMehlerAxis (hermiteAxisFrequency ωx ωy axis) t x) ∧
        (∫ y, harmonicMehlerAxis (hermiteAxisFrequency ωx ωy axis) t x y) ≤ c) :
    ∃ S : State →L[ℝ] State, ∀ f g : State, ⟪S f, g⟫_ℝ =
      ∫ x : X, (∫ y : X, configurationHarmonicMehler ωx ωy t x y * f y) * g x := by
  let K (x y : X) := configurationHarmonicMehler ωx ωy t x y
  let G (z : X × X) := ENNReal.ofReal (K z.1 z.2)
  have hNonneg (x y : X) : 0 ≤ K x y := by
    change 0 ≤ ∏ i : I, harmonicMehlerAxis (hermiteAxisFrequency ωx ωy i.2) t (x i) (y i)
    exact Finset.prod_nonneg fun i _ => harmonicAxis_kernel_nonnegative _ _ _ _
  have hCont : Continuous (fun z : X × X => K z.1 z.2) := by
    change Continuous (fun z : X × X => ∏ i : I,
      harmonicMehlerAxis (hermiteAxisFrequency ωx ωy i.2) t (z.1 i) (z.2 i))
    apply continuous_finsetProd
    intro i _
    have hpi : Continuous (fun x : X => x i) := PiLp.continuous_apply 2 _ i
    have hcoord : Continuous (fun z : X × X => (z.1 i, z.2 i)) :=
      (hpi.comp (continuous_fst : Continuous (Prod.fst : X × X → X))).prodMk
        (hpi.comp (continuous_snd : Continuous (Prod.snd : X × X → X)))
    let F (z : ℝ × ℝ) := harmonicMehlerAxis (hermiteAxisFrequency ωx ωy i.2) t z.1 z.2
    change Continuous (F ∘ fun z : X × X => (z.1 i, z.2 i))
    have hF : Continuous F := harmonicAxis_kernel_continuous (hermiteAxisFrequency ωx ωy i.2) t
    exact hF.comp hcoord
  have hMeas : Measurable G := ENNReal.continuous_ofReal.measurable.comp hCont.measurable
  have hGsymm (x y : X) : G (x, y) = G (y, x) := by
    apply congrArg ENNReal.ofReal
    exact Finset.prod_congr rfl fun i _ => hSymm i.2 (x i) (y i)
  have hRows (x : X) : (∫⁻ y : X, G (x, y)) ≤ ENNReal.ofReal (∏ _i : I, c) := by
    let f (i : I) := harmonicMehlerAxis (hermiteAxisFrequency ωx ωy i.2) t (x i)
    have hInt : Integrable (K x) := C187.integrable_coordinateProduct_of_integrable (f := f)
      (fun i => (hMass i.2 (x i)).1)
    have hReal : (∫ y : X, K x y) ≤ ∏ _i : I, c := by
      change (∫ y : X, C187.coordinateProduct f y) ≤ _
      rw [C187.integral_coordinateProduct]
      exact Finset.prod_le_prod₀ (f := fun i : I => ∫ y, f i y) (g := fun _ => c)
        (fun i _ => integral_nonneg fun y => harmonicAxis_kernel_nonnegative _ _ _ _)
        (fun i _ => (hMass i.2 (x i)).2)
    change (∫⁻ y, ENNReal.ofReal (K x y)) ≤ _
    exact (ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all volume (hNonneg x))).symm.trans_le
      (ENNReal.ofReal_le_ofReal hReal)
  obtain ⟨S, _, hPair⟩ := C187.exists_realL2_symmetric_kernel_operator hMeas
    (fun _ => ENNReal.ofReal_ne_top) hGsymm ENNReal.ofReal_ne_top hRows
  refine ⟨S, fun f g => (hPair f g).2.trans ?_⟩
  refine integral_congr_ae (ae_of_all volume fun x => ?_)
  apply congrArg (· * g x)
  apply integral_congr_ae
  refine ae_of_all volume fun y => ?_
  change (ENNReal.ofReal (K x y)).toReal * f y = K x y * f y
  rw [ENNReal.toReal_ofReal (hNonneg x y)]

end

end C187.PassB
