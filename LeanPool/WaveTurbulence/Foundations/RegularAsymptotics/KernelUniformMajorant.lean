/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module
public import LeanPool.WaveTurbulence.Foundations.RegularAsymptotics.KernelInputInjectivity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
/-! A summable majorant independent of all upper time bounds and the lower lone-leaf time. -/
@[expose] public section
namespace WaveTurbulence.LGSpine
open MeasureTheory Finset Set

/-- The product of input bounds over the leaves of the forest. -/
noncomputable def inputLeafMajorant {w d : ℕ} (L : ℝ) (F : ℕ → Mom d → ℝ)
    (LG : LayeredGarden w) (k₀ : Mom d) {nroot : Fin w → (Fin d → ℤ)} {nfl : Fin d → ℤ}
    (κ : GenDecoration LG.garden d nroot nfl) : ℝ :=
  ∏ ℓ ∈ inputLeaves LG.garden,
    |F (LG.layer ℓ.toNode) (cosetDecoration LG.garden L k₀ κ.val ℓ.toNode)|

theorem summable_inputLeafMajorant {w d : ℕ} (L : ℝ) (F : ℕ → Mom d → ℝ)
    (LG : LayeredGarden w) (k₀ : Mom d) (nroot : Fin w → (Fin d → ℤ)) (nfl : Fin d → ℤ)
    (hlone : ∀ j, (Finset.univ.filter fun ℓ : GLeaf LG.garden.tree =>
      ℓ.val.1 = j ∧ LG.garden.IsLone ℓ).card ≤ 1)
    (hF : ∀ ℓ ∈ inputLeaves LG.garden,
      Summable fun n : Fin d → ℤ => |F (LG.layer ℓ.toNode) (k₀ + latticePoint L n)|) :
    Summable (inputLeafMajorant L F LG k₀ (nroot := nroot) (nfl := nfl)) := by
  classical
  let ι := {ℓ : GLeaf LG.garden.tree // ℓ ∈ inputLeaves LG.garden}
  let f : ι → (Fin d → ℤ) → ℝ := fun ℓ n => |F (LG.layer ℓ.val.toNode) (k₀ + latticePoint L n)|
  have hf : Summable (fun z : ι → (Fin d → ℤ) => ∏ ℓ, f ℓ (z ℓ)) :=
    summable_pi_prod f (fun _ _ => abs_nonneg _) (fun ℓ => hF ℓ.val ℓ.property)
  have h := hf.comp_injective (genDecoration_input_injective LG nroot nfl hlone)
  refine h.congr fun κ => ?_
  unfold inputLeafMajorant
  rw [← Finset.prod_coe_sort]
  rfl

/-- Each free time lies in an interval of length one, so its full containing box has volume one. -/
theorem norm_phaseIntegral_le_one {w d : ℕ} (L γ δ : ℝ) (LG : LayeredGarden w)
    (up : GBranch LG.garden.tree → ℝ) (s : ℝ) (k : GNode LG.garden.tree → Mom d) :
    ‖phaseIntegral L γ δ LG.garden (kDomain LG up s) s k‖ ≤ 1 := by
  have h := norm_phaseIntegral_le L γ δ LG up s k
  have hvol : (volume : Measure (LG.garden.FreeBranch → ℝ))
      (Set.pi Set.univ fun b => Icc (LG.layer b.val.toNode : ℝ) (LG.layer b.val.toNode + 1)) =
          1 := by
    rw [volume_pi_pi]
    simp only [Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one, prod_const_one]
  simpa only [Measure.real, hvol, ENNReal.toReal_one] using h

/-- The majorant is uniform over the whole upper/lower time parameter space. -/
theorem norm_kernel_summand_le_inputLeafMajorant {w d : ℕ} (L γ δ : ℝ)
    (F : ℕ → Mom d → ℝ) (LG : LayeredGarden w) (up : GBranch LG.garden.tree → ℝ)
    (s : ℝ) (k₀ : Mom d) {nroot : Fin w → (Fin d → ℤ)} {nfl : Fin d → ℤ}
    (κ : GenDecoration LG.garden d nroot nfl) :
    ‖(epsDec LG.garden κ.val : ℂ) *
      phaseIntegral L γ δ LG.garden (kDomain LG up s) s (cosetDecoration LG.garden L k₀ κ.val) *
      ∏ ℓ ∈ inputLeaves LG.garden,
        (F (LG.layer ℓ.toNode) (cosetDecoration LG.garden L k₀ κ.val ℓ.toNode) : ℂ)‖ ≤
      inputLeafMajorant L F LG k₀ κ := by
  rw [norm_mul, norm_mul, norm_prod]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  have he := abs_epsDec_le_one LG.garden κ.val
  have hp := norm_phaseIntegral_le_one L γ δ LG up s (cosetDecoration LG.garden L k₀ κ.val)
  have hprod : 0 ≤ inputLeafMajorant L F LG k₀ κ := prod_nonneg fun _ _ => abs_nonneg _
  change |epsDec LG.garden κ.val| * ‖phaseIntegral L γ δ LG.garden (kDomain LG up s) s
    (cosetDecoration LG.garden L k₀ κ.val)‖ * inputLeafMajorant L F LG k₀ κ ≤ _
  have hmul : |epsDec LG.garden κ.val| * ‖phaseIntegral L γ δ LG.garden (kDomain LG up s) s
      (cosetDecoration LG.garden L k₀ κ.val)‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans (by simpa only [one_mul] using hp)
  exact (mul_le_mul_of_nonneg_right hmul hprod).trans_eq (one_mul _)

end WaveTurbulence.LGSpine
