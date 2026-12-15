/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187Eq11AxisEnvelope
public import LeanPool.C187.C187Eq11FreePairIntegrability
public import LeanPool.C187.C187HarmonicConfigurationKernel

/-! The full oscillator kernel is bounded by a product of centered free
Gaussian densities in the initial and terminal configurations. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace C187.PassB

variable {N M : ℕ}
local notation "X" => Configuration N M
local notation "I" => (Fin (N + M) × Fin 2)

noncomputable section

/-- The real-valued free configuration density centered at the origin. -/
def centerConfigurationDensity (s : ℝ) (x : X) : ℝ :=
  (configFreeDensity s 0 (labeledPositions x)).toReal

theorem centerConfigurationDensity_eq_product (s : ℝ) (x : X) :
    @centerConfigurationDensity N M s x = ∏ i : I, gaussianPDFReal 0 s.toNNReal (x i) := by
  unfold centerConfigurationDensity configFreeDensity
  have hNon : 0 ≤ ∏ i, planarFreeDensityReal ((0 : KatoConfiguration (N + M)) i)
      s.toNNReal (labeledPositions x i) := by
    apply Finset.prod_nonneg
    intro i _
    unfold planarFreeDensityReal
    exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
  rw [ENNReal.toReal_ofReal hNon, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl (fun i _ => by rw [Fin.prod_univ_two]; rfl)

theorem centerConfigurationDensity_nonneg (s : ℝ) (x : X) :
    0 ≤ @centerConfigurationDensity N M s x := ENNReal.toReal_nonneg

theorem continuous_configurationHarmonicMehler_left (ωx ωy t : ℝ) (y : X) :
    Continuous (fun x : X => @configurationHarmonicMehler N M ωx ωy t x y) := by
  change Continuous (fun x : X => ∏ i : I,
    harmonicMehlerAxis (hermiteAxisFrequency ωx ωy i.2) t (x i) (y i))
  apply continuous_finsetProd
  intro i _
  let F (z : ℝ) := harmonicMehlerAxis (hermiteAxisFrequency ωx ωy i.2) t z (y i)
  have hF : Continuous F := by unfold F harmonicMehlerAxis Mehler.axis Mehler.density; fun_prop
  exact hF.comp (PiLp.continuous_apply 2 _ i)

theorem continuous_configurationHarmonicMehler_right (ωx ωy t : ℝ) (x : X) :
    Continuous (fun y : X => @configurationHarmonicMehler N M ωx ωy t x y) := by
  change Continuous (fun y : X => ∏ i : I,
    harmonicMehlerAxis (hermiteAxisFrequency ωx ωy i.2) t (x i) (y i))
  apply continuous_finsetProd
  intro i _
  let F (z : ℝ) := harmonicMehlerAxis (hermiteAxisFrequency ωx ωy i.2) t (x i) z
  have hF : Continuous F := by unfold F harmonicMehlerAxis Mehler.axis Mehler.density; fun_prop
  exact hF.comp (PiLp.continuous_apply 2 _ i)

theorem configurationHarmonicMehler_nonneg (ωx ωy t : ℝ) (x y : X) :
    0 ≤ @configurationHarmonicMehler N M ωx ωy t x y :=
  Finset.prod_nonneg fun _ _ => harmonicMehlerAxis_nonneg _ _ _ _

theorem configurationHarmonicMehler_centerDensity_bound {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) :
    ∃ S C : ℝ, 0 < S ∧ 0 ≤ C ∧
      ∀ x y : X, @configurationHarmonicMehler N M ωx ωy t x y ≤
        C * (@centerConfigurationDensity N M S x * @centerConfigurationDensity N M S y) := by
  let k := min (harmonicAxisDecay ωx t) (harmonicAxisDecay ωy t)
  let S := (2 * k)⁻¹
  have hk : 0 < k := lt_min (harmonicAxisDecay_pos hx ht) (harmonicAxisDecay_pos hy ht)
  have hS : 0 < S := by dsimp [S]; positivity
  have hω (j : Fin 2) : 0 < hermiteAxisFrequency ωx ωy j := by
    unfold hermiteAxisFrequency
    split_ifs <;> assumption
  have hkle (j : Fin 2) : k ≤ harmonicAxisDecay (hermiteAxisFrequency ωx ωy j) t := by
    unfold hermiteAxisFrequency
    split_ifs
    · exact min_le_left _ _
    · exact min_le_right _ _
  choose C hC hbound using fun j => harmonicMehlerAxis_le_centerGaussian (hω j) ht hk (hkle j)
  refine ⟨S, ∏ i : I, C i.2, hS, Finset.prod_nonneg (fun i _ => hC i.2), fun x y => ?_⟩
  calc
    _ ≤ ∏ i : I, C i.2 *
        (gaussianPDFReal 0 S.toNNReal (x i) * gaussianPDFReal 0 S.toNNReal (y i)) :=
      Finset.prod_le_prod₀ (fun _ _ => harmonicMehlerAxis_nonneg _ _ _ _) (fun i _ => hbound
          i.2 _ _)
    _ = _ := by
      simp only [Finset.prod_mul_distrib, centerConfigurationDensity_eq_product]

end

end C187.PassB
