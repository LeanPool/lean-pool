/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeWeightedLaurent
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellBernsteinMarkov
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weighted finite-cell sup/L² comparison for the original negative field -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory InnerProductSpace
open scoped ENNReal InnerProductSpace Pointwise
namespace C181Broader

/-- Normalized Haar measure on the unit circle for the negative-field torus energy. -/
local instance negativeEnergyHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance negativeEnergyHaarProbability : IsProbabilityMeasure (volume : Measure
  UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem eval_continuous {d : ℕ} (p : LaurentCoeffs d) :
    Continuous (fun x ↦ fixedCellLaurentAt x p) := by
  simp_rw [fixedCellLaurentAt_readback, Finsupp.sum]
  exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (UnitAddTorus.mFourier k).continuous

private theorem sup_nonneg {d : ℕ} (E : Set (UnitAddTorus (Fin d))) (p : LaurentCoeffs d) :
    0 ≤ fixedCellHardSup E p := by
  apply Real.sSup_nonneg
  rintro _ ⟨x, hx, rfl⟩
  exact norm_nonneg _

private theorem eval_norm_le_sup {d : ℕ} {E : Set (UnitAddTorus (Fin d))} (p : LaurentCoeffs d)
    {x : UnitAddTorus (Fin d)} (hx : x ∈ E) :
    ‖fixedCellLaurentAt x p‖ ≤ fixedCellHardSup E p :=
  le_csSup ((isCompact_univ.image (eval_continuous p).norm).bddAbove.mono (image_mono
    (subset_univ E)))
    ⟨x, hx, rfl⟩

private theorem eval_norm_sq_integrable {d : ℕ} (p : LaurentCoeffs d) :
    Integrable (fun x ↦ ‖fixedCellLaurentAt x p‖ ^ 2) :=
  ((eval_continuous p).norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Undiscounted exterior Haar energy of the actual Laurent polynomial. -/
def cor3CellEnergy {d : ℕ} (E : Set (UnitAddTorus (Fin d))) (p : LaurentCoeffs d) : ℝ :=
  ∫ x in E, ‖fixedCellLaurentAt x p‖ ^ 2

/-- The negative-field Haar energy from Appendix A.1. The complement of
the exterior receives the squared-amplitude penalty exp(−u*s*n). -/
def cor3NegativeCellEnergy {d : ℕ} (E : Set (UnitAddTorus (Fin d))) (s u : ℝ) (n : ℕ)
    (p : LaurentCoeffs d) : ℝ :=
  cor3CellEnergy E p + Real.exp (-(u * s * (n : ℝ))) * cor3CellEnergy Eᶜ p

private theorem cor3_energy_nonneg {d : ℕ} (E : Set (UnitAddTorus (Fin d))) (p : LaurentCoeffs d) :
    0 ≤ cor3CellEnergy E p := integral_nonneg fun _ ↦ sq_nonneg _

/-- The same weighted energy in affine Gram form: z times the full Haar
energy plus (1−z) times exterior Haar energy. This is the complement
Gram, not the determinant of the removed region. -/
theorem cor3_negative_cell_energy_affine {d n : ℕ} {E : Set (UnitAddTorus (Fin d))}
    (hE : MeasurableSet E) (s u : ℝ) (p : LaurentCoeffs d) :
    cor3NegativeCellEnergy E s u n p =
      Real.exp (-(u * s * (n : ℝ))) * cor3CellEnergy univ p +
        (1-Real.exp (-(u * s * (n : ℝ)))) * cor3CellEnergy E p := by
  have hs : cor3CellEnergy E p + cor3CellEnergy Eᶜ p = cor3CellEnergy univ p := by
    unfold cor3CellEnergy
    rw [setIntegral_univ]
    exact integral_add_compl hE (eval_norm_sq_integrable p)
  unfold cor3NegativeCellEnergy
  rw [← hs]
  ring

private theorem full_sup_sq_le_card_sq_energy {d : ℕ} (p : LaurentCoeffs d) :
    (fixedCellHardSup univ p)^2 ≤ (p.coeff.support.card : ℝ)^2 * cor3CellEnergy univ p := by
  let U := UnitAddTorus (Fin d)
  let v := fun i : LaurentModes d ↦ UnitAddTorus.mFourierLp (d := Fin d) 2 i
  let f := Finsupp.linearCombination ℂ v p.coeff
  have hv : Orthonormal ℂ v := UnitAddTorus.orthonormal_mFourier
  have hc (i : LaurentModes d) : ‖p.coeff i‖ ≤ ‖f‖ := by
    have hi := norm_inner_le_norm (𝕜 := ℂ) (v i) f
    rw [hv.inner_right_finsupp p.coeff i, hv.norm_eq_one, one_mul] at hi
    exact hi
  have hsup : fixedCellHardSup univ p ≤ (p.coeff.support.card : ℝ)*‖f‖ := by
    apply csSup_le (univ_nonempty.image _)
    rintro _ ⟨x, hx, rfl⟩
    change ‖fixedCellLaurentAt x p‖ ≤ _
    rw [fixedCellLaurentAt_readback, Finsupp.sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ i ∈ p.coeff.support, ‖p.coeff i * UnitAddTorus.mFourier i x‖ ≤
          ∑ _i ∈ p.coeff.support, ‖f‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul]
        have hm := (UnitAddTorus.mFourier i).norm_coe_le_norm x
        rw [UnitAddTorus.mFourier_norm] at hm
        simpa only [mul_one] using mul_le_mul (hc i) hm (norm_nonneg _) (norm_nonneg f)
      _ = _ := by simp [nsmul_eq_mul]
  have hae : ⇑f =ᵐ[(volume : Measure U)] fun x ↦ fixedCellLaurentAt x p := by
    refine (Lp.coeFn_linearCombination p.coeff v).trans ?_
    simp_rw [Finsupp.linearCombination_apply, Finsupp.sum]
    have hterm (i : LaurentModes d) :
        (p.coeff i • ⇑(v i)) =ᵐ[(volume : Measure U)]
          (fun z ↦ p.coeff i * UnitAddTorus.mFourier i z) := by
      filter_upwards [UnitAddTorus.coeFn_mFourierLp 2 i] with z hz
      change p.coeff i * v i z = _
      rw [hz]
    refine (eventuallyEq_sum fun i (_ : i ∈ p.coeff.support) ↦ hterm i).trans ?_
    apply Eventually.of_forall
    intro z
    rw [Finset.sum_apply]
    change (∑ i ∈ p.coeff.support, p.coeff i * UnitAddTorus.mFourier i z) =
      fixedCellLaurentAt z p
    rw [fixedCellLaurentAt_readback, Finsupp.sum]
  have he : ‖f‖^2 = cor3CellEnergy univ p := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
    simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
    change RCLike.re (∫ a : U, RCLike.ofReal (K := ℂ) (‖f a‖^2)) = _
    rw [integral_ofReal, RCLike.ofReal_re]
    unfold cor3CellEnergy
    rw [setIntegral_univ]
    exact integral_congr_ae (hae.mono fun _ h ↦ congrArg (fun z : ℂ ↦ ‖z‖^2) h)
  simpa only [mul_pow, he] using pow_le_pow_left₀ (sup_nonneg univ p) hsup 2

private theorem amplitude_sq (s u : ℝ) (n : ℕ) :
    (Real.exp (-(u * s * (n : ℝ)) / 2))^2 = Real.exp (-(u * s * (n : ℝ))) := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

/-- Exact weighted finite-cell energy bound by the square of the printed
weighted sup norm, with normalized Haar and no extraneous volume. -/
theorem cor3_negative_energy_le_sup_sq {d n : ℕ} {E : Set (UnitAddTorus (Fin d))}
    (hE : MeasurableSet E) (s u : ℝ) (p : LaurentCoeffs d) :
    cor3NegativeCellEnergy E s u n p ≤ (cor3NegativeWeightedSup E s u n p)^2 := by
  let a := Real.exp (-(u * s * (n : ℝ)) / 2)
  let z := Real.exp (-(u * s * (n : ℝ)))
  let g := fun x ↦ ‖fixedCellLaurentAt x p‖^2
  let C := cor3NegativeWeightedSup E s u n p
  have hs : a^2 = z := amplitude_sq s u n
  have hi : Integrable g := eval_norm_sq_integrable p
  have hW : ∀ x, E.indicator g x + Eᶜ.indicator (fun y ↦ z * g y) x ≤ C^2 := by
    intro x
    by_cases hx : x ∈ E
    · simp only [indicator_of_mem hx, indicator_of_notMem (show x ∉ Eᶜ from not_not_intro
      hx), add_zero]
      exact pow_le_pow_left₀ (norm_nonneg _) ((eval_norm_le_sup p hx).trans (le_max_left _ _)) _
    · simp only [indicator_of_notMem hx, indicator_of_mem (show x ∈ Eᶜ from hx), zero_add]
      rw [← hs, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        ((mul_le_mul_of_nonneg_left (eval_norm_le_sup p (mem_univ x)) (Real.exp_pos _).le).trans
          (le_max_right _ _)) 2
  have h := integral_mono ((hi.indicator hE).add ((hi.const_mul z).indicator hE.compl))
    (integrable_const (C^2)) hW
  change (∫ x, E.indicator g x + Eᶜ.indicator (fun y ↦ z * g y) x) ≤ ∫ _ : UnitAddTorus (Fin d),
    C^2 at h
  rw [integral_add (hi.indicator hE) ((hi.const_mul z).indicator hE.compl),
    integral_indicator hE, integral_indicator hE.compl, integral_const_mul, integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h
  exact h

/-- The original convex exterior gives a polynomial upper bound on the
same Eq. (23) norm squared in terms of the physical negative-field Haar
energy. The displayed factor tracks both the hard exterior Markov estimate
and full-torus coefficient support, uniformly in the nonnegative field. -/
theorem cor3_negative_sup_sq_le_energy {d n : ℕ} {L s u : ℝ} (hL : 0 < L)
    (hs : 0 ≤ s) (hu : 0 ≤ u)
    (H : Set (PhysicalSpace d)) (hH : Convex ℝ H)
    (hSmall : ∀ x ∈ H, ∀ i, |x.ofLp i| ≤ L / 8)
    (p : LaurentCoeffs d) (m : ℕ)
    (degreeBound : ∀ k ∈ p.coeff.support, ∀ i, (k i).natAbs ≤ m) :
    let E := (interior (fixedCellAngularWindow (inv_pos.mpr hL) H))ᶜ
    let K := max (max 0 ((2 * Real.pi * fixedCellTrigArcFactor m (Real.pi / 16))^d))
      ((p.coeff.support.card : ℝ)^2)
    (cor3NegativeWeightedSup E s u n p)^2 ≤ K * cor3NegativeCellEnergy E s u n p := by
  dsimp only
  let E := (interior (fixedCellAngularWindow (inv_pos.mpr hL) H))ᶜ
  let D := (2 * Real.pi * fixedCellTrigArcFactor m (Real.pi / 16))^d
  let K := max (max 0 D) ((p.coeff.support.card : ℝ)^2)
  let z := Real.exp (-(u * s * (n : ℝ)))
  let a := Real.exp (-(u * s * (n : ℝ)) / 2)
  let Q := cor3NegativeCellEnergy E s u n p
  have hz : 0 ≤ z := (Real.exp_pos _).le
  have hz₁ : z ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (mul_nonneg hu hs) (Nat.cast_nonneg n)))
  have hE : MeasurableSet E := isOpen_interior.measurableSet.compl
  have hQa : cor3CellEnergy E p ≤ Q :=
    le_add_of_nonneg_right (mul_nonneg hz (cor3_energy_nonneg _ _))
  have hQb : z * cor3CellEnergy univ p ≤ Q := by
    change z * cor3CellEnergy univ p ≤ cor3NegativeCellEnergy E s u n p
    rw [cor3_negative_cell_energy_affine hE]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hz₁) (cor3_energy_nonneg _ _))
  have hQ : 0 ≤ Q := (cor3_energy_nonneg _ _).trans hQa
  have hD : (fixedCellHardSup E p)^2 ≤ D * cor3CellEnergy E p :=
    fixedCell_hard_sup_sq_le_exterior_l2 hL H hH hSmall p m degreeBound
  have h₁ : (fixedCellHardSup E p)^2 ≤ K * Q := by
    have hK : 0 ≤ K := (sq_nonneg _).trans (le_max_right _ _)
    have hDK : D ≤ K := (le_max_right 0 D).trans (le_max_left _ _)
    exact hD.trans (mul_le_mul hDK hQa (cor3_energy_nonneg _ _) hK)
  have h₂ : (a * fixedCellHardSup univ p)^2 ≤ K * Q := by
    rw [mul_pow, show a^2=z from amplitude_sq s u n]
    calc
      _ ≤ z * ((p.coeff.support.card : ℝ)^2 * cor3CellEnergy univ p) :=
        mul_le_mul_of_nonneg_left (full_sup_sq_le_card_sq_energy p) hz
      _ = (p.coeff.support.card : ℝ)^2 * (z * cor3CellEnergy univ p) := by ring
      _ ≤ K * Q := mul_le_mul (le_max_right _ _) hQb
        (mul_nonneg hz (cor3_energy_nonneg _ _)) ((sq_nonneg _).trans (le_max_right _ _))
  change (max (fixedCellHardSup E p) (a * fixedCellHardSup univ p))^2 ≤ K * Q
  rcases le_total (fixedCellHardSup E p) (a * fixedCellHardSup univ p) with h | h
  · rw [max_eq_right h]
    exact h₂
  · rw [max_eq_left h]
    exact h₁

end C181Broader
