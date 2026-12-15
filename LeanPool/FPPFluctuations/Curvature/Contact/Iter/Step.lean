/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Contact.Iter.Scales
public import LeanPool.FPPFluctuations.Curvature.Contact.Defs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Contact.Rate.Witness
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Strict.Useful
import LeanPool.FPPFluctuations.Lattice.CorCount.Recurrence
import LeanPool.FPPFluctuations.Lattice.CorContact.Preliminary
import LeanPool.FPPFluctuations.Lattice.CorMain.Iteration

/-! The finite-supremum iteration of the planar contact recurrence (pl:745–755). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The contact-mass majorant in the ordered semiring of extended nonnegative reals. -/
noncomputable def contactIterW (a h : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (contactIterMajorant a 8 h)

private theorem contactIter_bound_dyadic_term {J : ℝ → ℝ≥0∞} {a h₀ C u : ℝ}
    {Q : ℝ≥0∞} (n : ℕ) (hC : 2 ≤ C) (hQ : 1 ≤ Q)
    (hbound : ∀ h ≥ h₀, J h ≤ Q * contactIterW a h)
    (hpoly : ∀ h ≥ h₀, (1 + h) ^ 3 ≤ contactIterMajorant a 8 h)
    (hr : h₀ ≤ (2 : ℝ) ^ n) (hu : 0 ≤ u)
    (hkernel : u * contactIterMajorant a 8 (C * (2 : ℝ) ^ n) ≤ ((2 : ℝ) ^ n)⁻¹) :
    ENNReal.ofReal u * (((2 : ℝ≥0∞) ^ n) ^ 3 + J (C * (2 : ℝ) ^ n)) ≤
      (2 * Q) * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  let r := (2 : ℝ) ^ n
  have hr₀ : 0 < r := by positivity
  have hCr : r ≤ C * r := le_mul_of_one_le_left hr₀.le (by linarith)
  have hcub : r ^ 3 ≤ contactIterMajorant a 8 (C * r) :=
    (pow_le_pow_left₀ hr₀.le (by linarith) 3).trans (hpoly _ (hr.trans hCr))
  have hpow : ENNReal.ofReal r = (2 : ℝ≥0∞) ^ n := by
    simp only [r, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  have hcub' : ((2 : ℝ≥0∞) ^ n) ^ 3 ≤ contactIterW a (C * r) := by
    rw [← hpow, ← ENNReal.ofReal_pow hr₀.le]
    exact ENNReal.ofReal_le_ofReal hcub
  have hQW : contactIterW a (C * r) ≤ Q * contactIterW a (C * r) := by
    simpa only [one_mul] using mul_le_mul' hQ (le_refl (contactIterW a (C * r)))
  calc
    _ ≤ ENNReal.ofReal u * (Q * contactIterW a (C * r) + Q * contactIterW a (C * r)) :=
      mul_le_mul' le_rfl (add_le_add (hcub'.trans hQW) (hbound _ (hr.trans hCr)))
    _ = (2 * Q) * ENNReal.ofReal (u * contactIterMajorant a 8 (C * r)) := by
      rw [← two_mul, mul_assoc (2 : ℝ≥0∞), contactIterW, ENNReal.ofReal_mul hu]
      ring
    _ ≤ _ := by
      rw [← hpow, ← ENNReal.ofReal_inv_of_pos hr₀]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hkernel)

private theorem contactIter_dyadic_budgets (Q : ℝ≥0∞) {j : ℕ} (hj : 16 ≤ (2 : ℝ) ^ j) :
    (2 * Q) * ((2 : ℝ≥0∞) ^ j)⁻¹ ≤ Q / 4 ∧
      (2 * Q) * ((2 : ℝ≥0∞) ^ j)⁻¹ * 2 ≤ Q / 4 := by
  have hj' : (16 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ j := by
    simpa only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      using ENNReal.ofReal_le_ofReal hj
  have hInv := ENNReal.inv_le_inv.mpr hj'
  have he : (2 : ℝ≥0∞) * 16⁻¹ * 2 = 4⁻¹ := by
    have he := congrArg ENNReal.ofReal (show (2 : ℝ) * 16⁻¹ * 2 = 4⁻¹ by norm_num)
    simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2 * 16⁻¹),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 16),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_ofNat] using he
  have ht : (2 * Q) * ((2 : ℝ≥0∞) ^ j)⁻¹ * 2 ≤ Q / 4 := by
    calc
      _ ≤ (2 * Q) * (16 : ℝ≥0∞)⁻¹ * 2 :=
        mul_le_mul' (mul_le_mul' le_rfl hInv) le_rfl
      _ = Q * (2 * (16 : ℝ≥0∞)⁻¹ * 2) := by ring
      _ = _ := by rw [he, div_eq_mul_inv]
  exact ⟨(le_mul_of_one_le_right' (by norm_num)).trans ht, ht⟩

private theorem contactIter_add_quarters (Q : ℝ≥0∞) : Q / 4 + Q / 4 = Q / 2 := by
  have he : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
    have he := congrArg ENNReal.ofReal (show (4 : ℝ)⁻¹ + 4⁻¹ = 2⁻¹ by norm_num)
    simpa only [ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 4⁻¹)
      (by norm_num : (0 : ℝ) ≤ 4⁻¹), ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat] using he
  rw [div_eq_mul_inv, ← mul_add, he, div_eq_mul_inv]

/-- The planar contact mass is bounded by twice the majorant above a uniform cutoff (pl:752–755). -/
theorem contactMass_le_two_majorant (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (K a : ℝ) (ha : 0 < a) (haK : a < K) (hR : RateFlat P μ K)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ h₀ : ℝ, 16 ≤ h₀ ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
        corOrderedOffers S T G H (corVertical μ k - κ) →
        (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
        ∀ h ≥ h₀, corContactMass P k N S T G H f h ≤ 2 * contactIterW a h := by
  obtain ⟨aMax, C, c, D, M, haMax, hC, hc, hD, hM, hrec⟩ :=
    corContactMass_le_recurrence_of_rate_witness F hU.exp_moment hU.assumptionW.2
      (exists_gap_of_useful F hU) P hP μ hμ κ hκ
  let ξ := min 1 a / (4 * D)
  have hD₀ : 0 < D := by linarith
  have hξ : 0 < ξ := div_pos (lt_min one_pos ha) (by positivity)
  have hξD : ξ * D = min 1 a / 4 := by
    dsimp [ξ]
    field_simp
  have hξ₁ : ξ * D ≤ 1 / 4 := by
    rw [hξD]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hξa : ξ * D ≤ a / 4 := by
    rw [hξD]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  obtain ⟨h₁, hw⟩ :=
    eventually_rate_witness_of_rateFlat F hU P hP μ hμ K a ha haK hR aMax M ξ haMax hM hξ
  obtain ⟨h₂, hnumerical⟩ := eventually_atTop.mp
    (contactIter_eventually_dyadic_bounds ha hξ hC hD hc (D₀ := 8) (by norm_num) hξ₁ hξa)
  obtain ⟨h₃, hpoly⟩ := eventually_atTop.mp
    (contactIter_eventually_poly_le (a := a) (D₀ := 8) (by norm_num))
  let h₀ := max 16 (max h₁ (max h₂ h₃))
  have hh₀ : 16 ≤ h₀ := le_max_left _ _
  have hh₁ : h₁ ≤ h₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hh₂ : h₂ ≤ h₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hh₃ : h₃ ≤ h₀ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hdom (h : ℝ) (hh : h₀ ≤ h) := hpoly h (hh₃.trans hh)
  refine ⟨h₀, hh₀, fun k N hk hN S T G H f hST hf => ?_⟩
  let J := corContactMass P k N S T G H f
  obtain ⟨B, hB, hpre⟩ := corContactMass_le_poly F hU.exp_moment hU.assumptionW.2
    P hP μ hμ κ hκ k N hk hN S T G H f hST hf
  have hproxy : ∃ B' : ℝ≥0∞, B' ≠ ⊤ ∧ ∀ h ≥ h₀, J h ≤ B' * contactIterW a h := by
    refine ⟨ENNReal.ofReal B, ENNReal.ofReal_ne_top, fun h hh => ?_⟩
    rw [contactIterW, ← ENNReal.ofReal_mul hB.le]
    exact (hpre h (by linarith)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hdom h hh) hB.le))
  refine cor_main_le_two_of_contract J (contactIterW a) h₀
    (fun _ _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
    (fun _ _ => ENNReal.ofReal_ne_top) hproxy ?_
  intro Q hQ hbound h hh
  let b := contactIterB a h
  let L := h ^ ξ
  let j := ⌈b * h / Real.log 2⌉₊
  let R := (2 : ℝ) ^ j
  obtain ⟨hb, hb₁, hL, hsize, hRsize, hfirst, htail⟩ := hnumerical h (hh₂.trans hh)
  have hr : h ≤ R := (htail R le_rfl).1
  have hcast : ((2 ^ j : ℕ) : ℝ) = R := by push_cast; rfl
  have hcast' : ((2 ^ j : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ j := by push_cast; rfl
  have hrec' := hrec k N hk hN S T G H f hST hf b L h j hb hb₁ hL hsize
    (by rw [hcast]; exact hRsize) (hw h (hh₁.trans hh) k hk)
  rw [hcast, hcast', add_assoc] at hrec'
  have hsecond := contactIter_bound_dyadic_term j hC hQ hbound hdom
    (hh.trans hr) (mul_nonneg (by linarith) (Real.exp_nonneg _)) (htail R le_rfl).2.1
  have hthird (i : ℕ) :
      ENNReal.ofReal (C * Real.exp (-(c * (2 : ℝ) ^ (j + i)))) *
        (((2 : ℝ≥0∞) ^ (j + i)) ^ 3 + J (C * (2 : ℝ) ^ (j + i))) ≤
        (2 * Q) * ((2 : ℝ≥0∞) ^ (j + i))⁻¹ := by
    have hi : R ≤ (2 : ℝ) ^ (j + i) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
    obtain ⟨hi', _, hki⟩ := htail _ hi
    exact contactIter_bound_dyadic_term (j + i) hC hQ hbound hdom (hh.trans hi')
      (mul_nonneg (by linarith) (Real.exp_nonneg _)) hki
  have hsum := tsum_le_tsum hthird
  rw [cor_main_dyadic_tsum] at hsum
  obtain ⟨hq₂, hq₃⟩ := contactIter_dyadic_budgets Q (hh₀.trans (hh.trans hr))
  have hrest := add_le_add (hsecond.trans hq₂) (hsum.trans hq₃)
  rw [contactIter_add_quarters] at hrest
  have hWone : 1 ≤ contactIterW a h := by
    rw [contactIterW, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg (by norm_num)
      (mul_nonneg hb.le (by linarith))))
  have hfirst' : ENNReal.ofReal (C * R ^ 6 * Real.exp ((6 / 5 : ℝ) * b * h)) ≤
      contactIterW a h :=
    ENNReal.ofReal_le_ofReal (hfirst.trans (div_le_self (Real.exp_nonneg _) (by norm_num)))
  calc
    J h ≤ _ := hrec'
    _ ≤ contactIterW a h + Q / 2 := add_le_add hfirst' hrest
    _ ≤ (1 + Q / 2) * contactIterW a h := by
      rw [add_mul, one_mul]
      exact add_le_add le_rfl (by
        simpa only [mul_one] using mul_le_mul' (le_refl (Q / 2)) hWone)

end FPPCurvature
