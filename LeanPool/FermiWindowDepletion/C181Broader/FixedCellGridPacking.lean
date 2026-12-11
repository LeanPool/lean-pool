/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellCosineWindow
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellCosineWindow
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentProduct
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed Cell Grid Packing -/

@[expose] public section
noncomputable section

open MeasureTheory Finset Set Filter Function
open scoped ENNReal Pointwise

namespace C181Broader

/-- Normalized Haar measure on the unit circle for the finite grid packing. -/
local instance packingHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance packingHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Parameter cube for the actual angular frequency grid. Nonnegative
indices suffice; its one-sided orientation is merely a choice of trial modes. -/
abbrev fixedCellGridTrialIndex (d m Q : ℕ) := Fin d → Fin (m / Q + 1)

/-- The integer Laurent mode represented by the finite grid index. -/
def fixedCellGridTrialMode {d m Q : ℕ} (j : fixedCellGridTrialIndex d m Q) :
    LaurentModes d := fun i => ((j i).val : ℤ)

/-- The integer degree available in the specified fractional share of the cell. -/
def fixedCellGridTrialDegree (ε : ℝ) (n : ℕ) : ℕ := ⌊ε * (n : ℝ)⌋₊

/-- Multiplication by the literal cosine window of the dilated trial envelope,
using actual Laurent coefficients rather than a surrogate spatial norm. -/
def fixedCellGridTrial (d m Q : ℕ) :
    (fixedCellGridTrialIndex d m Q → ℂ) →ₗ[ℂ] LaurentCoeffs d where
  toFun a := fixedCellCosineCoeffs d m *
    ∑ j, AddMonoidAlgebra.single ((Q : ℤ) • fixedCellGridTrialMode j) (a j)
  map_add' a b := by
    simp only [Pi.add_apply, AddMonoidAlgebra.single_add, Finset.sum_add_distrib, mul_add]
  map_smul' c a := by
    simp only [Pi.smul_apply, RingHom.id_apply, ← AddMonoidAlgebra.smul_single,
      ← Finset.smul_sum, mul_smul_comm]

private theorem fixedCell_grid_mode_inj (d m Q : ℕ) :
    Injective (fixedCellGridTrialMode (d:=d) (m:=m) (Q:=Q)) := by
  intro j k e
  funext i
  apply Fin.ext
  have he := congrFun e i
  change (((j i).val : ℤ)) = (((k i).val : ℤ)) at he
  exact_mod_cast he

private theorem fixedCell_grid_character_dilate {d Q : ℕ} (k : LaurentModes d)
    (z : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier ((Q : ℤ) • k) z =
      UnitAddTorus.mFourier k ((Q : ℤ) • z) := by
  change (∏ i : Fin d, fourier (((Q : ℤ) • k) i) (z i)) =
    ∏ i : Fin d, fourier (k i) (((Q : ℤ) • z) i)
  apply Finset.prod_congr rfl
  intro i _
  change fourier ((Q : ℤ) • k i) (z i) = fourier (k i) ((Q : ℤ) • z i)
  have key : ((Q : ℤ) • k i) • z i = (k i) • ((Q : ℤ) • z i) := by
    rw [smul_smul]
    apply congrArg (fun h : ℤ => h • z i)
    change (Q : ℤ) * (k i) = (k i) * (Q : ℤ)
    exact mul_comm _ _
  change (AddCircle.toCircle (((Q : ℤ) • k i) • z i) : ℂ) =
    (AddCircle.toCircle ((k i) • ((Q : ℤ) • z i)) : ℂ)
  exact congrArg (fun t : UnitAddCircle => (AddCircle.toCircle t : ℂ)) key

private def fixedCellGridEnvelope {d m Q : ℕ} (a : fixedCellGridTrialIndex d m Q → ℂ)
    (z : UnitAddTorus (Fin d)) : ℂ :=
  ∑ j, a j * UnitAddTorus.mFourier (fixedCellGridTrialMode j) z

private theorem fixedCell_gridEnvelope_continuous {d m Q : ℕ}
    (a : fixedCellGridTrialIndex d m Q → ℂ) : Continuous (fixedCellGridEnvelope a) :=
  continuous_finsetSum _ fun j _ =>
    continuous_const.mul (UnitAddTorus.mFourier (fixedCellGridTrialMode j)).continuous

private theorem fixedCell_gridTrial_eval_single {d : ℕ} (z : UnitAddTorus (Fin d))
    (k : LaurentModes d) (c : ℂ) :
    fixedCellLaurentAt z (AddMonoidAlgebra.single k c) = c * UnitAddTorus.mFourier k z := by
  rw [fixedCellLaurentAt, AddMonoidAlgebra.lift_single]
  rfl

private theorem fixedCell_gridTrial_eval {d m Q : ℕ}
    (a : fixedCellGridTrialIndex d m Q → ℂ) (z : UnitAddTorus (Fin d)) :
    fixedCellLaurentAt z (fixedCellGridTrial d m Q a) =
      (fixedCellCosineWindow m z : ℂ) * fixedCellGridEnvelope a ((Q : ℤ) • z) := by
  let e := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => -(1 / 2 : ℝ))
  have rep : (fun i => (((e z).val i : ℝ) : UnitAddCircle)) = z := e.symm_apply_apply z
  have w : fixedCellLaurentAt z (fixedCellCosineCoeffs d m) = (fixedCellCosineWindow m z : ℂ) := by
    rw [← rep, fixedCellCosineWindow, fixedCell_cosine_window_value, Complex.ofReal_re]
  change fixedCellLaurentAt z
    (fixedCellCosineCoeffs d m * ∑ j,
      AddMonoidAlgebra.single ((Q : ℤ) • fixedCellGridTrialMode j) (a j)) = _
  simp only [map_mul, map_sum, w, fixedCell_gridTrial_eval_single,
    fixedCell_grid_character_dilate, fixedCellGridEnvelope]

private theorem fixedCell_grid_small_cosine {d m Q : ℕ} (hQ : 0 < Q)
    (x : PhysicalSpace d) (hx : x ∈ centralSpatialCell (show 0 < (Q : ℝ) by exact_mod_cast hQ)) :
    (((Real.cos (Real.pi * ((Q : ℝ)⁻¹ / 2))) ^ 2) ^ d)^m ≤
      |fixedCellCosineWindow m (fixedCellGridCoordinate x)| := by
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q from hQ)
  have invBound : (Q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQ1
  have cell : x ∈ centralSpatialCell (inv_pos.mpr (inv_pos.mpr hQr)) := by
    simpa only [inv_inv] using hx
  have each (i : Fin d) : |x.ofLp i| ≤ (Q : ℝ)⁻¹ / 2 := by
    have t := (centralSpatialCell_inv_iff (inv_pos.mpr hQr) x).mp cell i
    exact abs_le.mpr ⟨t.1.le, t.2⟩
  change _ ≤ |fixedCellCosineWindow m (fun i => (x.ofLp i : UnitAddCircle))|
  rw [fixedCell_cosine_grid_rep_abs]
  let A := (Real.cos (Real.pi * ((Q : ℝ)⁻¹ / 2)))^2
  calc
    (A^d)^m = ∏ _ : Fin d, A^m := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc
        (A^d)^m = A^(d * m) := (pow_mul A d m).symm
        _ = A^(m * d) := congrArg (fun j : ℕ => A^j) (Nat.mul_comm d m)
        _ = (A^m)^d := pow_mul A m d
    _ ≤ _ := by
      apply Finset.prod_le_prod₀
      · intro i hi; positivity
      · intro i hi
        rw [← fixedCell_cosine_abs_arg (x.ofLp i)]
        exact pow_le_pow_left₀ (sq_nonneg _)
          (fixedCell_cosine_sq_antitone (abs_nonneg _) (by linarith only [invBound]) (each i)) _

private theorem fixedCell_gridEnvelope_eq_zero_coeff {d m Q : ℕ}
    (a : fixedCellGridTrialIndex d m Q → ℂ)
    (h : fixedCellGridEnvelope a =ᵐ[volume] 0) : a = 0 := by
  let B := UnitAddTorus.mFourierBasis (d:=Fin d)
  let mode := fixedCellGridTrialMode (d:=d) (m:=m) (Q:=Q)
  let t := fun j => a j • (B (mode j) : UnitCellL2 d)
  have terms (j : fixedCellGridTrialIndex d m Q) :
      ⇑(t j) =ᵐ[volume] fun z => a j * UnitAddTorus.mFourier (mode j) z := by
    have hb : ⇑(B (mode j)) =ᵐ[volume] UnitAddTorus.mFourier (mode j) := by
      change ⇑(UnitAddTorus.mFourierBasis (mode j)) =ᵐ[volume] _
      rw [congrFun UnitAddTorus.coe_mFourierBasis (mode j)]
      exact UnitAddTorus.coeFn_mFourierLp 2 _
    filter_upwards [Lp.coeFn_smul (a j) (B (mode j)), hb] with z hz hw
    simpa only [t, Pi.smul_apply, smul_eq_mul, hw] using hz
  have rep : ⇑(∑ j, t j) =ᵐ[volume] fixedCellGridEnvelope a := by
    refine (Lp.coeFn_fun_finsetSum Finset.univ t).trans ?_
    filter_upwards [eventuallyEq_sum (fun j _ => terms j)] with z hz
    simpa only [Finset.sum_apply, fixedCellGridEnvelope, mode] using hz
  have zero : (∑ j, t j) = 0 := by
    apply Lp.ext
    have zeroRep : ⇑(0 : UnitCellL2 d) =ᵐ[volume] (0 : UnitAddTorus (Fin d) → ℂ) :=
      Lp.coeFn_zero ℂ 2 volume
    exact (rep.trans h).trans zeroRep.symm
  have lin := (B.orthonormal.comp mode (fixedCell_grid_mode_inj d m Q)).linearIndependent
  exact funext (Fintype.linearIndependent_iff.mp lin a zero)

/-- The entire window-multiplied grid is injective. A zero weighted
polynomial would have zero energy on the actual small Haar-period cell. Its
strictly positive common window bound and the exact period mass force the
envelope to vanish in L², where the chosen Fourier coordinates are independent. -/
theorem fixedCell_gridTrial_injective {d m Q : ℕ} (hQ : 0 < Q)
    (hs : 0 < ((Real.cos (Real.pi * ((Q : ℝ)⁻¹ / 2))) ^ 2) ^ d) :
    Injective (fixedCellGridTrial d m Q) := by
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  apply (LinearMap.ker_eq_bot).1
  -- It suffices to check the zero fibre, then use linearity.
  rw [LinearMap.ker_eq_bot']
  intro a ha
  let g := fixedCellGridEnvelope a
  let b := fun z => ‖g z‖^2
  have bc : Continuous b := (fixedCell_gridEnvelope_continuous a).norm.pow 2
  have per := fixedCell_grid_one_period (Q:=Q) hQr b bc
  have smallZero : (∫ x in centralSpatialCell hQr,
      b ((Q : ℤ) • fixedCellGridCoordinate x)) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hw := (pow_pos hs m).trans_le (fixedCell_grid_small_cosine (m:=m) hQ x hx)
    have hw0 : fixedCellCosineWindow m (fixedCellGridCoordinate x) ≠ 0 := by
      intro hw0; rw [hw0, abs_zero] at hw; exact (lt_irrefl 0) hw
    have e := fixedCell_gridTrial_eval a (fixedCellGridCoordinate x)
    rw [ha, map_zero] at e
    have ez : g ((Q : ℤ) • fixedCellGridCoordinate x) = 0 :=
      (mul_eq_zero.mp e.symm).resolve_left (Complex.ofReal_ne_zero.mpr hw0)
    change ‖g ((Q : ℤ) • fixedCellGridCoordinate x)‖^2 = 0
    rw [ez, norm_zero, zero_pow two_ne_zero]
  rw [smallZero] at per
  have zeroMass : (∫ z, b z) = 0 :=
    (mul_eq_zero.mp per.symm).resolve_left (inv_ne_zero (pow_ne_zero _ hQr.ne'))
  have bI : Integrable b volume := bc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have bzero := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) bI).1 zeroMass
  apply fixedCell_gridEnvelope_eq_zero_coeff a
  filter_upwards [bzero] with z hz
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hz)

private theorem fixedCell_gridTrial_frequency_width {d m Q : ℕ}
    (a : fixedCellGridTrialIndex d m Q → ℂ) (k : LaurentModes d)
    (hk : k ∈ (fixedCellGridTrial d m Q a).coeff.support) :
    ∀ i, (k i).natAbs ≤ m + m := by
  classical
  let S : LaurentCoeffs d := ∑ j, AddMonoidAlgebra.single ((Q : ℤ) • fixedCellGridTrialMode j) (a
    j)
  change k ∈ (fixedCellCosineCoeffs d m * S).coeff.support at hk
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp
    ((AddMonoidAlgebra.support_coeff_mul_subset _ _) hk)
  have occurs : ∃ j : fixedCellGridTrialIndex d m Q, (Q : ℤ) • fixedCellGridTrialMode j = v := by
    by_contra! no
    have hz : S.coeff v = 0 := by
      change (∑ j, AddMonoidAlgebra.single ((Q : ℤ) • fixedCellGridTrialMode j) (a j)).coeff v = 0
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro j _
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (no j)]
    exact (Finsupp.mem_support_iff.mp hv) hz
  obtain ⟨j, rfl⟩ := occurs
  intro i
  have jw : (j i).val ≤ m / Q := Nat.le_of_lt_succ (j i).isLt
  have vv : Q * (j i).val ≤ m := (Nat.mul_le_mul_left Q jw).trans
    (by rw [mul_comm]; exact Nat.div_mul_le_self m Q)
  have av : (((Q : ℤ) • fixedCellGridTrialMode j) i).natAbs ≤ m := by
    change (((Q : ℤ) * ((j i).val : ℤ))).natAbs ≤ m
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using vv
  exact (Int.natAbs_add_le _ _).trans
    (Nat.add_le_add (fixedCell_cosine_support u hu i) av)

/-- For physical normalized band F containing the closed centered cube of
radius 2ε, floor(εn) uses exactly the true grade nF, including every produced
convolution mode. No enlarged mode grid is used. -/
theorem fixedCell_gridTrial_support_grade {d n Q : ℕ} (hn : 0 < n)
    {F : Set (Fin d → ℝ)} {ε : ℝ} (hε : 0 ≤ ε)
    (hF : ∀ x : Fin d → ℝ, (∀ i, |x i| ≤ 2 * ε) → x ∈ F)
    (a : fixedCellGridTrialIndex d (fixedCellGridTrialDegree ε n) Q → ℂ) :
    ∀ k ∈ (fixedCellGridTrial d (fixedCellGridTrialDegree ε n) Q a).coeff.support,
      k ∈ fixedCellLaurentGrade F n := by
  intro k hk
  let m := fixedCellGridTrialDegree ε n
  have hw := fixedCell_gridTrial_frequency_width a k hk
  have hm : (m : ℝ) ≤ ε * n := Nat.floor_le (mul_nonneg hε (Nat.cast_nonneg _))
  have nn : 0 < (n : ℝ) := by exact_mod_cast hn
  let x : Fin d → ℝ := fun i => (k i : ℝ) / n
  have xb (i : Fin d) : |x i| ≤ 2 * ε := by
    have h : |(k i : ℝ)| ≤ (m : ℝ) + (m : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_natAbs, Int.cast_abs] using
        (show (((k i).natAbs : ℕ) : ℝ) ≤ ((m + m : ℕ) : ℝ) by exact_mod_cast hw i)
    change |(k i : ℝ) / (n : ℝ)| ≤ 2 * ε
    rw [abs_div, abs_of_pos nn]
    apply (div_le_iff₀ nn).2
    nlinarith only [h, hm]
  exact Set.mem_smul_set.mpr ⟨x, hF x xb, by
    funext i
    change (n : ℝ) * ((k i : ℝ) / (n : ℝ)) = (k i : ℝ)
    exact mul_div_cancel₀ _ nn.ne'⟩

/-- Exact number of independent trial coordinates and its explicit
volume-order lower bound for the chosen literal integer grade. -/
theorem fixedCell_gridTrial_count {d n Q : ℕ} (hQ : 0 < Q) {ε : ℝ} (hε : 0 ≤ ε) :
    let m := fixedCellGridTrialDegree ε n
    Fintype.card (fixedCellGridTrialIndex d m Q) = (m / Q + 1)^d ∧
    ((ε / (Q : ℝ)) * n)^d ≤ (Fintype.card (fixedCellGridTrialIndex d m Q) : ℝ) := by
  dsimp only
  let m := fixedCellGridTrialDegree ε n
  have hCard : Fintype.card (fixedCellGridTrialIndex d m Q) = (m / Q + 1)^d := by
    simp
  refine ⟨hCard, ?_⟩
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hfst : ε * n < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdv : m + 1 ≤ Q * (m / Q + 1) := by
    have hmod := Nat.mod_lt m hQ
    have hd := Nat.div_add_mod m Q
    rw [Nat.mul_add, mul_one]
    omega
  have hdiv : (ε / (Q : ℝ)) * n ≤ (m / Q + 1 : ℕ) := by
    calc
      (ε / (Q : ℝ)) * n = (ε * n) / (Q : ℝ) := by ring
      _ ≤ (m / Q + 1 : ℕ) := (div_le_iff₀ hQr).2 (by
        have h := (show ((m + 1 : ℕ) : ℝ) ≤ ((Q * (m / Q + 1) : ℕ) : ℝ) by exact_mod_cast hdv)
        push_cast at h ⊢
        nlinarith only [h, hfst])
  rw [hCard, Nat.cast_pow]
  exact pow_le_pow_left₀ (mul_nonneg (div_nonneg hε hQr.le) (Nat.cast_nonneg _)) hdiv _

/-- Joint relative squared leakage for every coefficient vector in the actual
cosine-grid trial space. The fixed geometric gap between the two evaluated
window bases is explicit. At m=floor(εn), the exponential has rate 2κε,
and the prefactor (Q^d exp(2κ)) does not depend on n or on the vector. -/
theorem fixedCell_gridTrial_exponential_leakage {d n Q : ℕ} (hQ : 0 < Q)
    {L : ℝ} (hL : 0 < L) (H : Set (PhysicalSpace d))
    {ε r κ : ℝ} (hr : 0 ≤ r) (hκ : 0 < κ)
    (hCube : ∀ y : Fin d → ℝ, (∀ i, |y i| < r) →
      (fun i => (y i : UnitAddCircle)) ∈ interior (fixedCellAngularWindow (inv_pos.mpr hL) H))
    (hσ : 0 < ((Real.cos (Real.pi * ((Q : ℝ)⁻¹ / 2))) ^ 2) ^ d)
    (hGap : (Real.cos (Real.pi * r))^2 ≤
      ((Real.cos (Real.pi * ((Q : ℝ)⁻¹ / 2)))^2)^d * Real.exp (-κ))
    (a : fixedCellGridTrialIndex d (fixedCellGridTrialDegree ε n) Q → ℂ) :
    let p := fixedCellGridTrial d (fixedCellGridTrialDegree ε n) Q a
    (∫ z in (interior (fixedCellAngularWindow (inv_pos.mpr hL) H))ᶜ,
      ‖fixedCellLaurentAt z p‖^2) ≤
      ((Q : ℝ)^d * Real.exp (2 * κ)) * Real.exp (-2 * κ * ε * n) *
        ∫ z, ‖fixedCellLaurentAt z p‖^2 := by
  dsimp only
  let m := fixedCellGridTrialDegree ε n
  let E := (interior (fixedCellAngularWindow (inv_pos.mpr hL) H))ᶜ
  let p := fixedCellGridTrial d m Q a
  let J := ∫ z in E, ‖fixedCellLaurentAt z p‖^2
  let U := ∫ z, ‖fixedCellLaurentAt z p‖^2
  let ρ := (Real.cos (Real.pi * r))^2
  let σ := ((Real.cos (Real.pi * ((Q : ℝ)⁻¹ / 2)))^2)^d
  change J ≤ ((Q : ℝ)^d * Real.exp (2 * κ)) * Real.exp (-2 * κ * ε * n) * U
  have hU : 0 ≤ U := integral_nonneg (fun _ => sq_nonneg _)
  have hσm : 0 < σ^m := pow_pos hσ _
  have C0 : 0 ≤ (Q : ℝ)^d := by positivity
  have core := fixedCell_cosine_grid_leakage (m:=m) hQ hL H hr hCube
    (fixedCellGridEnvelope a) (fixedCell_gridEnvelope_continuous a)
  dsimp only at core
  have rep (z : UnitAddTorus (Fin d)) :
      (fixedCellCosineWindow m z : ℂ) * fixedCellGridEnvelope a ((Q : ℤ) • z) =
        fixedCellLaurentAt z p :=
    (fixedCell_gridTrial_eval (d:=d) (m:=m) (Q:=Q) a z).symm
  simp_rw [rep] at core
  have core' : (σ^m)^2 * J ≤ ((Q : ℝ)^d * (ρ^m)^2) * U := core
  have hstep : ρ^m ≤ (σ^m) * (Real.exp (-κ))^m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (sq_nonneg _) hGap _
  have ep : ((Real.exp (-κ))^m)^2 = Real.exp (-2 * κ * (m : ℝ)) := by
    rw [← pow_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hraw : J ≤ ((Q : ℝ)^d * Real.exp (-2 * κ * (m : ℝ))) * U := by
    apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hσm)).1
    calc
      (σ^m)^2 * J ≤ ((Q : ℝ)^d * (ρ^m)^2) * U := core'
      _ ≤ ((Q : ℝ)^d * (σ^m * (Real.exp (-κ))^m)^2) * U :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (sq_nonneg _) _) hstep _) C0) hU
      _ = (σ^m)^2 * (((Q : ℝ)^d * Real.exp (-2 * κ * (m : ℝ))) * U) := by
        rw [mul_pow, ep]
        ring
  have hfloor : ε * (n : ℝ) ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have harg : -2 * κ * (m : ℝ) ≤ 2 * κ + -2 * κ * ε * (n : ℝ) := by
    have hx := mul_le_mul_of_nonpos_left hfloor (show -2 * κ ≤ 0 by linarith)
    nlinarith only [hx]
  have hz := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) C0) hU
  rw [Real.exp_add] at hz
  exact hraw.trans (hz.trans_eq (by ring))

end C181Broader
