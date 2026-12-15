/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import LeanPool.FPPFluctuations.Lattice.RegSoft.Comparison
import LeanPool.FPPFluctuations.Lattice.RegSoft.Moments
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Independence.Integration

/-!
# Moments for a finite independent history

The exponential estimate uses a one-sided Taylor bound and the exponential
moment of the deficit (regularity.tex, lines 401–406).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem reg_history_exp_neg_le {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 := by
  by_cases h : u ≤ 1
  · have hh := Real.abs_exp_sub_one_sub_id_le (x := -u) (by rwa [abs_neg, abs_of_nonneg hu])
    rw [neg_sq] at hh
    linarith only [le_abs_self (Real.exp (-u) - 1 - -u), hh]
  · have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
    nlinarith only [he, mul_nonneg hu (show 0 ≤ u - 1 by linarith)]

private theorem reg_history_exp_pos_le {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u ≤ 1 + u + u ^ 2 * Real.exp u := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, add_mul, one_mul, neg_mul] at hh
  have ht := mul_le_mul_of_nonneg_left (show Real.exp u - 1 ≤ u * Real.exp u by
    linarith only [hh]) hu
  nlinarith only [hh, ht]

private theorem reg_history_integral_sq_deficit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} (hZ : Measurable Z) {c C : ℝ} (hc : 0 < c)
    (hn : ∀ᵐ ω ∂P, 0 ≤ Z ω) (he : Integrable (fun ω => Real.exp (c * Z ω)) P)
    (hC : (∫ ω, Real.exp (c * Z ω) ∂P) ≤ C) :
    Integrable (fun ω => Z ω ^ 2) P ∧ (∫ ω, Z ω ^ 2 ∂P) ≤ (2 / c ^ 2) * C := by
  have hpt : (fun ω => Z ω ^ 2) ≤ᵐ[P] fun ω => (2 / c ^ 2) * Real.exp (c * Z ω) :=
    hn.mono fun _ hw => reg_soft_sq_le_exp hc hw
  have hin := he.const_mul (2 / c ^ 2)
  have hz : Integrable (fun ω => Z ω ^ 2) P :=
    hin.mono' (hZ.pow_const _).aestronglyMeasurable
      (hpt.mono fun ω hw => by simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Z ω))])
  refine ⟨hz, (integral_mono_ae hz hin hpt).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hC (by positivity)

private theorem reg_history_exp_step {x z c lam : ℝ} (hz : 0 ≤ z)
    (hx : -(2 * z) ≤ x) (hc : 0 < c) (hl : 0 < lam) (hlc : lam ≤ c / 4) :
    Real.exp (-lam * x) ≤ 1 - lam * x + lam ^ 2 *
      (x ^ 2 + (4 * (2 / (c / 2) ^ 2)) * Real.exp (c * z)) := by
  by_cases h : 0 ≤ x
  · have hu := reg_history_exp_neg_le (mul_nonneg hl.le h)
    rw [← neg_mul] at hu
    refine hu.trans ?_
    rw [mul_pow]
    have hn : 0 ≤ lam ^ 2 * ((4 * (2 / (c / 2) ^ 2)) * Real.exp (c * z)) := by positivity
    linarith only [hn]
  · have hu : 0 ≤ -lam * x := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hl.le)
      (le_of_not_ge h)
    have hule : -lam * x ≤ c / 2 * z := by
      calc
        -lam * x = lam * (-x) := by ring
        _ ≤ lam * (2 * z) := mul_le_mul_of_nonneg_left (by linarith only [hx]) hl.le
        _ ≤ (c / 4) * (2 * z) := mul_le_mul_of_nonneg_right hlc (by positivity)
        _ = _ := by ring
    have hsq : (-lam * x) ^ 2 ≤ lam ^ 2 * (4 * z ^ 2) := by
      have hh := (sq_le_sq₀ hu (show 0 ≤ lam * (2 * z) by positivity)).mpr
        (show -lam * x ≤ lam * (2 * z) by
          rw [neg_mul, ← mul_neg]
          exact mul_le_mul_of_nonneg_left (by linarith only [hx]) hl.le)
      calc
        _ ≤ (lam * (2 * z)) ^ 2 := hh
        _ = _ := by ring
    have htail : z ^ 2 * Real.exp (c / 2 * z) ≤ (2 / (c / 2) ^ 2) * Real.exp (c * z) := by
      have hh := mul_le_mul_of_nonneg_right (reg_soft_sq_le_exp (show 0 < c / 2 by positivity) hz)
        (Real.exp_pos (c / 2 * z)).le
      rwa [mul_assoc, ← Real.exp_add, show c / 2 * z + c / 2 * z = c * z by ring] at hh
    have hr : (-lam * x) ^ 2 * Real.exp (-lam * x) ≤
        lam ^ 2 * ((4 * (2 / (c / 2) ^ 2)) * Real.exp (c * z)) := by
      calc
        _ ≤ (lam ^ 2 * (4 * z ^ 2)) * Real.exp (c / 2 * z) :=
          mul_le_mul hsq (Real.exp_le_exp.mpr hule) (Real.exp_pos _).le (by positivity)
        _ = lam ^ 2 * (4 * (z ^ 2 * Real.exp (c / 2 * z))) := by ring
        _ ≤ lam ^ 2 * (4 * ((2 / (c / 2) ^ 2) * Real.exp (c * z))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail (by norm_num)) (sq_nonneg _)
        _ = _ := by ring
    have hh := reg_history_exp_pos_le hu
    have hnon := mul_nonneg (sq_nonneg lam) (sq_nonneg x)
    linarith only [hh, hr, hnon, show lam ^ 2 *
      (x ^ 2 + (4 * (2 / (c / 2) ^ 2)) * Real.exp (c * z)) =
        lam ^ 2 * x ^ 2 + lam ^ 2 * ((4 * (2 / (c / 2) ^ 2)) * Real.exp (c * z)) by ring]

theorem reg_history_step_moments (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ ε lam γ B : ℝ, 0 < ε ∧ 0 < lam ∧ 0 < γ ∧ 0 < B ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (G Z : Ω → ℝ) (_hG : Measurable G) (_hZ : Measurable Z),
        (∀ᵐ ω ∂P, 0 ≤ Z ω ∧ -Z ω ≤ G ω) →
        Integrable G P → Integrable (fun ω => G ω ^ 2) P →
        Integrable (fun ω => Real.exp (c * Z ω)) P →
        c ≤ (∫ ω, G ω ∂P) → (∫ ω, G ω ^ 2 ∂P) ≤ C →
        (∫ ω, Real.exp (c * Z ω) ∂P) ≤ C →
        let X := fun ω => G ω - ε * Z ω
        Integrable X P ∧ Integrable (fun ω => X ω ^ 2) P ∧
          Integrable (fun ω => Real.exp (-lam * X ω)) P ∧
          (∫ ω, X ω ^ 2 ∂P) ≤ B ∧
          (∫ ω, Real.exp (-lam * X ω) ∂P) ≤ Real.exp (-γ) := by
  let ε := min 1 (c / (2 * (C / c)))
  let B := 2 * C + 2 * ((2 / c ^ 2) * C)
  let A := 4 * (2 / (c / 2) ^ 2)
  let R := B + A * C
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hεC : ε * (C / c) ≤ c / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * (C / c) by positivity)).mp
      (min_le_right 1 (c / (2 * (C / c))))
    linarith only [h, show ε * (2 * (C / c)) = 2 * (ε * (C / c)) by ring]
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  let lam := min (c / 4) (c / (4 * R))
  have hl : 0 < lam := lt_min (by positivity) (by positivity)
  have hlc : lam ≤ c / 4 := min_le_left _ _
  have hlR : lam * R ≤ c / 4 := by
    have h := (le_div_iff₀ (show 0 < 4 * R by positivity)).mp (min_le_right (c / 4) (c / (4 * R)))
    linarith only [h, show lam * (4 * R) = 4 * (lam * R) by ring]
  refine ⟨ε, lam, lam * (c / 4), B, hε, hl, by positivity, hB, ?_⟩
  intro Ω _ P _ G Z hG hZ hae hiG hiG₂ he hmean hG₂ hE X
  obtain ⟨hiZ₂, hZ₂⟩ := reg_history_integral_sq_deficit hZ hc (hae.mono fun _ h => h.1) he hE
  have hiZ := reg_soft_integrable_of_sq hZ hiZ₂
  have hiX : Integrable X P := hiG.sub (hiZ.const_mul ε)
  have hzle : Z ≤ᵐ[P] fun ω => c⁻¹ * Real.exp (c * Z ω) := by
    filter_upwards [] with ω
    rw [← div_eq_inv_mul, le_div_iff₀ hc]
    linarith only [Real.add_one_le_exp (c * Z ω)]
  have hmZ := (integral_mono_ae hiZ (he.const_mul c⁻¹) hzle).trans (show
      (∫ ω, c⁻¹ * Real.exp (c * Z ω) ∂P) ≤ C / c by
    rw [integral_const_mul, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hE (by positivity))
  have hmX : c / 2 ≤ ∫ ω, X ω ∂P := by
    change c / 2 ≤ ∫ ω, G ω - ε * Z ω ∂P
    rw [integral_sub hiG (hiZ.const_mul ε), integral_const_mul]
    linarith only [hmean, hεC, mul_le_mul_of_nonneg_left hmZ hε.le]
  have hs : (fun ω => X ω ^ 2) ≤ᵐ[P] fun ω => 2 * G ω ^ 2 + 2 * Z ω ^ 2 := by
    filter_upwards [hae] with ω hw
    have hz : (ε * Z ω) ^ 2 ≤ Z ω ^ 2 :=
      (sq_le_sq₀ (mul_nonneg hε.le hw.1) hw.1).mpr
        (mul_le_of_le_one_left hw.1 hε₁)
    change (G ω - ε * Z ω) ^ 2 ≤ _
    nlinarith only [hz, sq_nonneg (G ω + ε * Z ω)]
  have hdom := (hiG₂.const_mul 2).add (hiZ₂.const_mul 2)
  have hiX₂ : Integrable (fun ω => X ω ^ 2) P :=
    hdom.mono' ((hG.sub (hZ.const_mul ε)).pow_const _).aestronglyMeasurable
      (hs.mono fun ω hw => by simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (X ω))])
  have hX₂ : (∫ ω, X ω ^ 2 ∂P) ≤ B := by
    refine (integral_mono_ae hiX₂ hdom hs).trans ?_
    change (∫ ω, 2 * G ω ^ 2 + 2 * Z ω ^ 2 ∂P) ≤ B
    rw [integral_add (hiG₂.const_mul 2) (hiZ₂.const_mul 2), integral_const_mul, integral_const_mul]
    exact add_le_add (by linarith only [hG₂]) (by linarith only [hZ₂])
  have ht : (fun ω => Real.exp (-lam * X ω)) ≤ᵐ[P] fun ω =>
      1 - lam * X ω + lam ^ 2 * (X ω ^ 2 + A * Real.exp (c * Z ω)) := by
    filter_upwards [hae] with ω hw
    apply reg_history_exp_step hw.1 _ hc hl hlc
    change -(2 * Z ω) ≤ G ω - ε * Z ω
    linarith only [hw.2, mul_le_of_le_one_left hw.1 hε₁]
  have ha : Integrable (fun ω => X ω ^ 2 + A * Real.exp (c * Z ω)) P :=
    hiX₂.add (he.const_mul A)
  have hb : Integrable (fun ω => 1 - lam * X ω) P :=
    (integrable_const (1 : ℝ)).sub (hiX.const_mul lam)
  have hd := hb.add (ha.const_mul (lam ^ 2))
  have hme : Measurable (fun ω => Real.exp (-lam * X ω)) :=
    ((hG.sub (hZ.const_mul ε)).const_mul (-lam)).exp
  have hiE : Integrable (fun ω => Real.exp (-lam * X ω)) P :=
    hd.mono' hme.aestronglyMeasurable
      (ht.mono fun ω hw => by simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
  refine ⟨hiX, hiX₂, hiE, hX₂, (integral_mono_ae hiE hd ht).trans ?_⟩
  change (∫ ω, 1 - lam * X ω + lam ^ 2 * (X ω ^ 2 + A * Real.exp (c * Z ω)) ∂P) ≤ _
  rw [integral_add hb (ha.const_mul _), integral_sub (integrable_const _) (hiX.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, integral_const_mul,
    integral_add hiX₂ (he.const_mul _), integral_const_mul]
  have hsum : (∫ ω, X ω ^ 2 ∂P) + A * (∫ ω, Real.exp (c * Z ω) ∂P) ≤ R :=
    add_le_add hX₂ (mul_le_mul_of_nonneg_left hE hA.le)
  calc
    _ ≤ 1 - lam * (c / 2) + lam ^ 2 * R := by
      linarith only [mul_le_mul_of_nonneg_left hmX hl.le,
        mul_le_mul_of_nonneg_left hsum (sq_nonneg lam)]
    _ ≤ 1 - lam * (c / 4) := by
      have hh := mul_le_mul_of_nonneg_left hlR hl.le
      linarith only [hh, show lam * (lam * R) = lam ^ 2 * R by ring]
    _ ≤ _ := Real.one_sub_le_exp_neg _

theorem reg_history_sum_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (J : Finset ι) (X : ι → Ω → ℝ)
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X P) (lam γ B : ℝ)
    (h : ∀ j ∈ J, Integrable (X j) P ∧ Integrable (fun ω => X j ω ^ 2) P ∧
      Integrable (fun ω => Real.exp (-lam * X j ω)) P ∧
      (∫ ω, X j ω ^ 2 ∂P) ≤ B ∧
      (∫ ω, Real.exp (-lam * X j ω) ∂P) ≤ Real.exp (-γ)) :
    let H := fun ω => ∑ j ∈ J, X j ω
    Integrable H P ∧ Integrable (fun ω => H ω ^ 2) P ∧
      Integrable (fun ω => Real.exp (-lam * H ω)) P ∧
      (∫ ω, H ω ^ 2 ∂P) ≤ B * (J.card : ℝ) ^ 2 ∧
      (∫ ω, Real.exp (-lam * H ω) ∂P) ≤ Real.exp (-γ * J.card) := by
  intro H
  have hH : Integrable H P := integrable_finsetSum J fun j hj => (h j hj).1
  let S := fun ω => (J.card : ℝ) * ∑ j ∈ J, X j ω ^ 2
  have hS : Integrable S P :=
    (integrable_finsetSum J fun j hj => (h j hj).2.1).const_mul _
  have hpt (ω : Ω) : H ω ^ 2 ≤ S ω := sq_sum_le_card_mul_sum_sq
  have hsq : Integrable (fun ω => H ω ^ 2) P := by
    refine hS.mono' (hH.aestronglyMeasurable.pow 2) ?_
    filter_upwards [] with ω
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (H ω))] using hpt ω
  have hsqB : (∫ ω, H ω ^ 2 ∂P) ≤ B * (J.card : ℝ) ^ 2 := by
    refine (integral_mono_ae hsq hS (ae_of_all P hpt)).trans ?_
    change (∫ ω, (J.card : ℝ) * ∑ j ∈ J, X j ω ^ 2 ∂P) ≤ _
    rw [integral_const_mul, integral_finsetSum J (fun j hj => (h j hj).2.1)]
    calc
      _ ≤ (J.card : ℝ) * ∑ _j ∈ J, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => (h j hj).2.2.2.1)
          (Nat.cast_nonneg _)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  let Y (j : ι) (ω : Ω) := Real.exp (-lam * X j ω)
  have hYm (j : ι) : Measurable (Y j) := ((hX j).const_mul _).exp
  have hY₀ (j : ι) (ω : Ω) : 0 ≤ Y j ω := (Real.exp_pos _).le
  have hYind : iIndepFun (fun j ω => ENNReal.ofReal (Y j ω)) P :=
    hind.comp (fun _ x => ENNReal.ofReal (Real.exp (-lam * x)))
      (fun _ => (Real.measurable_exp.comp (measurable_id.const_mul _)).ennreal_ofReal)
  have hf (ω : Ω) : Real.exp (-lam * H ω) = ∏ j ∈ J, Y j ω := by
    change Real.exp (-lam * ∑ j ∈ J, X j ω) = _
    rw [Finset.mul_sum, Real.exp_sum]
  have hEm : Measurable (fun ω => Real.exp (-lam * H ω)) :=
    ((Finset.measurable_fun_sum J fun j _ => hX j).const_mul _).exp
  have hE₀ := ae_of_all P fun ω => (Real.exp_pos (-lam * H ω)).le
  have hprod :
      (∫⁻ ω, ENNReal.ofReal (Real.exp (-lam * H ω)) ∂P) =
        ∏ j ∈ J, ∫⁻ ω, ENNReal.ofReal (Y j ω) ∂P := by
    simp_rw [hf, ENNReal.ofReal_prod_of_nonneg (fun j _ => hY₀ j _)]
    exact lintegral_prod_eq_prod_lintegral_of_indepFun J _ hYind
      (fun j => (hYm j).ennreal_ofReal)
  have hYfin (j : ι) (hj : j ∈ J) : (∫⁻ ω, ENNReal.ofReal (Y j ω) ∂P) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable (hYm j).aestronglyMeasurable
      (ae_of_all P (hY₀ j))).mpr (h j hj).2.2.1
  have hi : Integrable (fun ω => Real.exp (-lam * H ω)) P :=
    (lintegral_ofReal_ne_top_iff_integrable hEm.aestronglyMeasurable hE₀).mp
      (hprod ▸ ENNReal.prod_ne_top hYfin)
  refine ⟨hH, hsq, hi, hsqB, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hE₀ hEm.aestronglyMeasurable, hprod, ENNReal.toReal_prod]
  simp_rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all P (hY₀ _)) (hYm _).aestronglyMeasurable]
  calc
    _ ≤ ∏ _j ∈ J, Real.exp (-γ) :=
      Finset.prod_le_prod₀ (f := fun j => ∫ ω, Y j ω ∂P)
        (g := fun _ => Real.exp (-γ)) (fun j _ => integral_nonneg (hY₀ j))
        (fun j hj => (h j hj).2.2.2.2)
    _ = _ := by rw [← Real.exp_sum, Finset.sum_const, nsmul_eq_mul, mul_comm]

end FPPLattice
