/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Brownian.Layer.Geometry
import LeanPool.FPPFluctuations.Curvature.Contact.Basic.Classical
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Order.Group.Lattice

/-! Uniform moment bounds from the lower tail and a prescribed horizontal path. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem layeredProfile_lower_event_subset {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m)
    (q : ℝ) (y : ℤ) {ε D : ℝ} (hε : 0 ≤ ε) :
    {ω | (layeredProfile L m q ω y).toReal < -D} ⊆
      {ω | ∃ w : ℤ,
        (layeredTime L 0 m ω y w : EReal) + ((-(q * ((w : ℝ) - y)) : ℝ) : EReal) <
          ((ε * |(w : ℝ) - y| - D : ℝ) : EReal)} := by
  intro ω hω
  by_contra hn
  have hlo : ((-D : ℝ) : EReal) ≤ layeredProfile L m q ω y := by
    refine le_iInf fun w => ?_
    have hw := le_of_not_gt (fun hw => hn ⟨w, hw⟩)
    exact (EReal.coe_le_coe_iff.mpr (by linarith only [mul_nonneg hε (abs_nonneg ((w : ℝ) -
      y))])).trans hw
  exact (not_lt_of_ge (EReal.toReal_le_toReal hlo (EReal.coe_ne_bot _)
    (layeredProfile_lt_top hL hm q ω y).ne)) hω

private theorem layer_moments_of_exponential_tail {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : ι → Ω → ℝ) (hf : ∀ i, Measurable (f i)) (hf₀ : ∀ i ω, 0 ≤ f i ω)
    {K c r : ℝ} (hK : 0 < K) (hc : 0 < c) (hr : 0 < r)
    (htail : ∀ i t, 0 < t → P {ω | t < f i ω} ≤ ENNReal.ofReal (K * Real.exp (-(c * t)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, Integrable (fun ω => f i ω ^ r) P ∧
      ∫ ω, f i ω ^ r ∂P ≤ C := by
  let g (t : ℝ) := K * (t ^ (r - 1) * Real.exp (-(c * t)))
  have hg : IntegrableOn g (Ioi 0) := by
    apply Integrable.const_mul
    simpa only [IntegrableOn, Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := r - 1)
        (by linarith only [hr]) zero_lt_one hc
  have hg₀ : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg hK.le (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_nonneg _))
  let J := ∫ t in Ioi (0 : ℝ), g t
  have hJ : 0 ≤ J := integral_nonneg_of_ae hg₀
  refine ⟨1 + r * J, by positivity, fun i => ?_⟩
  have hpow₀ : 0 ≤ᵐ[P] fun ω => f i ω ^ r :=
    Eventually.of_forall fun ω => Real.rpow_nonneg (hf₀ i ω) _
  have hle : (∫⁻ ω, ENNReal.ofReal (f i ω ^ r) ∂P) ≤ ENNReal.ofReal (r * J) := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul P (Eventually.of_forall (hf₀ i)) (hf
      i).aemeasurable hr,
      ENNReal.ofReal_mul hr.le, ofReal_integral_eq_lintegral_ofReal hg hg₀]
    apply mul_le_mul_right
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    refine (mul_le_mul_left (htail i t ht') _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hK.le (Real.exp_nonneg _))]
    congr 1
    dsimp only [g]
    ring
  have hi : Integrable (fun ω => f i ω ^ r) P :=
    ⟨((hf i).pow_const r).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hpow₀).mpr (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, le_trans ?_ (le_add_of_nonneg_left zero_le_one)⟩
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr.le hJ)).mp
  rwa [ofReal_integral_eq_lintegral_ofReal hi hpow₀]

/-- At fixed layer dimensions, a uniform lower tail and the horizontal path control every
absolute moment on the scale of the total width. -/
theorem layeredProfile_moments_of_lower_tail (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m) (q : ℝ)
    {c A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hlower : ∀ (y : ℤ) (v : ℝ), 0 ≤ v →
      P {ω | (layeredProfile L m q ω y).toReal < -(A * ((m : ℝ) * (L : ℝ)) + v)} ≤
        ENNReal.ofReal (A * Real.exp (-(c * ((m : ℝ) * (L : ℝ) + v))))) :
    ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ y : ℤ,
      Integrable (fun ω => |(layeredProfile L m q ω y).toReal| ^ r) P ∧
      ∫ ω, |(layeredProfile L m q ω y).toReal| ^ r ∂P ≤ C * ((m : ℝ) * (L : ℝ)) ^ r := by
  obtain ⟨B, b, hB, hb, hpath⟩ := measure_walkCost_gt_le_of_useful F hU
  let N := (m : ℝ) * (L : ℝ)
  have hN : 1 ≤ N :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) (by exact_mod_cast hL)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  let M := max A B
  let d := min c b
  have hd : 0 < d := lt_min hc hb
  let K := (1 + A + B) * Real.exp (d * M)
  let X (y : ℤ) (ω : Config 1) := (layeredProfile L m q ω y).toReal
  let f (y : ℤ) (ω : Config 1) := |X y ω| / N
  have hf (y : ℤ) : Measurable (f y) :=
    (measurable_layeredProfile L m q y).ereal_toReal.abs.div_const _
  have hf₀ (y : ℤ) (ω : Config 1) : 0 ≤ f y ω := div_nonneg (abs_nonneg _) hN₀.le
  have htail (y : ℤ) (t : ℝ) (_ht : 0 < t) :
      P {ω | t < f y ω} ≤ ENNReal.ofReal (K * Real.exp (-(d * t))) := by
    have hKexp : K * Real.exp (-(d * t)) = (1 + A + B) * Real.exp (-(d * (t - M))) := by
      dsimp only [K]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hKexp]
    rcases le_or_gt M t with htM | htM
    · let u := t - M
      have hu : 0 ≤ u := sub_nonneg.mpr htM
      have huN : u ≤ u * N := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hN hu
      obtain ⟨p, hp, hlen, hcost⟩ := exists_layeredProfile_le_horizontal_cost hL (m := m) q y
      have hlen' : (p.length : ℝ) = N := by rw [hlen, Nat.cast_mul]
      have hupper (ω : Config 1) : X y ω ≤ (walkCost ω p : ℝ) := by
        by_cases h : layeredProfile L m q ω y = ⊥
        · change (layeredProfile L m q ω y).toReal ≤ _
          rw [h, EReal.toReal_bot]
          exact NNReal.coe_nonneg _
        · exact EReal.toReal_le_toReal (hcost ω) h (EReal.coe_ne_top _)
      have hsub : {ω | t < f y ω} ⊆ {ω | X y ω < -(A * N + u * N)} ∪
          {ω | B * p.length + u * N < (walkCost ω p : ℝ)} := by
        intro ω hω
        have hω' : t * N < |X y ω| := (lt_div_iff₀ hN₀).mp hω
        rw [lt_abs] at hω'
        have ha := mul_le_mul_of_nonneg_right (le_max_left A B) hN₀.le
        have hb' := mul_le_mul_of_nonneg_right (le_max_right A B) hN₀.le
        change A * N ≤ M * N at ha
        change B * N ≤ M * N at hb'
        have hwidth : t * N = M * N + u * N := by dsimp only [u]; ring
        rcases hω' with h | h
        · right
          change B * (p.length : ℝ) + u * N < (walkCost ω p : ℝ)
          rw [hlen']
          linarith only [h, hb', hupper ω, hwidth]
        · left
          change X y ω < -(A * N + u * N)
          linarith only [h, ha, hwidth]
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans
        ((add_le_add (hlower y (u * N) (mul_nonneg hu hN₀.le))
          (hpath P hP p hp (u * N) (mul_nonneg hu hN₀.le))).trans ?_))
      rw [hlen', ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hc' : d * u ≤ c * (N + u * N) := calc
        _ ≤ c * u := mul_le_mul_of_nonneg_right (min_le_left _ _) hu
        _ ≤ _ := mul_le_mul_of_nonneg_left (huN.trans (le_add_of_nonneg_left hN₀.le)) hc.le
      have hb' : d * u ≤ b * (N + u * N) := calc
        _ ≤ b * u := mul_le_mul_of_nonneg_right (min_le_right _ _) hu
        _ ≤ _ := mul_le_mul_of_nonneg_left (huN.trans (le_add_of_nonneg_left hN₀.le)) hb.le
      calc
        _ ≤ A * Real.exp (-(d * u)) + B * Real.exp (-(d * u)) :=
          add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hc')) hA.le)
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hb')) hB.le)
        _ ≤ _ := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have he : 1 ≤ Real.exp (-(d * (t - M))) :=
        Real.one_le_exp_iff.mpr (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hd.le
        (sub_nonpos.mpr htM.le)))
      exact he.trans (le_mul_of_one_le_left (Real.exp_nonneg _) (by linarith))
  intro r hr
  have hK : 0 < K := by dsimp only [K]; positivity
  obtain ⟨C, hC, hmoment⟩ :=
    layer_moments_of_exponential_tail P f hf hf₀ hK hd (zero_lt_one.trans_le hr) htail
  refine ⟨C, hC, fun y => ?_⟩
  obtain ⟨hi, hI⟩ := hmoment y
  have he (ω : Config 1) : |X y ω| ^ r = N ^ r * f y ω ^ r := by
    rw [← Real.mul_rpow hN₀.le (hf₀ y ω)]
    dsimp only [f]
    rw [mul_comm N, div_mul_cancel₀ _ hN₀.ne']
  change Integrable (fun ω => |X y ω| ^ r) P ∧ (∫ ω, |X y ω| ^ r ∂P) ≤ C * N ^ r
  simp_rw [he]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left hI (Real.rpow_nonneg hN₀.le _)

end FPPCurvature
