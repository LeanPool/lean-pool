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

/-! Uniform absolute moments for normalized finite-group prices (pl:3044–3047). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem crude_moment_of_exp_tail {M d K r : ℝ} (hd : 0 < d)
    (hK : 0 < K) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (X : Ω → ℝ), Measurable X → ∀ N : ℝ, 1 ≤ N →
      (∀ v : ℝ, 0 ≤ v → P {ω | M * N + v < |X ω|} ≤ ENNReal.ofReal (K * Real.exp (-(d * v)))) →
      Integrable (fun ω => |X ω| ^ r) P ∧ ∫ ω, |X ω| ^ r ∂P ≤ (C * N) ^ r := by
  let K' := (1 + K) * Real.exp (d * M)
  let g (t : ℝ) := K' * (t ^ (r - 1) * Real.exp (-(d * t)))
  have hg : IntegrableOn g (Ioi 0) := by
    apply Integrable.const_mul
    simpa only [IntegrableOn, Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := r - 1)
        (by linarith only [hr]) zero_lt_one hd
  have hg₀ : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [g, K']
    exact mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (by
      positivity))
  let J := ∫ t in Ioi (0 : ℝ), g t
  have hJ : 0 ≤ J := integral_nonneg_of_ae hg₀
  let B := 1 + r * J
  have hB : 0 < B := by dsimp only [B]; positivity
  have hr₀ := zero_lt_one.trans_le hr
  let C := B ^ r⁻¹
  have hC : 0 < C := Real.rpow_pos_of_pos hB _
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ X hX N hN htail
  have hN₀ := zero_lt_one.trans_le hN
  let Y (ω : Ω) := |X ω| / N
  have hY₀ (ω : Ω) : 0 ≤ Y ω := div_nonneg (abs_nonneg _) hN₀.le
  have hY : Measurable Y := (continuous_abs.measurable.comp hX).div_const _
  have htail' (t : ℝ) : P {ω | t < Y ω} ≤ ENNReal.ofReal (K' * Real.exp (-(d * t))) := by
    have hre : K' * Real.exp (-(d * t)) = (1 + K) * Real.exp (-(d * (t - M))) := by
      dsimp only [K']
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hre]
    rcases le_or_gt M t with h | h
    · have htm := sub_nonneg.mpr h
      have hh : {ω | t < Y ω} = {ω | M * N + (t - M) * N < |X ω|} := by
        ext ω
        change t < |X ω| / N ↔ M * N + (t - M) * N < |X ω|
        rw [lt_div_iff₀ hN₀, ← add_mul, add_sub_cancel]
      rw [hh]
      refine (htail ((t - M) * N) (mul_nonneg htm hN₀.le)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have htN : t - M ≤ (t - M) * N := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hN htm
      refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left htN hd.le))) hK.le).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      have hexp : 1 ≤ Real.exp (-(d * (t - M))) :=
        Real.one_le_exp_iff.mpr (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hd.le
          (sub_nonpos.mpr h.le)))
      exact ENNReal.ofReal_le_ofReal (hexp.trans
        (le_mul_of_one_le_left (Real.exp_nonneg _) (by linarith)))
  have hpow₀ : 0 ≤ᵐ[P] fun ω => Y ω ^ r :=
    Eventually.of_forall fun ω => Real.rpow_nonneg (hY₀ ω) _
  have hle : (∫⁻ ω, ENNReal.ofReal (Y ω ^ r) ∂P) ≤ ENNReal.ofReal (r * J) := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul P (Eventually.of_forall hY₀) hY.aemeasurable hr₀,
      ENNReal.ofReal_mul hr₀.le, ofReal_integral_eq_lintegral_ofReal hg hg₀]
    apply mul_le_mul_right
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine (mul_le_mul_left (htail' t) _).trans_eq ?_
    have hK' : 0 ≤ K' := by dsimp only [K']; positivity
    rw [← ENNReal.ofReal_mul (mul_nonneg hK' (Real.exp_nonneg _))]
    congr 1
    dsimp only [g]
    ring
  have hi : Integrable (fun ω => Y ω ^ r) P :=
    ⟨(hY.pow_const r).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hpow₀).mpr (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  have hI : ∫ ω, Y ω ^ r ∂P ≤ r * J := by
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr₀.le hJ)).mp ?_
    rwa [ofReal_integral_eq_lintegral_ofReal hi hpow₀]
  have he (ω : Ω) : |X ω| ^ r = N ^ r * Y ω ^ r := by
    rw [← Real.mul_rpow hN₀.le (hY₀ ω)]
    dsimp only [Y]
    rw [mul_comm N, div_mul_cancel₀ _ hN₀.ne']
  simp_rw [he]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, Real.mul_rpow hC.le hN₀.le, mul_comm (C ^ r),
    show C ^ r = B from Real.rpow_inv_rpow hB.le hr₀.ne']
  exact mul_le_mul_of_nonneg_left (hI.trans (by dsimp only [B]; linarith)) (by positivity)

/-- A zero-price site bounds the upper tail. The lower tail uses the number of sites and the
per-site exponential factor at the total layer width. -/
theorem crude_groupValue_moments_of_tail (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {c A r : ℝ} (hc : 0 < c) (hA : 0 < A) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L m : ℕ}, 1 ≤ L → 1 ≤ m → ∀ (q : ℝ) (I : Finset ℤ) (f : ℤ → ℝ) (s : ℤ),
      (∀ y ∈ I, 0 ≤ f y) → (∃ y ∈ I, f y = 0) →
      let N := (m : ℝ) * (L : ℝ)
      (I.card : ℝ) * Real.exp (-(c * N)) ≤ 1 →
      (∀ y : ℤ, ∀ v : ℝ, 0 ≤ v →
        P {ω | (layeredProfile L m q ω y).toReal < -(A * N + v)} ≤
          ENNReal.ofReal (A * Real.exp (-(c * (N + v))))) →
      Integrable (fun ω => |groupValue L m q I f s ω| ^ r) P ∧
        ∫ ω, |groupValue L m q I f s ω| ^ r ∂P ≤ (C * N) ^ r := by
  obtain ⟨B, b, hB, hb, hpath⟩ := measure_walkCost_gt_le_of_useful F hU
  let M := max A B
  let d := min c b
  have hd : 0 < d := lt_min hc hb
  obtain ⟨C, hC, hmom⟩ := crude_moment_of_exp_tail (M := M) hd (add_pos hA hB) hr
  refine ⟨C, hC, ?_⟩
  intro L m hL hm q I f s hprices hzero
  dsimp only
  intro hcard htail
  let N := (m : ℝ) * (L : ℝ)
  let U := groupValue L m q I f s
  have hN : 1 ≤ N := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) (by exact_mod_cast hL)
  have hN₀ := zero_lt_one.trans_le hN
  obtain ⟨y₀, hy₀, hf₀⟩ := hzero
  obtain ⟨p, hp, hlen, hcost⟩ := exists_layeredProfile_le_horizontal_cost hL (m := m) q (y₀ - s)
  have hlen' : (p.length : ℝ) = N := by rw [hlen, Nat.cast_mul]
  have htest (ω : Config 1) : U ω ≤ (walkCost ω p : ℝ) := by
    have hmin := groupMin_le f (fun y => (layeredProfile L m q ω (y - s)).toReal) hy₀
    rw [hf₀, zero_add] at hmin
    refine hmin.trans ?_
    by_cases h : layeredProfile L m q ω (y₀ - s) = ⊥
    · rw [h, EReal.toReal_bot]
      exact NNReal.coe_nonneg _
    · exact EReal.toReal_le_toReal (hcost ω) h (EReal.coe_ne_top _)
  apply hmom P U (measurable_groupValue L m q I f s) N hN
  intro v hv
  let S (y : ℤ) := {ω : Config 1 | (layeredProfile L m q ω (y - s)).toReal < -(A * N + v)}
  let T := {ω : Config 1 | B * p.length + v < (walkCost ω p : ℝ)}
  have hsub : {ω | M * N + v < |U ω|} ⊆ T ∪ ⋃ y ∈ I, S y := by
    intro ω hω
    change M * N + v < |U ω| at hω
    rw [lt_abs] at hω
    rcases hω with h | h
    · left
      change B * (p.length : ℝ) + v < (walkCost ω p : ℝ)
      rw [hlen']
      have hBM : B * N + v ≤ M * N + v :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_right A B) hN₀.le) le_rfl
      exact (hBM.trans_lt h).trans_le (htest ω)
    · right
      obtain ⟨y, hy, heq⟩ := exists_eq_groupMin ⟨y₀, hy₀⟩ f
        (fun y => (layeredProfile L m q ω (y - s)).toReal)
      change U ω = f y + (layeredProfile L m q ω (y - s)).toReal at heq
      refine mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy, ?_⟩⟩
      change (layeredProfile L m q ω (y - s)).toReal < -(A * N + v)
      linarith only [heq, h, hprices y hy, mul_le_mul_of_nonneg_right (le_max_left A B) hN₀.le]
  have hlow : P (⋃ y ∈ I, S y) ≤ ENNReal.ofReal (A * Real.exp (-(d * v))) := by
    refine (measure_biUnion_finset_le I S).trans ?_
    calc
      _ ≤ ∑ _y ∈ I, ENNReal.ofReal (A * Real.exp (-(c * (N + v)))) :=
        Finset.sum_le_sum fun y _ => htail (y - s) v hv
      _ = ENNReal.ofReal ((I.card : ℝ) * (A * Real.exp (-(c * (N + v))))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
        (Nat.cast_nonneg _)]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [show -(c * (N + v)) = -(c * N) + -(c * v) by ring, Real.exp_add]
        calc
          _ = ((I.card : ℝ) * Real.exp (-(c * N))) * (A * Real.exp (-(c * v))) := by ring
          _ ≤ 1 * (A * Real.exp (-(d * v))) :=
            mul_le_mul hcard (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hv))) hA.le) (by positivity)
              zero_le_one
          _ = _ := one_mul _
  have hhigh : P T ≤ ENNReal.ofReal (B * Real.exp (-(d * v))) := by
    refine (hpath P hP p hp v hv).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hlen']
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (calc
      d * v ≤ b * v := mul_le_mul_of_nonneg_right (min_le_right _ _) hv
      _ ≤ b * (N + v) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hN₀.le) hb.le))) hB.le
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hhigh hlow).trans_eq
  ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, add_comm B A]

end FPPCurvature
