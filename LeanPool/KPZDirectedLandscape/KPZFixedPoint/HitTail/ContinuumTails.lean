/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitTail.HitMass
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryHit.GaussianHit
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.CompactContinuum
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.FactorLp
import Mathlib.MeasureTheory.Integral.Pi

/-! Continuum moments on the fixed reflected Gaussian grid. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem packedHitTail_grid_success (g : FiniteWedge) (z : ℝ) (w : g.sites → ℝ)
    {S β : ℝ} (hh : rootLeftFirstHit g z w = some (S, β)) :
    ∃ j : g.sites, j.val ≤ 0 ∧ S = -j.val ∧
      β = z + gridBrownian g.sites w j ∧ β ≤ g.height j := by
  classical
  unfold rootLeftFirstHit at hh
  rw [Option.map_eq_some_iff] at hh
  obtain ⟨j, hj, he⟩ := hh
  have hm := ((packed_sort_head_eq_some (ι := OrderDual g.sites) _ j).mp hj).1
  obtain ⟨_, hL, hβ⟩ := Finset.mem_filter.mp hm
  cases he
  exact ⟨j, hL, rfl, rfl, hβ⟩

private noncomputable def packedHitTail_gaussianMax (J : Finset ℝ) (w : J → ℝ) : ℝ :=
  ∑ j : J, |w j|

private theorem packedHitTail_gaussianMax_measurable (J : Finset ℝ) :
    Measurable (packedHitTail_gaussianMax J) :=
  Finset.measurable_sum _ fun j _ => (continuous_abs.measurable.comp (measurable_pi_apply j))

private theorem packedHitTail_grid_le_max (J : Finset ℝ) (w : J → ℝ) (j : J) :
    |gridBrownian J w j| ≤ packedHitTail_gaussianMax J w := by
  classical
  unfold gridBrownian packedHitTail_gaussianMax
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs <;> simp [abs_nonneg]

private theorem packedHitTail_gaussianMax_integrable (J : Finset ℝ) (θ : ℝ) :
    Integrable (fun w => Real.exp (θ * packedHitTail_gaussianMax J w)) (gridGaussian J) := by
  unfold gridGaussian
  simp only [packedHitTail_gaussianMax, Finset.mul_sum, Real.exp_sum]
  apply Integrable.fintype_prod (f := fun (_ : J) (x : ℝ) => Real.exp (θ * |x|))
  intro j
  have hp := integrable_exp_mul_gaussianReal (μ := 0) (v := gridIncrementVariance J j) θ
  have hn := integrable_exp_mul_gaussianReal (μ := 0) (v := gridIncrementVariance J j) (-θ)
  apply (hp.add hn).mono' ((Real.continuous_exp.comp
    (continuous_const.mul continuous_abs)).measurable.aestronglyMeasurable)
  filter_upwards with x
  change ‖Real.exp (θ * |x|)‖ ≤ Real.exp (θ * x) + Real.exp (-θ * x)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)

private noncomputable def packedHitTail_continuumEnv (a : ℝ) (p : HitPoint) : ℝ :=
  Real.exp (a * p.1) * Real.exp (a * p.2.2)

private theorem packedHitTail_continuumEnv_measurable (a : ℝ) :
    Measurable (packedHitTail_continuumEnv a) :=
  (Real.continuous_exp.measurable.comp (measurable_fst.const_mul _)).mul
    (Real.continuous_exp.measurable.comp ((measurable_snd.comp measurable_snd).const_mul _))

private theorem packedHitTail_grid_time_height (g : FiniteWedge) (z : ℝ) (w : g.sites → ℝ)
    {S β : ℝ} (hh : rootLeftFirstHit g z w = some (S, β)) :
    |S| ≤ ∑ j : g.sites, |j.val| ∧ β ≤ ∑ j : g.sites, |g.height j| ∧
      z ≤ (∑ j : g.sites, |g.height j|) + packedHitTail_gaussianMax g.sites w := by
  obtain ⟨j, _, hS, hβ, hb⟩ := packedHitTail_grid_success g z w hh
  have hB := (hb.trans (le_abs_self _)).trans (Finset.single_le_sum
    (f := fun i : g.sites => |g.height i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  refine ⟨?_, hB, ?_⟩
  · rw [hS, abs_neg]
    exact Finset.single_le_sum (f := fun i : g.sites => |i.val|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  · have hm := (neg_abs_le (gridBrownian g.sites w j)).trans'
      (neg_le_neg (packedHitTail_grid_le_max g.sites w j))
    linarith only [hm, hB, hβ]

private theorem packedHitTail_continuum_env_integral (g : FiniteWedge)
    {a : ℝ} (ha : 1 < a) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
      (∫⁻ p, ENNReal.ofReal (hitTailWeight p * packedHitTail_continuumEnv a p)
        ∂hitPointMeasure (gridGaussian g.sites) (rootLeftFirstHit g)) ≤ C := by
  let T := ∑ j : g.sites, |j.val|
  let B := ∑ j : g.sites, |g.height j|
  let M := packedHitTail_gaussianMax g.sites
  let θ := 2 * a + 1
  let Q := ENNReal.ofReal (Real.exp ((a + 1) * B + T))
  let C₀ := Q * ENNReal.ofReal ((a - 1)⁻¹ + Real.exp (θ * B) / θ)
  have hM0 (w) : 0 ≤ M w := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hx : (∫⁻ w, ENNReal.ofReal (Real.exp (θ * M w)) ∂gridGaussian g.sites) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => Real.exp_nonneg _)).mp
      (packedHitTail_gaussianMax_integrable g.sites θ).2
  refine ⟨C₀ * (∫⁻ w, ENNReal.ofReal (Real.exp (θ * M w)) ∂gridGaussian g.sites),
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hx, ?_⟩
  apply packedHitTail_bound_hitPoint (gridGaussian g.sites) (rootLeftFirstHit g)
    (measurable_rootLeftFirstHit_output g)
    (hitTailWeight_measurable.mul (packedHitTail_continuumEnv_measurable a))
    (packedHitTail_anchor_prod (gridGaussian g.sites)
      (packedHitTail_gaussianMax_measurable g.sites) hM0 ha B (q := Q))
  rintro z w ⟨S, β⟩ hh
  obtain ⟨hS, hβ, hz⟩ := packedHitTail_grid_time_height g z w hh
  rw [indicator_of_mem (show (z, w) ∈ {p : ℝ × (g.sites → ℝ) | p.1 ≤ B + M p.2} from hz)]
  dsimp only [Q]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  unfold hitTailWeight packedHitTail_continuumEnv packedHitTail_anchor
  dsimp only [Pi.mul_apply]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb := packedHitTail_height_weight ha.le hB hβ
  have hz' : a * z ≤ a * min z 0 + 2 * a * max z 0 := by
    rcases le_total z 0 with hz | hz
    · simp [min_eq_left hz, max_eq_right hz]
    · rw [min_eq_right hz, max_eq_left hz, mul_zero, zero_add]
      nlinarith only [mul_nonneg (show 0 ≤ a by linarith) hz]
  linarith only [hS, hb, hz']

private theorem packedHitTail_continuum_entries {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ a : ℝ, 1 < a ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ p : HitPoint, |p.2.1| ≤ T →
      (∀ v ∈ Fredholm.thresholdSet b,
        |continuumFreeFactor h r ξ p.1 v| ≤
          K * Real.exp (a * p.1) * Real.exp (-a * (v.2 - b v.1)) / packedConjugatingWeight ξ v) ∧
      (∀ u ∈ Fredholm.thresholdSet b,
        |continuumHittingFactor h r ξ p u| ≤
          K * Real.exp (a * p.2.2) * Real.exp (-a * (u.2 - b u.1)) * packedConjugatingWeight ξ u)
            := by
  let X := T + ∑ i, |ξ i + h.time 0|
  let Z := ∑ i, |b i|
  have hX : 0 ≤ X := add_nonneg hT (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  let a := 2 + (X + 1) / r.val
  have ha : 1 < a := by
    have := div_pos (show 0 < X + 1 by linarith) r.property
    dsimp [a]
    linarith
  have hax : X < r.val * a := by
    dsimp [a]
    rw [mul_add, mul_div_cancel₀ _ r.property.ne']
    linarith only [r.property, mul_pos r.property (show (0 : ℝ) < 2 by norm_num)]
  obtain ⟨A, hA, hAiry⟩ := packedFactors_uniform_airy_bound r X a (by linarith) hax
  let K := A * Real.exp (a * Z)
  refine ⟨a, ha, K, mul_nonneg hA (Real.exp_nonneg _), ?_⟩
  intro p hS
  have hξ (i : Fin m) : |ξ i + h.time 0| ≤ ∑ j, |ξ j + h.time 0| :=
    Finset.single_le_sum (f := fun j => |ξ j + h.time 0|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hker (u : Fin m × ℝ) (x z : ℝ) (hx : |x| ≤ X) :
      |airyKernel r x z u.2| ≤ K * Real.exp (a * z) * Real.exp (-a * (u.2 - b u.1)) := by
    have hb : -b u.1 ≤ Z := (neg_le_abs _).trans
      (Finset.single_le_sum (f := fun j => |b j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ u.1))
    refine (hAiry x z u.2 hx).trans ?_
    dsimp only [K]
    rw [mul_assoc A, mul_assoc A, ← Real.exp_add, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ a)])) hA
  constructor
  · intro v _
    rw [continuumFreeFactor, abs_div, abs_of_pos (packedConjugatingWeight_pos ξ v)]
    exact div_le_div_of_nonneg_right (hker v _ _ ((hξ v.1).trans (le_add_of_nonneg_left hT)))
      (packedConjugatingWeight_pos ξ v).le
  · intro u _
    have hx : |-(ξ u.1 + h.time 0) - p.2.1| ≤ X := by
      exact (abs_sub _ _).trans (by rw [abs_neg]; exact add_le_add (hξ u.1) hS |>.trans_eq (add_comm
        _ _))
    rw [continuumHittingFactor, abs_mul, abs_of_pos (packedConjugatingWeight_pos ξ u), mul_comm]
    exact mul_le_mul_of_nonneg_right (hker u _ _ hx) (packedConjugatingWeight_pos ξ u).le

theorem packedHitTail_continuum_moments {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (Integrable (fun p => hitTailWeight p * continuumHitNorm h r ξ b p) (continuumHitMeasure h) ∧
        (∫ p, hitTailWeight p * continuumHitNorm h r ξ b p ∂continuumHitMeasure h) ≤ C) ∧
      ∀ u ∈ Fredholm.thresholdSet b, ∀ v ∈ Fredholm.thresholdSet b,
        let F := fun p : HitPoint => |continuumHittingFactor h r ξ p u *
          continuumFreeFactor h r ξ p.1 v|
        Integrable (fun p => hitTailWeight p * F p) (continuumHitMeasure h) ∧
        (∫ p, hitTailWeight p * F p ∂continuumHitMeasure h) ≤
          C * packedConjugatingWeight ξ u / packedConjugatingWeight ξ v := by
  let g := packedReflectionWedge h (h.time 0)
  let T := ∑ j : g.sites, |j.val|
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨a, ha, K, hK, hF⟩ := packedHitTail_continuum_entries h r ξ b hT
  obtain ⟨M, hM, hE⟩ := packedHitTail_continuum_env_integral g ha
  let μ := fredholmMeasure b
  let Q := factorL2 μ (packedFactorsEnvelope b a)
  let L := K * (1 + Q)
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hL : 0 ≤ L := mul_nonneg hK (by linarith)
  have hKL : K ≤ L := le_mul_of_one_le_right hK (by linarith)
  let ν := gridGaussian g.sites
  let H := rootLeftFirstHit g
  refine ⟨L ^ 2 * M.toReal, by positivity, ?_, ?_⟩
  · apply packedHitTail_mass_integrate ν H (measurable_rootLeftFirstHit_output g)
      (packedHitTail_continuumEnv_measurable a) (packedHitTail_continuum_norm_measurable h r ξ b)
      (fun p => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hM (sq_nonneg L) hE
    intro z w q hq
    let p : HitPoint := (z, q)
    have hS : |p.2.1| ≤ T := (packedHitTail_grid_time_height g z w hq).1
    obtain ⟨hF, hG⟩ := hF p hS
    have he (v : Fin m × ℝ) : 0 ≤ (K * Real.exp (a * z)) * Real.exp (-a * (v.2 - b v.1)) :=
      by positivity
    have hf (v) (hv : v ∈ Fredholm.thresholdSet b) :
        |continuumFreeFactor h r ξ z v| ≤ (K * Real.exp (a * z)) * packedFactorsEnvelope b a v := by
      unfold packedFactorsEnvelope
      rw [← mul_assoc]
      exact ((hF v hv).trans (div_le_self (he v) (packedConjugatingWeight_one_le ξ v))).trans
        (le_mul_of_one_le_right (he v) ((packedConjugatingWeight_one_le ξ v).trans
          (packedFactors_weight_le ξ v)))
    have hg (u) (hu : u ∈ Fredholm.thresholdSet b) :
        |continuumHittingFactor h r ξ p u| ≤
          (K * Real.exp (a * q.2)) * packedFactorsEnvelope b a u := by
      unfold packedFactorsEnvelope
      rw [← mul_assoc]
      exact (hG u hu).trans (mul_le_mul_of_nonneg_left (packedFactors_weight_le ξ u) (by
        positivity))
    obtain ⟨_, hFn⟩ := packedFactors_norm_of_bound b (by linarith : 0 < a) (by positivity)
      (continuumFreeFactor_measurable h r ξ z) hf
    obtain ⟨_, hGn⟩ := packedFactors_norm_of_bound b (by linarith : 0 < a) (by positivity)
      (continuumHittingFactor_measurable h r ξ p) hg
    have hLQ : K * Q ≤ L := mul_le_mul_of_nonneg_left (by linarith) hK
    have hf' : factorL2 μ (continuumFreeFactor h r ξ z) ≤ L * Real.exp (a * z) :=
      hFn.trans (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hLQ (Real.exp_nonneg _))
    have hg' : factorL2 μ (continuumHittingFactor h r ξ p) ≤ L * Real.exp (a * q.2) :=
      hGn.trans (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hLQ (Real.exp_nonneg _))
    exact packedHitTail_product_bound (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hf' hg'
  · intro u hu v hv
    let P := packedConjugatingWeight ξ
    have hp := packedConjugatingWeight_pos ξ u
    have hq := packedConjugatingWeight_pos ξ v
    let E (p : HitPoint) := continuumHittingFactor h r ξ p u * continuumFreeFactor h r ξ p.1 v
    have hm : Measurable E :=
      packedHitTail_eval_measurable (continuumHittingFactor h r ξ) (continuumFreeFactor h r ξ)
        (packedHitTail_continuum_hit_joint h r ξ) (packedHitTail_continuum_free_joint h r ξ) u v
    have hj := packedHitTail_mass_integrate ν H (measurable_rootLeftFirstHit_output g)
      (packedHitTail_continuumEnv_measurable a) hm.norm (fun p => norm_nonneg (E p))
      hM (show 0 ≤ L ^ 2 * (P u / P v) from mul_nonneg (sq_nonneg _) (div_nonneg hp.le hq.le)) hE
      (by
        intro z w q' hh
        obtain ⟨hS, _, _⟩ := packedHitTail_grid_time_height g z w hh
        obtain ⟨hfree, hhit⟩ := hF (z, q') hS
        have h1 (t : Fin m × ℝ) (ht : t ∈ Fredholm.thresholdSet b) :
            Real.exp (-a * (t.2 - b t.1)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
            (sub_nonneg.mpr (le_of_lt ht)))
        have hKexp (x : ℝ) : K * Real.exp (a * x) ≤ L * Real.exp (a * x) :=
          mul_le_mul_of_nonneg_right hKL (Real.exp_nonneg _)
        rw [Real.norm_eq_abs]
        exact packedHitTail_eval_bound
          ((hfree v hv).trans (div_le_div_of_nonneg_right
            ((mul_le_of_le_one_right (by positivity) (h1 v hv)).trans (hKexp z)) hq.le))
          ((hhit u hu).trans (mul_le_mul_of_nonneg_right
            ((mul_le_of_le_one_right (by positivity) (h1 u hu)).trans (hKexp q'.2)) hp.le)))
    rw [show L ^ 2 * (P u / P v) * M.toReal = L ^ 2 * M.toReal * P u / P v by ring] at hj
    simpa only [Real.norm_eq_abs, E, ν, H, P, g, continuumHitMeasure] using hj

end KPZDirectedLandscape.KPZFixedPoint
