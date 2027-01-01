/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SecondDiff
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Lower.Same.Confinement
import LeanPool.FPPFluctuations.Curvature.Lower.Same.Core

/-! Common optimal endpoints and confinement for the pinned strip costs of p:same. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem same_pow_endpoint_on_good_event {n : ℕ} (hn : 2 ≤ n) (ω : Config 1)
    (μ : PtNorm 1) (t p lam : ℝ) {i j a : ℤ} (hij : i < j)
    (hgood : ω ∉
      ({ω | ∃ k : ℤ, (k = i ∨ k = j) ∧ ∃ y : ℤ,
        ((2 : ℕ) ^ (powEndpointDepth n - 3) : ℝ) < |(y : ℝ) - a| ∧
        powEndpointTime n ω k y - powEndpointTime n ω k a -
          p * ((y : ℝ) - a) + lam * |(y : ℝ) - a| ≤ 0} ∪
        {ω | let L : ℕ := powEndpointRadius n
             let l := a - (L : ℤ)
             let u := a + (L : ℤ)
             1 < powEndpointTime n ω i u - powEndpointTime n ω j u -
               (powEndpointTime n ω i l - powEndpointTime n ω j l)})) :
    ∃ y : ℤ,
      let f := fun y : ℤ => -(n * slopeCost μ t) - p * ((y : ℝ) - n * t) + lam * |(y : ℝ) - a|
      ((stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) + ↑(p * i + f y) =
        powPinCost μ n t p lam i a ω) ∧
      ((stripTime 0 n ω (vtx 0 j) (vtx n y) : EReal) + ↑(p * j + f y) ≤
        powPinCost μ n t p lam j a ω + 1) := by
  let L : ℕ := powEndpointRadius n
  let l := a - (L : ℤ)
  let u := a + (L : ℤ)
  have hL : ((2 : ℕ) ^ (powEndpointDepth n - 3) : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ))
      (Nat.sub_le (powEndpointDepth n) 3))
  apply pow_endpoint_exists_of_confined hn ω μ t p lam hij
    (show l ≤ a ∧ a ≤ u by dsimp [l, u]; omega)
  · intro k hk y hy
    have hdist : (L : ℝ) < |(y : ℝ) - a| := by
      rcases hy with hy | hy
      · have hh : (y : ℝ) < a - (L : ℝ) := by exact_mod_cast hy
        exact (show (L : ℝ) < -((y : ℝ) - a) by linarith only [hh]).trans_le (neg_le_abs _)
      · have hh : (a : ℝ) + (L : ℝ) < y := by exact_mod_cast hy
        exact (show (L : ℝ) < (y : ℝ) - a by linarith only [hh]).trans_le (le_abs_self _)
    exact (lt_of_not_ge (fun h => hgood (Or.inl ⟨k, hk, y, hL.trans_lt hdist, h⟩))).le
  · exact le_of_not_gt fun h => hgood (Or.inr h)

private theorem same_iInf_add_coe {ι : Sort*} (f : ι → EReal) (a : ℝ) :
    (⨅ i, f i + (a : EReal)) = (⨅ i, f i) + (a : EReal) := by
  refine le_antisymm ?_ (le_iInf fun i => add_le_add_left (iInf_le f i) _)
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot a)) (Or.inl (EReal.coe_ne_top a))).mp
  refine le_iInf fun i => ?_
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot a)) (Or.inl (EReal.coe_ne_top a))).mpr
  exact iInf_le _ i

private theorem same_pinCost_eq_iInf (n : ℕ) (p b₀ : ℝ) (k a : ℤ) (ω : Config 1) :
    pinCost n p b₀ k a ω =
      ⨅ y : ℤ, (stripTime 0 n ω (vtx 0 k) (vtx n y) : EReal) +
        ↑(-(p * ((y : ℝ) - k)) + (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a| - b₀) := by
  unfold pinCost termCost
  rw [sub_eq_add_neg, ← EReal.coe_neg, ← same_iInf_add_coe]
  exact iInf_congr fun y => by rw [add_assoc, ← EReal.coe_add, ← sub_eq_add_neg]

private theorem same_pinCost_shift (μ : PtNorm 1) (n : ℕ) (p b₀ : ℝ) (k a : ℤ)
    (ω : Config 1) :
    pinCost n p b₀ k a ω =
      powPinCost μ n 0 p (Real.log n ^ 3)⁻¹ k a ω + ↑(n * slopeCost μ 0 - b₀) := by
  rw [same_pinCost_eq_iInf]
  unfold powPinCost termCost
  rw [← same_iInf_add_coe]
  exact iInf_congr fun y => by
    rw [add_assoc, ← EReal.coe_add]
    apply congrArg (fun r : ℝ => (stripTime 0 n ω (vtx 0 k) (vtx n y) : EReal) + ↑r)
    ring

private theorem same_planar_endpoint_on_good_event {n : ℕ} (hn : 2 ≤ n) (ω : Config 1)
    (μ : PtNorm 1) (p b₀ : ℝ) {i j a : ℤ} (hij : i < j)
    (hgood : ω ∉
      ({ω | ∃ k : ℤ, (k = i ∨ k = j) ∧ ∃ y : ℤ,
        ((2 : ℕ) ^ (powEndpointDepth n - 3) : ℝ) < |(y : ℝ) - a| ∧
        powEndpointTime n ω k y - powEndpointTime n ω k a -
          p * ((y : ℝ) - a) + (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a| ≤ 0} ∪
        {ω | let L : ℕ := powEndpointRadius n
             let l := a - (L : ℤ)
             let u := a + (L : ℤ)
             1 < powEndpointTime n ω i u - powEndpointTime n ω j u -
               (powEndpointTime n ω i l - powEndpointTime n ω j l)})) :
    ∃ y : ℤ, let price : ℤ → ℤ → ℝ := fun k y =>
      -(p * ((y : ℝ) - k)) + (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a| - b₀
      (stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) + ↑(price i y) = pinCost n p b₀ i a ω ∧
      (stripTime 0 n ω (vtx 0 j) (vtx n y) : EReal) + ↑(price j y) ≤ pinCost n p b₀ j a ω + 1 := by
  obtain ⟨y, hi, hj⟩ := same_pow_endpoint_on_good_event hn ω μ 0 p (Real.log n ^ 3)⁻¹ hij hgood
  let f := fun y : ℤ => -(n * slopeCost μ 0) - p * ((y : ℝ) - n * 0) +
    (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a|
  let d : ℝ := n * slopeCost μ 0 - b₀
  let price := fun k y : ℤ => -(p * ((y : ℝ) - k)) + (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a| - b₀
  have he (k : ℤ) : price k y = p * k + f y + d := by dsimp [price, f, d]; ring
  refine ⟨y, ?_, ?_⟩
  · change (stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) + ↑(price i y) = _
    rw [he, EReal.coe_add, ← add_assoc, same_pinCost_shift μ]
    exact congrArg (· + (d : EReal)) hi
  · change (stripTime 0 n ω (vtx 0 j) (vtx n y) : EReal) + ↑(price j y) ≤ _
    rw [he, EReal.coe_add, ← add_assoc, same_pinCost_shift μ, add_right_comm _ (d : EReal)]
    exact add_le_add_left hj _

private theorem same_outside_optimizer_bad {n : ℕ} (hn : 2 ≤ n) (hnlog : 1 < Real.log n)
    (ω : Config 1) (p b₀ : ℝ) (i a y : ℤ)
    (hy : (⌈Real.log n ^ 16⌉₊ : ℝ) < |(y : ℝ) - a|)
    (hopt : (stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) +
      ↑(-(p * ((y : ℝ) - i)) + (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a| - b₀) =
        pinCost n p b₀ i a ω) :
    ((2 : ℕ) ^ (powEndpointDepth n - 3) : ℝ) < |(y : ℝ) - a| ∧
      powEndpointTime n ω i y - powEndpointTime n ω i a -
        p * ((y : ℝ) - a) + (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a| ≤ 0 := by
  refine ⟨(by exact_mod_cast same_radius_le_ceil hnlog : _ ≤ (⌈Real.log n ^ 16⌉₊ : ℝ)).trans_lt hy,
    ?_⟩
  have hh : pinCost n p b₀ i a ω ≤
      (stripTime 0 n ω (vtx 0 i) (vtx n a) : EReal) +
        ↑(-(p * ((a : ℝ) - i)) + (Real.log n ^ 3)⁻¹ * |(a : ℝ) - a| - b₀) := by
    rw [same_pinCost_eq_iInf]
    exact iInf_le _ a
  rw [← hopt, ← pow_endpoint_time_coe hn, ← pow_endpoint_time_coe hn, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff, sub_self, abs_zero, mul_zero] at hh
  linarith only [hh]

/-- The uniform common endpoint and exact confinement window of p:same (pl:1562–1593). -/
theorem common_endpoint_of_useful_of_inputs
    (h_measure_stripTime_gt_passageTime_add_le_of_useful :
      ∀ (F : Measure ℝ≥0)
          [IsProbabilityMeasure F] (_hU : UsefulLaw F) (P : Measure (Config 1))
          [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P
            μ)
          (κ : ℝ) (_hκ : 0 < κ),
          ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, ∃ Cq : ℝ, 0 < Cq ∧ ∀ n : ℕ, 2 ≤ n → ∀ a i z : ℤ,
            |deriv (slopeCost μ) (((z : ℝ) - i) / n)| ≤ μ.val (pt2 0 1) - κ →
              P {ω | (passageTime ω (vtx a i) (vtx (a + n) z) : ℝ≥0∞) +
                    ENNReal.ofReal (C * Real.log n ^ C) <
                  stripTime a (a + n) ω (vtx a i) (vtx (a + n) z)} ≤
                ENNReal.ofReal (Cq * (n : ℝ) ^ (-q)))
    (h_secondDiff_le_rpow_and_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0)
          [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1))
            [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
          (_hε' : ε < 1 / 2),
          (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
            secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)) ∧
          IsC1HolderOnCircle μ (1 / 2 - ε) ∧
          (∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t) ∧
          ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
            |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (h_integral_sq_sub_corLinearExit_le_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
          (κ : ℝ) (_hκ : 0 < κ),
          ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
            ∀ q : ℝ, |q| ≤ corVertical μ k - κ → ∀ i j : ℤ,
              (∀ᵐ ω ∂P, ∃ u v : ℝ,
                corLinearExit k N q i ω = (u : EReal) ∧ corLinearExit k N q j ω = (v : EReal)) ∧
              Integrable (fun ω => ((corLinearExit k N q i ω).toReal -
                (corLinearExit k N q j ω).toReal) ^ 2) P ∧
              (∫ ω, ((corLinearExit k N q i ω).toReal -
                (corLinearExit k N q j ω).toReal) ^ 2 ∂P) ≤ C * |(i : ℝ) - j|)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (c₀ C₀ κ : ℝ) (hc₀ : 0 < c₀) (_hC₀ : 0 < C₀) (hκ : 0 < κ) :
    ∀ θ : ℝ, 0 < θ → ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∀ (l : ℝ) (a₀ : ℤ) (p b₀ : ℝ),
        (n : ℝ) ^ c₀ ≤ l → l ≤ C₀ * n → |(a₀ : ℝ)| ≤ C₀ * n →
        |p| ≤ μ.val (pt2 0 1) - 2 * κ →
        (∀ y : ℝ, |y - a₀| ≤ 3 * l →
          |deriv (slopeCost μ) (y / n) - p| ≤ (Real.log n ^ 40)⁻¹) →
        ∀ i j a : ℤ, -l ≤ i → i < j → j ≤ l → |(a : ℝ) - a₀| ≤ l →
          let price : ℤ → ℤ → ℝ := fun k y =>
            -(p * ((y : ℝ) - k)) + (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a| - b₀
          P {ω | ¬ ∃ y : ℤ,
              (stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) + ↑(price i y) =
                pinCost n p b₀ i a ω ∧
              (stripTime 0 n ω (vtx 0 j) (vtx n y) : EReal) + ↑(price j y) ≤
                pinCost n p b₀ j a ω + 1} ≤ ENNReal.ofReal θ ∧
          P {ω | ∃ y : ℤ, (⌈Real.log n ^ 16⌉₊ : ℝ) < |(y : ℝ) - a| ∧
              (stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) + ↑(price i y) =
                pinCost n p b₀ i a ω} ≤ ENNReal.ofReal θ := by
  obtain ⟨lam₀, hlam₀, _, hcore⟩ := same_bad_events_of_inputs
    h_measure_stripTime_gt_passageTime_add_le_of_useful h_secondDiff_le_rpow_and_isC1HolderOnCircle
    h_integral_sq_sub_corLinearExit_le_of_useful F hU P hP μ hμ (κ / 2) (half_pos hκ)
  intro θ hθ
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := Real.tendsto_log_atTop.comp hn
  have hLam := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp hl).eventually
    (eventually_le_nhds hlam₀)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hcore θ hθ).and
    ((hl.eventually_gt_atTop 1).and (hLam.and (pow_endpoint_eventually_radius c₀ hc₀ 1 one_pos))))
  refine ⟨max N 2, le_max_right _ _, ?_⟩
  intro n hnN l a₀ p b₀ hln _ _ hp hder i j a hi hij hj ha
  obtain ⟨⟨hn₂, hbad⟩, hnlog, hLamn, hL⟩ := hN n ((le_max_left _ _).trans hnN)
  let lam := (Real.log n ^ (3 : ℕ))⁻¹
  have hlog₀ : 0 ≤ Real.log n := (zero_lt_one.trans hnlog).le
  have hpow (m : ℕ) : (Real.log n) ^ (-(m : ℝ)) = (Real.log n ^ m)⁻¹ := by
    rw [Real.rpow_neg hlog₀, Real.rpow_natCast]
  rw [one_mul] at hL
  have hLammax : lam ≤ lam₀ := by
    change Real.log n ^ (-3 : ℝ) ≤ lam₀ at hLamn
    rwa [show (-3 : ℝ) = -(3 : ℕ) by norm_num, hpow 3] at hLamn
  have hLammin : (Real.log n) ^ (-4 : ℝ) ≤ lam := by
    rw [show (-4 : ℝ) = -(4 : ℕ) by norm_num, hpow 4]
    exact inv_anti₀ (pow_pos (zero_lt_one.trans hnlog) _)
      (pow_le_pow_right₀ hnlog.le (by decide : 3 ≤ 4))
  have hslope (k y : ℤ) (hk : k = i ∨ k = j) (hy : |(y : ℝ) - a| ≤ powEndpointRadius n) :
      |deriv (slopeCost μ) (((y : ℝ) - k) / n) - p| ≤ (Real.log n) ^ (-40 : ℝ) := by
    have habs : |(k : ℝ)| ≤ l := by
      have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij.le
      rcases hk with hk | hk
      · rw [hk]
        exact abs_le.mpr ⟨hi, hij'.trans hj⟩
      · rw [hk]
        exact abs_le.mpr ⟨hi.trans hij', hj⟩
    have ht := abs_sub_le (y : ℝ) a a₀
    have ht' := abs_sub ((y : ℝ) - a₀) (k : ℝ)
    rw [show (y : ℝ) - a₀ - k = (y : ℝ) - k - a₀ by ring] at ht'
    have h := hder ((y : ℝ) - k) (by linarith only [ht, ht', habs, hy, ha, hL, hln])
    rwa [show (-40 : ℝ) = -(40 : ℕ) by norm_num, hpow 40]
  have h := hbad i j a p lam hij (by linarith only [hp]) hLammin hLammax hslope
  constructor
  · refine (measure_mono ?_).trans h
    intro ω hω
    by_contra hb
    exact hω (same_planar_endpoint_on_good_event hn₂ ω μ p b₀ hij hb)
  · refine (measure_mono ?_).trans h
    rintro ω ⟨y, hy, hopt⟩
    obtain ⟨hdist, hcost⟩ := same_outside_optimizer_bad hn₂ hnlog ω p b₀ i a y hy hopt
    exact Or.inl ⟨i, Or.inl rfl, y, hdist, hcost⟩

/-- The sequence form of the common endpoint estimate with a variable pin penalty. -/
theorem pow_common_endpoint_of_useful_of_inputs
    (h_measure_stripTime_gt_passageTime_add_le_of_useful :
      ∀ (F : Measure ℝ≥0)
          [IsProbabilityMeasure F] (_hU : UsefulLaw F) (P : Measure (Config 1))
          [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P
            μ)
          (κ : ℝ) (_hκ : 0 < κ),
          ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, ∃ Cq : ℝ, 0 < Cq ∧ ∀ n : ℕ, 2 ≤ n → ∀ a i z : ℤ,
            |deriv (slopeCost μ) (((z : ℝ) - i) / n)| ≤ μ.val (pt2 0 1) - κ →
              P {ω | (passageTime ω (vtx a i) (vtx (a + n) z) : ℝ≥0∞) +
                    ENNReal.ofReal (C * Real.log n ^ C) <
                  stripTime a (a + n) ω (vtx a i) (vtx (a + n) z)} ≤
                ENNReal.ofReal (Cq * (n : ℝ) ^ (-q)))
    (h_secondDiff_le_rpow_and_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0)
          [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1))
            [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
          (_hε' : ε < 1 / 2),
          (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
            secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)) ∧
          IsC1HolderOnCircle μ (1 / 2 - ε) ∧
          (∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t) ∧
          ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
            |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (h_integral_sq_sub_corLinearExit_le_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
          (κ : ℝ) (_hκ : 0 < κ),
          ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
            ∀ q : ℝ, |q| ≤ corVertical μ k - κ → ∀ i j : ℤ,
              (∀ᵐ ω ∂P, ∃ u v : ℝ,
                corLinearExit k N q i ω = (u : EReal) ∧ corLinearExit k N q j ω = (v : EReal)) ∧
              Integrable (fun ω => ((corLinearExit k N q i ω).toReal -
                (corLinearExit k N q j ω).toReal) ^ 2) P ∧
              (∫ ω, ((corLinearExit k N q i ω).toReal -
                (corLinearExit k N q j ω).toReal) ^ 2 ∂P) ≤ C * |(i : ℝ) - j|)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (T : ℝ)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ lam₀ ≤ κ ∧ ∀ c₀ : ℝ, 0 < c₀ →
      ∀ (t w p lam : ℕ → ℝ) (i j a : ℕ → ℤ),
      Tendsto (fun n => w n / n) atTop (𝓝 0) →
      (∀ᶠ n in atTop, |t n| ≤ T ∧ (n : ℝ) ^ c₀ ≤ w n ∧
        |p n| ≤ μ.val (pt2 0 1) - 4 * κ ∧
        (Real.log n) ^ (-4 : ℝ) ≤ lam n ∧ lam n ≤ lam₀ ∧
        |(i n : ℝ)| ≤ w n / 8 ∧ |(j n : ℝ)| ≤ w n / 8 ∧
        i n < j n ∧ |(a n : ℝ) - n * t n| ≤ w n / 8 ∧
        (∀ u : ℝ, |u| ≤ w n / (2 * n) →
          |deriv (slopeCost μ) (t n + u) - p n| ≤ (Real.log n) ^ (-50 : ℝ))) →
      Tendsto (fun n => P {ω | ¬ ∃ y : ℤ,
        let f := fun y : ℤ => -(n * slopeCost μ (t n)) - p n * ((y : ℝ) - n * t n) +
          lam n * |(y : ℝ) - a n|
        ((stripTime 0 n ω (vtx 0 (i n)) (vtx n y) : EReal) + ↑(p n * i n + f y) =
          powPinCost μ n (t n) (p n) (lam n) (i n) (a n) ω) ∧
        ((stripTime 0 n ω (vtx 0 (j n)) (vtx n y) : EReal) + ↑(p n * j n + f y) ≤
          powPinCost μ n (t n) (p n) (lam n) (j n) (a n) ω + 1)}) atTop (𝓝 0) := by
  obtain ⟨lam₀, hlam₀, hlamκ, hcore⟩ := same_bad_events_of_inputs
    h_measure_stripTime_gt_passageTime_add_le_of_useful h_secondDiff_le_rpow_and_isC1HolderOnCircle
    h_integral_sq_sub_corLinearExit_le_of_useful F hU P hP μ hμ κ hκ
  refine ⟨lam₀, hlam₀, hlamκ, ?_⟩
  intro c₀ hc₀ t w p lam i j a _ hprem
  apply tendsto_order.mpr
  refine ⟨fun x hx => (not_lt_of_ge bot_le hx).elim, fun x hx => ?_⟩
  obtain ⟨θ, _, hθ, hθx⟩ := ENNReal.lt_iff_exists_real_btwn.mp (show 0 < x from hx)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hθpos : 0 < θ := ENNReal.ofReal_pos.mp hθ
  filter_upwards [hcore θ hθpos, hprem, hl.eventually_ge_atTop 1,
    pow_endpoint_eventually_radius c₀ hc₀ 8 (by norm_num)] with n hc hprem hlog hr
  obtain ⟨_, hwn, hp, hlam, hlam₁, hi, hj, hij, ha, hder⟩ := hprem
  have hn₂ := hc.1
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hshift (k y : ℤ) (hk : k = i n ∨ k = j n) (hy : |(y : ℝ) - a n| ≤ powEndpointRadius n) :
      |deriv (slopeCost μ) (((y : ℝ) - k) / n) - p n| ≤ (Real.log n) ^ (-40 : ℝ) := by
    have hk' : |(k : ℝ)| ≤ w n / 8 := by rcases hk with rfl | rfl <;> assumption
    have hya := abs_sub_le (y : ℝ) (a n : ℝ) (n * t n)
    have hxy := abs_sub ((y : ℝ) - n * t n) (k : ℝ)
    rw [show (y : ℝ) - n * t n - k = (y : ℝ) - k - n * t n by ring] at hxy
    have hz : |(y : ℝ) - k - n * t n| ≤ w n / 2 :=
      hxy.trans (by linarith only [hya, hy, ha, hk', hr, hwn, abs_nonneg ((y : ℝ) - a n)])
    have hu : |((y : ℝ) - k) / n - t n| ≤ w n / (2 * n) := by
      rw [div_sub', abs_div, abs_of_pos hn₀, show w n / (2 * n) = (w n / 2) / n by rw [div_div]]
      · exact div_le_div_of_nonneg_right hz hn₀.le
      · exact hn₀.ne'
    have hh := hder _ hu
    rw [add_sub_cancel] at hh
    exact hh.trans (Real.rpow_le_rpow_of_exponent_le hlog (by norm_num))
  have h := hc.2 (i n) (j n) (a n) (p n) (lam n) hij hp hlam hlam₁ hshift
  refine ((measure_mono ?_).trans h).trans_lt hθx
  intro ω hω
  by_contra hb
  exact hω (same_pow_endpoint_on_good_event hn₂ ω μ (t n) (p n) (lam n) hij hb)

end FPPCurvature
