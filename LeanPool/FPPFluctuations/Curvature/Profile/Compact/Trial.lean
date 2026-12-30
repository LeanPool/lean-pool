/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Algebra.Order.Round
import LeanPool.FPPFluctuations.Curvature.Profile.Compact.Geometry
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Free and strip negative trials, with bounded changes in rounding (pl:2497–2502). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

private theorem trial_measure_transfer (P : Measure (Config 1)) (A B G : Set (Config 1))
    {c : ℝ} (hc : 0 < c) (hA : ENNReal.ofReal c ≤ P A)
    (hB : P B ≤ ENNReal.ofReal (c / 2)) (hsub : A \ B ⊆ G) :
    ENNReal.ofReal (c / 2) ≤ P G := by
  have hcover : P A ≤ P (A \ B) + P B :=
    tsub_le_iff_right.mp (le_measure_sdiff (μ := P))
  have hmass := (hA.trans hcover).trans (add_le_add (measure_mono hsub) hB)
  have heq : ENNReal.ofReal c = ENNReal.ofReal (c / 2) + ENNReal.ofReal (c / 2) := by
    rw [← ENNReal.ofReal_add (half_pos hc).le (half_pos hc).le]
    congr 1
    ring
  rw [heq] at hmass
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hmass

private theorem trial_exists_scale_budget (μ : PtNorm 1) {k α : ℝ} (hk : 0 < k) (hα : 0 < α)
    (hg : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ n : ℕ, 1 ≤ n → k * (n : ℝ) ^ (1 / 4 : ℝ) ≤ scaleR μ n t)
    (D : ℝ) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ n : ℕ, N ≤ n → D ≤ α * scaleR μ n t := by
  have hlim := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (D / (α * k)))
  refine ⟨max N₀ (max 1 N), le_max_left .., fun t ht n hn => ?_⟩
  have hn₁ : 1 ≤ n := (le_max_left 1 N).trans ((le_max_right N₀ _).trans hn)
  have hn₂ : N ≤ n := (le_max_right 1 N).trans ((le_max_right N₀ _).trans hn)
  calc
    D ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (α * k) := (div_le_iff₀ (mul_pos hα hk)).mp (hN n hn₂)
    _ = α * (k * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ ≤ α * scaleR μ n t := mul_le_mul_of_nonneg_left (hg t ht n hn₁) hα.le

private theorem trial_add_round_error (a : ℤ) (t h : ℝ) (n : ℕ) :
    |(round (t * (a + (n : ℝ)) + h) : ℝ) -
        ((round ((n : ℝ) * t) : ℝ) + (round (t * a + h) : ℝ))| ≤ 2 := by
  have h₁ := abs_sub_round (t * (a + (n : ℝ)) + h)
  have h₂ := abs_sub_round ((n : ℝ) * t)
  have h₃ := abs_sub_round (t * a + h)
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h₁).1, (abs_le.mp h₁).2, (abs_le.mp h₂).1,
    (abs_le.mp h₂).2, (abs_le.mp h₃).1, (abs_le.mp h₃).2,
    show t * (a + (n : ℝ)) + h = (n : ℝ) * t + (t * a + h) by ring]

private theorem trial_free_transfer (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    {η k : ℝ} (hη : 0 < η) (hk : 0 < k) {N₀ : ℕ}
    (hneg : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ n : ℕ, N₀ ≤ n →
      ENNReal.ofReal η ≤ P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
        n * slopeCost μ t - η * scaleR μ n t})
    (hg : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ n : ℕ, 1 ≤ n → k * (n : ℝ) ^ (1 / 4 : ℝ) ≤ scaleR μ n t)
    (R : ℕ) :
    ∃ N : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, N ≤ s → ∀ a : ℤ,
      ∀ h : ℝ, ∀ x y : Vertex 1, |x.1 - a| ≤ R → |x.2 0 - round (t * a + h)| ≤ R →
        |y.1 - (a + s)| ≤ R → |y.2 0 - round (t * (a + s) + h)| ≤ R →
        ENNReal.ofReal (η / 2) ≤ P {ω | (passageTime ω x y : ℝ) -
          tangentLine μ t (deriv (slopeCost μ) t) (y - x) < -((η / 2) * scaleR μ s t)} := by
  obtain ⟨C, c, hC, hc, hpaths⟩ := measure_walkCost_gt_le F hU.exp_moment
  have hlim := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hc)).const_mul C
  obtain ⟨H, hH⟩ := eventually_atTop.mp
    ((show Tendsto _ _ (𝓝 (0 : ℝ)) by simpa only [mul_zero] using hlim).eventually
      (eventually_le_nhds (show 0 < η / 4 by positivity)))
  let E := C * (2 * (R : ℝ) + 4) + max H 0
  let L := μ.val (pt2 0 1)
  let J := slopeCost μ 0 + 4 * L
  have hL : 0 ≤ L := apply_nonneg _ _
  have hJ : 0 ≤ J := add_nonneg (apply_nonneg _ _) (mul_nonneg (by norm_num) hL)
  have hclose (u v : Vertex 1) (huv : (l1Norm (v - u) : ℝ) ≤ 2 * R + 2) :
      P {ω | E < (passageTime ω u v : ℝ)} ≤ ENNReal.ofReal (η / 4) := by
    obtain ⟨γ, hγ, hlen⟩ := compact_exists_short_path u v
    have hlen' : (γ.length : ℝ) ≤ 2 * R + 4 := by
      have hh : (γ.length : ℝ) ≤ (l1Norm (v - u) : ℝ) + 2 := by exact_mod_cast hlen
      linarith only [hh, huv]
    have hthr : C * γ.length + max H 0 ≤ E :=
      add_le_add_left (mul_le_mul_of_nonneg_left hlen' hC.le) _
    refine (measure_mono (show {ω | E < (passageTime ω u v : ℝ)} ⊆
      {ω | C * γ.length + max H 0 < (walkCost ω γ : ℝ)} from fun ω hw => ?_)).trans
      ((hpaths P hP γ hγ.isTrail _ (le_max_right ..)).trans (ENNReal.ofReal_le_ofReal ?_))
    · exact (hthr.trans_lt hw).trans_le (by exact_mod_cast passageTime_le_walkCost ω γ)
    · refine le_trans ?_ (hH (max H 0) (le_max_left ..))
      change C * Real.exp (-(c * ((γ.length : ℝ) + max H 0))) ≤ C * Real.exp (-(c * max H 0))
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
      nlinarith only [mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) γ.length)]
  obtain ⟨N, hN, hbudget⟩ := trial_exists_scale_budget μ hk (half_pos hη) hg
    (2 * E + 2 * J * (2 * R + 2) + L / 2) N₀
  refine ⟨N, fun t ht s hs a h x y hx₁ hx₂ hy₁ hy₂ => ?_⟩
  let u := vtx a (round (t * a + h))
  let z := vtx s (round ((s : ℝ) * t))
  let w := z + u
  have hux : (l1Norm (u - x) : ℝ) ≤ 2 * R + 2 := by
    rw [compact_l1Norm_sub]
    change |(a : ℝ) - x.1| + |(round (t * a + h) : ℝ) - x.2 0| ≤ _
    rw [abs_sub_comm (a : ℝ), abs_sub_comm (round (t * a + h) : ℝ)]
    have ha : |(x.1 : ℝ) - a| ≤ R := by exact_mod_cast hx₁
    have hb : |(x.2 0 : ℝ) - round (t * a + h)| ≤ R := by exact_mod_cast hx₂
    linarith only [ha, hb]
  have hwy : (l1Norm (y - w) : ℝ) ≤ 2 * R + 2 := by
    rw [compact_l1Norm_sub]
    change |(y.1 : ℝ) - ↑((s : ℤ) + a)| +
      |(y.2 0 : ℝ) - ↑(round ((s : ℝ) * t) + round (t * a + h))| ≤ _
    push_cast
    rw [add_comm (s : ℝ) (a : ℝ)]
    have ha : |(y.1 : ℝ) - (a + s)| ≤ R := by exact_mod_cast hy₁
    have hb : |(y.2 0 : ℝ) - round (t * (a + s) + h)| ≤ R := by exact_mod_cast hy₂
    have hh := abs_sub_le (y.2 0 : ℝ) (round (t * (a + s) + h) : ℝ)
      ((round ((s : ℝ) * t) : ℝ) + round (t * a + h))
    linarith only [ha, hb, hh, trial_add_round_error a t h s]
  let p := deriv (slopeCost μ) t
  let Q := scaleR μ s t
  let A := {ω | (passageTime ω u w : ℝ) < s * slopeCost μ t - η * Q}
  let B₁ := {ω | E < (passageTime ω x u : ℝ)}
  let B₂ := {ω | E < (passageTime ω w y : ℝ)}
  have hA : ENNReal.ofReal η ≤ P A := by
    have hd := identDistrib_passageTime_add (IsIIDWeights.measurePreserving_translate hP u) 0 z
    rw [zero_add] at hd
    exact (hneg t ht s (hN.trans hs)).trans_eq (hd.measure_mem_eq
      (measurableSet_lt measurable_coe_nnreal_real measurable_const)).symm
  have hB : P (B₁ ∪ B₂) ≤ ENNReal.ofReal (η / 2) := by
    refine (measure_union_le B₁ B₂).trans ?_
    rw [show η / 2 = η / 4 + η / 4 by ring,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (hclose x u hux) (hclose w y hwy)
  apply trial_measure_transfer P A (B₁ ∪ B₂) _ hη hA hB
  rintro ω ⟨hω, hbad⟩
  have hE₁ : (passageTime ω x u : ℝ) ≤ E := le_of_not_gt (fun he => hbad (Or.inl he))
  have hE₂ : (passageTime ω w y : ℝ) ≤ E := le_of_not_gt (fun he => hbad (Or.inr he))
  have htri₁ : (passageTime ω x y : ℝ) ≤ passageTime ω x u + passageTime ω u y := by
    exact_mod_cast passageTime_triangle (ω := ω) x u y
  have htri₂ : (passageTime ω u y : ℝ) ≤ passageTime ω u w + passageTime ω w y := by
    exact_mod_cast passageTime_triangle (ω := ω) u w y
  have hsplit : tangentLine μ t p (y - x) = tangentLine μ t p (u - x) +
      tangentLine μ t p (w - u) + tangentLine μ t p (y - w) := by
    simp only [compact_tangentLine_apply]
    ring
  have hu := (neg_abs_le (tangentLine μ t p (u - x))).trans'
    (neg_le_neg ((compact_tangentLine_sub_bound μ ht x u).trans
      (mul_le_mul_of_nonneg_left hux hJ)))
  have hw := (neg_abs_le (tangentLine μ t p (y - w))).trans'
    (neg_le_neg ((compact_tangentLine_sub_bound μ ht w y).trans
      (mul_le_mul_of_nonneg_left hwy hJ)))
  have hz : w - u = z := add_sub_cancel_right z u
  have hcenter : s * slopeCost μ t - L / 2 ≤ tangentLine μ t p (w - u) := by
    rw [hz]
    change _ ≤ slopeCost μ t * ↑(s : ℤ) + p * (↑(round ((s : ℝ) * t)) - t * ↑(s : ℤ))
    rw [Int.cast_natCast, mul_comm t (s : ℝ)]
    have herr := (abs_sub_comm (round ((s : ℝ) * t) : ℝ) _).trans_le (abs_sub_round _)
    have hprod := mul_le_mul (powTree_abs_deriv_le μ t) herr (abs_nonneg _) hL
    rw [← abs_mul] at hprod
    linarith only [neg_abs_le (p * ((round ((s : ℝ) * t) : ℝ) - (s : ℝ) * t)), hprod]
  change (passageTime ω u w : ℝ) < s * slopeCost μ t - η * Q at hω
  change (passageTime ω x y : ℝ) - tangentLine μ t p (y - x) < -(η / 2 * Q)
  linarith only [hω, hE₁, hE₂, htri₁, htri₂, hsplit, hu, hw, hcenter, hbudget t ht s hs]

/-- Uniform negative trials for crossings of either type (pl:2497–2502). -/
theorem profile_trial_of_useful_of_inputs
    (h_measure_passageTime_lt_sub_scaleR :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
          F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ K → ∀ n : ℕ, n₀ ≤ n →
          ENNReal.ofReal η ≤ P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
            n * slopeCost μ t - η * scaleR μ n t})
    (h_scaleR_growth :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
          F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_measure_stripTime_sub_passageTime_stretched_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (M : ℝ),
        ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ x y : Vertex 1, x.1 + 2 ≤ y.1 →
          |((y.2 0 - x.2 0 : ℤ) : ℝ)| ≤ M * ((y.1 - x.1 : ℤ) : ℝ) → ∀ v : ℝ, 1 ≤ v →
          P {ω | v < (stripTime x.1 y.1 ω x y).toReal - (passageTime ω x y : ℝ)} ≤
            ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, N ≤ s → ∀ a : ℤ, ∀ h : ℝ,
      ENNReal.ofReal c ≤ P {ω |
        (stripTime a (a + s) ω (vtx a (round (t * a + h))) (vtx (a + s) (round (t * (a + s) +
          h)))).toReal -
          tangentLine μ t (deriv (slopeCost μ) t)
            (vtx (a + s) (round (t * (a + s) + h)) - vtx a (round (t * a + h))) <
          -(c * scaleR μ s t)}) ∧
    ∀ R : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, N ≤ s → ∀ a : ℤ,
      ∀ h : ℝ, ∀ x y : Vertex 1, |x.1 - a| ≤ R → |x.2 0 - round (t * a + h)| ≤ R →
        |y.1 - (a + s)| ≤ R → |y.2 0 - round (t * (a + s) + h)| ≤ R →
        ENNReal.ofReal c ≤ P {ω | (passageTime ω x y : ℝ) -
          tangentLine μ t (deriv (slopeCost μ) t) (y - x) < -(c * scaleR μ s t)} := by
  obtain ⟨η, hη, n₀, _, hneg⟩ :=
    h_measure_passageTime_lt_sub_scaleR F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨k, hk, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  have hg (t : ℝ) (ht : |t| ≤ 5 / 4) (n : ℕ) (hn : 1 ≤ n) :
      k * (n : ℝ) ^ (1 / 4 : ℝ) ≤ scaleR μ n t :=
    (hgrowth t ht 1 n (by norm_num) (by exact_mod_cast hn)).2.2
  have hfree := trial_free_transfer F hU P hP μ hη hk hneg hg
  refine ⟨?_, fun R => ?_⟩
  · obtain ⟨N₀, hN₀⟩ := hfree 0
    obtain ⟨c, C, θ, hc, hC, hθ, hstrip⟩ :=
      h_measure_stripTime_sub_passageTime_stretched_of_useful F hU P hP μ hμ 2
    have hlim := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop hθ).const_mul_atTop hc)).const_mul C
    obtain ⟨D, hD⟩ := eventually_atTop.mp
      ((show Tendsto _ _ (𝓝 (0 : ℝ)) by simpa only [mul_zero] using hlim).eventually
        (eventually_le_nhds (show 0 < η / 4 by positivity)))
    obtain ⟨N, hN, hbudget⟩ := trial_exists_scale_budget μ hk (show 0 < η / 4 by positivity)
      hg (max D 1) (max 2 N₀)
    refine ⟨η / 4, by positivity, N, fun t ht s hs a h => ?_⟩
    let x := vtx a (round (t * a + h))
    let y := vtx (a + s) (round (t * (a + s) + h))
    have hs₂ : 2 ≤ s := (le_max_left 2 N₀).trans (hN.trans hs)
    have hab : x.1 + 2 ≤ y.1 := by
      change a + 2 ≤ a + (s : ℤ)
      exact add_le_add_right (show (2 : ℤ) ≤ s by exact_mod_cast hs₂) a
    have hphysical : |((y.2 0 - x.2 0 : ℤ) : ℝ)| ≤ 2 * ((y.1 - x.1 : ℤ) : ℝ) := by
      change |(↑(round (t * ((a : ℝ) + s) + h) - round (t * a + h)) : ℝ)| ≤
        2 * (↑(a + (s : ℤ) - a) : ℝ)
      push_cast
      have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs₂
      have h₁ := abs_sub_round (t * (a + s) + h)
      have h₂ := abs_sub_round (t * a + h)
      have h₃ := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) s)
      have hts : |t * (s : ℝ)| ≤ (5 / 4) * s := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s)]
        exact h₃
      have htadd : t * ((a : ℝ) + s) = t * a + t * s := mul_add ..
      apply abs_le.mpr
      constructor <;> linarith only [(abs_le.mp h₁).1, (abs_le.mp h₁).2, (abs_le.mp h₂).1,
        (abs_le.mp h₂).2, (abs_le.mp hts).1, (abs_le.mp hts).2, hs', htadd]
    let ℓ := tangentLine μ t (deriv (slopeCost μ) t) (y - x)
    let Q := scaleR μ s t
    let A := {ω | (passageTime ω x y : ℝ) - ℓ < -(η / 2 * Q)}
    let B := {ω | max D 1 < (stripTime x.1 y.1 ω x y).toReal - (passageTime ω x y : ℝ)}
    have hA : ENNReal.ofReal (η / 2) ≤ P A :=
      hN₀ t ht s ((le_max_right 2 N₀).trans (hN.trans hs)) a h x y (by simp [x, vtx])
        (by simp [x, vtx]) (by simp [y, vtx]) (by simp [y, vtx])
    have hB : P B ≤ ENNReal.ofReal ((η / 2) / 2) :=
      (hstrip x y hab hphysical _ (le_max_right ..)).trans
        (ENNReal.ofReal_le_ofReal (by
          rw [show (η / 2) / 2 = η / 4 by ring]
          exact hD _ (le_max_left ..)))
    have hh := trial_measure_transfer P A B
      {ω | (stripTime x.1 y.1 ω x y).toReal - ℓ < -(η / 4 * Q)} (half_pos hη) hA hB
      (fun ω ⟨ha, hb⟩ => by
        have hbad : (stripTime x.1 y.1 ω x y).toReal - (passageTime ω x y : ℝ) ≤ max D 1 :=
          le_of_not_gt hb
        change (passageTime ω x y : ℝ) - ℓ < -(η / 2 * Q) at ha
        change (stripTime x.1 y.1 ω x y).toReal - ℓ < -(η / 4 * Q)
        linarith only [ha, hbad, hbudget t ht s hs])
    rw [show (η / 2) / 2 = η / 4 by ring] at hh
    exact hh
  · obtain ⟨N, hN⟩ := hfree R
    exact ⟨η / 2, half_pos hη, N, hN⟩

end FPPCurvature
