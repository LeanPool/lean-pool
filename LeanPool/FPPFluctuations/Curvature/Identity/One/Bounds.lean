/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Brownian.Layer.Geometry
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.LayerLaw
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Locality, dyadic windows and summable bounds for the interval tests (pl:3580–3590). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- The first passing level depends only on the edge weights in the interval. -/
theorem one_intervalZ_congr (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (a b : ℤ)
    (c₁ uStar ε Cε : ℝ) {ω ω' : Config 1}
    (hω : ∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i < b ∧ InLayer L i e) → ω e = ω' e) :
    intervalZ μ t h L a b c₁ uStar ε Cε ω =
      intervalZ μ t h L a b c₁ uStar ε Cε ω' := by
  have hw {x y : Vertex 1} {p : (latticeGraph 1).Walk x y} (hp : IsLayeredWalk L a b p) :
      walkCost ω p = walkCost ω' p := by
    apply CurvatureVariance.Infra.FPP.walkCost_congr
    intro e he
    rw [Walk.edges_eq_map_darts] at he
    obtain ⟨d, hd, heq⟩ := List.mem_map.mp he
    have he' : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext heq
    subst e
    obtain ⟨hjoin, hlo, hhi⟩ := hp.1 d hd
    exact hω _ ⟨_, hlo, hhi, hjoin, rfl⟩
  have hcut (i j y w : ℤ) (hi : a ≤ i) (hj : j ≤ b) :
      cutReduced μ t L ω i j y w = cutReduced μ t L ω' i j y w := by
    unfold cutReduced
    rw [tel_layeredTime_congr L i j (fun e he ha hb =>
      hω e ⟨_, hi.trans ha, hb.trans_le hj, he, rfl⟩) y w]
  have htests (z : ℝ) :
      IntervalTests μ t h L a b c₁ uStar ε Cε z ω ↔
        IntervalTests μ t h L a b c₁ uStar ε Cε z ω' := by
    unfold IntervalTests
    refine and_congr ?_ ?_
    · refine forall_congr' fun l => forall_congr' fun α => ?_
      refine imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
      refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun p => ?_
      exact imp_congr_right fun hp => by rw [reducedCost, reducedCost, hw hp]
    · refine and_congr ?_ ?_ <;>
        refine forall_congr' fun i => forall_congr' fun j =>
          imp_congr_right fun hi => imp_congr_right fun _ => imp_congr_right fun hj =>
          forall_congr' fun y => forall_congr' fun w => ?_ <;>
        rw [hcut i j y w hi hj]
  unfold intervalZ
  congr 1
  funext z
  rw [propext (and_congr_right fun _ => htests z)]

/-- Passing the tests at a positive integer bounds the first passing level. -/
theorem one_intervalZ_le_of_tests (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (a b : ℤ)
    (c₁ uStar ε Cε : ℝ) {z : ℕ} (hz : 1 ≤ z) {ω : Config 1}
    (htests : IntervalTests μ t h L a b c₁ uStar ε Cε z ω) :
    intervalZ μ t h L a b c₁ uStar ε Cε ω ≤ (z : ℝ≥0∞) :=
  iInf₂_le z ⟨hz, htests⟩

/-- The free reduced cost is a lower bound for the layered reduced cost. -/
theorem one_free_reduced_le_cutReduced (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i j y w : ℤ) (ω : Config 1) :
    (((passageTime ω (cutSite L i y) (cutSite L j w) : ℝ) -
        tangentLine μ t (deriv (slopeCost μ) t) (cutSite L j w - cutSite L i y) : ℝ) : EReal) ≤
      cutReduced μ t L ω i j y w := by
  rw [EReal.coe_sub, ← EReal.coe_nnreal_eq_coe_real, cutReduced]
  exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (passageTime_le_layeredTime L i j ω y w)) le_rfl

/-- A bound for the raw layered time gives a bound for the cut reduced cost. -/
theorem one_cutReduced_le_of_layeredTime (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i j y w : ℤ)
    (ω : Config 1) {B : ℝ} (hB : 0 ≤ B)
    (hle : layeredTime L i j ω y w ≤ ENNReal.ofReal B) :
    cutReduced μ t L ω i j y w ≤
      (((B - tangentLine μ t (deriv (slopeCost μ) t) (cutSite L j w - cutSite L i y)) : ℝ) : EReal)
        := by
  rw [cutReduced, EReal.coe_sub, ← max_eq_left hB, ← EReal.coe_ennreal_ofReal]
  exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle) le_rfl

/-- Dyadic scales bounded by the interval length, indexed from the largest scale. -/
noncomputable def oneScale (H : ℝ) (m : ℕ) : ℝ := H / (2 : ℝ) ^ m

/-- The time windows at scale `oneScale H m` start on a grid aligned with the interval. -/
noncomputable def oneWindowStart (A H : ℝ) (m q : ℕ) : ℝ := A + q * oneScale H m

/-- An eligible length lies between a dyadic scale and twice that scale.
The index of the scale is controlled by the logarithmic allowance in the error. -/
theorem one_exists_dyadic_scale {H l : ℝ} (hl : 0 < l) (hHl : l ≤ H) :
    ∃ m : ℕ, let r := oneScale H m
      l / 2 ≤ r ∧ r ≤ l ∧ (m : ℝ) ≤ 4 * Real.log (2 + H / l) := by
  have hH := hl.trans_le hHl
  have hratio : 1 ≤ H / l := (le_div_iff₀ hl).mpr (by simpa only [one_mul] using hHl)
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hratio (show (1 : ℝ) < 2 by norm_num)
  let m := if H / l = (2 : ℝ) ^ n then n else n + 1
  have hpow : H / l ≤ (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m ≤ 2 * (H / l) := by
    dsimp [m]
    split
    · rename_i he
      rw [he]
      exact ⟨le_rfl, le_mul_of_one_le_left (by positivity) (by norm_num)⟩
    · rw [pow_succ, mul_comm ((2 : ℝ) ^ n)]
      rw [pow_succ, mul_comm ((2 : ℝ) ^ n)] at hn'
      exact ⟨hn'.le, mul_le_mul_of_nonneg_left hn (by norm_num)⟩
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  have hlmul : H ≤ (2 : ℝ) ^ m * l := (div_le_iff₀ hl).mp hpow.1
  have hpl : (2 : ℝ) ^ m * l ≤ 2 * H := by
    have hh := (le_div_iff₀ hl).mp (show (2 : ℝ) ^ m / 2 ≤ H / l by
      exact (div_le_iff₀ (show (0 : ℝ) < 2 by norm_num)).mpr (by linarith only [hpow.2]))
    linarith only [hh, show (2 : ℝ) ^ m / 2 * l = ((2 : ℝ) ^ m * l) / 2 by ring]
  have hlo : l / 2 ≤ H / (2 : ℝ) ^ m := by
    apply (le_div_iff₀ hp).mpr
    calc
      _ = ((2 : ℝ) ^ m * l) / 2 := by ring
      _ ≤ H := by linarith only [hpl]
  have hhi : H / (2 : ℝ) ^ m ≤ l := (div_le_iff₀ hp).mpr (by rwa [mul_comm])
  refine ⟨m, hlo, hhi, ?_⟩
  have hLog := Real.log_le_log hp hpow.2
  rw [Real.log_pow, Real.log_mul (by norm_num) (show H / l ≠ 0 by positivity)] at hLog
  have h₀ := Real.log_le_log (show (0 : ℝ) < 2 by norm_num) (show 2 ≤ 2 + H / l from
  le_add_of_nonneg_right (by positivity))
  have h₁ := Real.log_le_log (show 0 < H / l by positivity) (show H / l ≤ 2 + H / l by linarith)
  have h₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  linarith only [hLog, h₀, h₁, h₃]

/-- Every starting site in the interval is in a grid cell. -/
theorem one_exists_time_cell {A H l x : ℝ} (m : ℕ) (hl : 0 < l)
    (hr : l / 2 ≤ oneScale H m) (hAx : A ≤ x) (hx : x ≤ A + H) :
    ∃ q : ℕ, let r := oneScale H m
      oneWindowStart A H m q ≤ x ∧ x ≤ oneWindowStart A H m q + r ∧
        Real.log (2 + q) ≤ 2 * Real.log (2 + H / l) := by
  let r := oneScale H m
  have hr₀ : 0 < r := (half_pos hl).trans_le hr
  let q := ⌊(x - A) / r⌋₊
  have hlo : (q : ℝ) * r ≤ x - A := (le_div_iff₀ hr₀).mp (Nat.floor_le (by positivity))
  have hhi : x - A < ((q : ℝ) + 1) * r := (div_lt_iff₀ hr₀).mp (Nat.lt_floor_add_one _)
  have hq : (q : ℝ) ≤ 2 * (H / l) := by
    have hh := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
    have hh' : (q : ℝ) / 2 ≤ H / l := (le_div_iff₀ hl).mpr (by
      change (q : ℝ) * (l / 2) ≤ (q : ℝ) * r at hh
      calc
        _ = (q : ℝ) * (l / 2) := by ring
        _ ≤ H := by linarith only [hlo, hx, hh])
    linarith only [hh']
  refine ⟨q, by unfold oneWindowStart; linarith only [hlo], ?_, ?_⟩
  · unfold oneWindowStart
    change x ≤ A + (q : ℝ) * r + r
    rw [add_mul, one_mul] at hhi
    linarith only [hhi]
  · have hH : 0 ≤ H := by linarith only [hAx, hx]
    have hlog := Real.log_le_log (show 0 < (2 + q : ℝ) by positivity)
      (show (2 + q : ℝ) ≤ 2 * (2 + H / l) by linarith only [hq])
    rw [Real.log_mul (by norm_num) (by positivity)] at hlog
    have h2 := Real.log_le_log (show (0 : ℝ) < 2 by norm_num) (show 2 ≤ 2 + H / l from
    le_add_of_nonneg_right (by positivity))
    linarith only [hlog, h2]

/-- The transverse cell containing an offset relative to the reference line. -/
theorem one_exists_transverse_cell {Y W : ℝ} (hW : 0 < W) :
    ∃ p : ℤ, (p : ℝ) * W ≤ Y ∧ Y ≤ ((p : ℝ) + 1) * W ∧ |(p : ℝ)| ≤ |Y| / W + 1 := by
  let p := ⌊Y / W⌋
  have hp : (p : ℝ) ≤ Y / W := Int.floor_le _
  have hp' : Y / W < (p : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨p, (le_div_iff₀ hW).mp hp, ((div_lt_iff₀ hW).mp hp').le, ?_⟩
  rw [← abs_of_pos hW, ← abs_div]
  exact abs_le.mpr ⟨by linarith only [neg_abs_le (Y / W), hp'], by
    linarith only [le_abs_self (Y / W), hp]⟩

/-- A positive real threshold whose power recovers the desired exponent. -/
theorem one_rpow_threshold {A p x : ℝ} (hA : 1 ≤ A) (hp : 0 < p) (hx : 1 ≤ x) :
    1 ≤ (A * x) ^ p⁻¹ ∧ ((A * x) ^ p⁻¹) ^ p = A * x := by
  have hpos : 0 < A * x := by positivity
  exact ⟨Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hA hx) (by positivity), by
    rw [← Real.rpow_mul hpos.le, inv_mul_cancel₀ hp.ne', Real.rpow_one]⟩

/-- Countable union bound with a common tail and summable index weights. -/
theorem one_measure_iUnion_le {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (P : Measure Ω) (E : ι → Set Ω) (w : ι → ℝ) (M z : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : Summable w) (hM : 0 ≤ M)
    (hE : ∀ j, P (E j) ≤ ENNReal.ofReal (M * Real.exp (-z) * w j)) :
    P (⋃ j, E j) ≤ ENNReal.ofReal ((M * ∑' j, w j) * Real.exp (-z)) := by
  refine (measure_iUnion_le E).trans ((tsum_le_tsum hE).trans ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (mul_nonneg hM (Real.exp_nonneg _)) (hw
  j)) (hs.mul_left _),
    tsum_mul_left]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)

/-- Squared reciprocal weights on a countable grid. -/
noncomputable def oneIndexWeight (x : ℝ) : ℝ := ((2 + |x|) ^ 2)⁻¹

theorem oneIndexWeight_nonneg (x : ℝ) : 0 ≤ oneIndexWeight x := by
  unfold oneIndexWeight
  positivity

theorem oneIndexWeight_exp (x : ℝ) :
    Real.exp (-(2 * Real.log (2 + |x|))) = oneIndexWeight x := by
  have hp : 0 < 2 + |x| := by linarith only [abs_nonneg x]
  have hh := Real.exp_natCast_mul (Real.log (2 + |x|)) 2
  norm_num only [Nat.cast_ofNat, Real.exp_log hp] at hh
  rw [oneIndexWeight, Real.exp_neg, hh]

theorem oneIndexWeight_summable_nat : Summable (fun n : ℕ => oneIndexWeight n) := by
  have hh := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
  have hh' := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 2).mpr hh
  simpa only [oneIndexWeight, fun n : ℕ => abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
  Nat.cast_add, Nat.cast_ofNat,
    one_div, add_comm] using hh'

theorem oneIndexWeight_summable_int : Summable (fun i : ℤ => oneIndexWeight i) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa only [Int.cast_natCast, oneIndexWeight, Int.cast_neg, abs_neg]
    using oneIndexWeight_summable_nat

theorem one_summable_prod {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (fs : Summable f) (gs : Summable g) :
    Summable (fun p : α × β => f p.1 * g p.2) := by
  apply (summable_prod_of_nonneg (fun p => mul_nonneg (hf p.1) (hg p.2))).mpr
  exact ⟨fun i => gs.mul_left (f i), by simp_rw [tsum_mul_left]; exact fs.mul_right _⟩

/-- Two comparable lengths give comparable time and transverse units. -/
theorem one_compare_scales (μ : PtNorm 1) (t : ℝ) {r l : ℝ} (hr : 0 < r)
    (hrl : r ≤ l) (hlr : l ≤ 2 * r)
    (hpos : 0 < scaleR μ r t) (hlpos : 0 < scaleR μ l t)
    (hupper : scaleR μ l t ≤ Real.sqrt (l / r) * scaleR μ r t) :
    scaleW μ l t ≤ 2 * scaleW μ r t := by
  have hh := pow_le_pow_left₀ hlpos.le hupper 2
  rw [mul_pow, Real.sq_sqrt (div_nonneg (hr.trans_le hrl).le hr.le)] at hh
  unfold scaleW
  exact hh.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mpr hlr) (by positivity))

theorem one_profileH_ge_two (μ : PtNorm 1) (t h l : ℝ) (x y : Vertex 1) :
    2 ≤ profileH μ t h l x y := by unfold profileH scaleW; exact le_add_of_nonneg_right (by
    positivity)

theorem one_profileH_le (μ : PtNorm 1) (t h r l : ℝ) (x y : Vertex 1)
    (hr : 0 < scaleW μ r t) (hl : 0 < scaleW μ l t)
    (hW : scaleW μ l t ≤ 2 * scaleW μ r t) :
    profileH μ t h r x y ≤ 2 * profileH μ t h l x y := by
  let T := |lineOffset t h x| + |lineOffset t h y|
  have hT : 0 ≤ T := by dsimp [T]; positivity
  change 2 + T / scaleW μ r t ≤ 2 * (2 + T / scaleW μ l t)
  have hh : T / scaleW μ r t ≤ 2 * (T / scaleW μ l t) := by
    rw [← mul_div_assoc, mul_comm 2 T, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by
      rw [← one_div]
      apply (div_le_div_iff₀ hr hl).mpr
      rwa [one_mul]) hT
  linarith only [hh]

end FPPCurvature
