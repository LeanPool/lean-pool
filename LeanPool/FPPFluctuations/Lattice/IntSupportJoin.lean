/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.IntLaws
public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.MeasureTheory.Measure.Support
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import LeanPool.FPPFluctuations.Lattice.FKG
import LeanPool.FPPFluctuations.Lattice.IntEpigraph.Measurable
import LeanPool.FPPFluctuations.Lattice.RegPredictable.Heavy
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Tactic.Linarith

/-!
A finite point of a supported strip epigraph gives a free point-to-point connection.
The middle strip and the two free caps are joined using Harris's inequality.
-/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

private theorem intSupportJoin_cost_measurable (μ : PtNorm 1) (t b q : ℝ) (hq : 0 < q)
    (u v : Vertex 1) : Measurable (fun ω => intFreeCost μ t b q hq ω u v) :=
  ((measurable_passageTime_real u v).sub_const _).div_const _

private theorem intSupportJoin_cost_mono (μ : PtNorm 1) (t b q : ℝ) (hq : 0 < q)
    (u v : Vertex 1) : Monotone (fun ω => intFreeCost μ t b q hq ω u v) := by
  intro ω ξ h
  exact div_le_div_of_nonneg_right
    (sub_le_sub_right (NNReal.coe_le_coe.mpr (reg_passageTime_mono h u v)) _) hq.le

private theorem intSupportJoin_linear_add (μ : PtNorm 1) (t b : ℝ) (u v : Vertex 1) :
    scLinear μ t b (u + v) = scLinear μ t b u + scLinear μ t b v := by
  simp only [scLinear, Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add]
  ring

private theorem intSupportJoin_cost_triangle (μ : PtNorm 1) (t b q : ℝ) (hq : 0 < q)
    (ω : Config 1) (u v s : Vertex 1) :
    intFreeCost μ t b q hq ω u s ≤
      intFreeCost μ t b q hq ω u v + intFreeCost μ t b q hq ω v s := by
  have hd : s - u = (v - u) + (s - v) := by abel
  have h := NNReal.coe_le_coe.mpr (passageTime_triangle ω u v s)
  simp only [NNReal.coe_add] at h
  simp only [intFreeCost, ← add_div]
  apply div_le_div_of_nonneg_right _ hq.le
  rw [hd, intSupportJoin_linear_add]
  linarith only [h]

private theorem intSupportJoin_measure_cost_translate {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b q : ℝ) (hq : 0 < q) (u v e : Vertex 1) (z : ℝ) :
    P {ω | intFreeCost μ t b q hq ω u v ≤ z} =
      P {ω | intFreeCost μ t b q hq ω (u + e) (v + e) ≤ z} := by
  let A := {ω | intFreeCost μ t b q hq ω u v ≤ z}
  have hm : MeasurableSet A :=
    measurableSet_le (intSupportJoin_cost_measurable μ t b q hq u v) measurable_const
  change P A = _
  rw [← (IsIIDWeights.measurePreserving_translate hP e).measure_preimage hm.nullMeasurableSet]
  simp only [A, preimage_ofPred_eq, intFreeCost, passageTime_translate, add_sub_add_right_eq_sub]

private def intSupportJoinCap (μ : PtNorm 1) (t b q : ℝ) (hq : 0 < q)
    (o : Vertex 1) (D : Set (Vertex 1)) (B : ℝ) : Set (Config 1) :=
  {ω | ∀ d ∈ D, intFreeCost μ t b q hq ω o (o + d) ≤ B ∧
    intFreeCost μ t b q hq ω (o - d) o ≤ B}

private theorem intSupportJoin_cap_measurable (μ : PtNorm 1) (t b q : ℝ) (hq : 0 < q)
    (o : Vertex 1) (D : Set (Vertex 1)) (B : ℝ) :
    MeasurableSet (intSupportJoinCap μ t b q hq o D B) := by
  have heq : intSupportJoinCap μ t b q hq o D B = (⋂ d : D,
      {ω | intFreeCost μ t b q hq ω o (o + d) ≤ B} ∩
        {ω | intFreeCost μ t b q hq ω (o - d) o ≤ B}) := by
    ext ω
    simp only [intSupportJoinCap, mem_ofPred_eq, mem_iInter, mem_inter_iff, Subtype.forall]
  rw [heq]
  exact MeasurableSet.iInter fun d =>
    (measurableSet_le (intSupportJoin_cost_measurable μ t b q hq o _) measurable_const).inter
      (measurableSet_le (intSupportJoin_cost_measurable μ t b q hq _ o) measurable_const)

private theorem intSupportJoin_cap_lower (μ : PtNorm 1) (t b q : ℝ) (hq : 0 < q)
    (o : Vertex 1) (D : Set (Vertex 1)) (B : ℝ) :
    IsLowerSet (intSupportJoinCap μ t b q hq o D B) := by
  intro ω ξ hω hξ d hd
  exact ⟨(intSupportJoin_cost_mono μ t b q hq o _ hω).trans (hξ d hd).1,
    (intSupportJoin_cost_mono μ t b q hq _ o hω).trans (hξ d hd).2⟩

private theorem intSupportJoin_cap_measure (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (μ : PtNorm 1) (t b q : ℝ) (hq : 0 < q) (o : Vertex 1) (D : Set (Vertex 1)) (B : ℝ)
    (hbad : P {ω | ∃ d ∈ D, B < intFreeCost μ t b q hq ω o (o + d) ∨
      B < intFreeCost μ t b q hq ω (o - d) o} ≤ ENNReal.ofReal (1 / 2)) :
    ENNReal.ofReal (1 / 2) ≤ P (intSupportJoinCap μ t b q hq o D B) := by
  let A := intSupportJoinCap μ t b q hq o D B
  have hAc : Aᶜ = {ω | ∃ d ∈ D, B < intFreeCost μ t b q hq ω o (o + d) ∨
      B < intFreeCost μ t b q hq ω (o - d) o} := by
    ext ω
    change (¬ ∀ d ∈ D, intFreeCost μ t b q hq ω o (o + d) ≤ B ∧
        intFreeCost μ t b q hq ω (o - d) o ≤ B) ↔ _
    simp only [mem_ofPred_eq, not_forall, not_and_or, not_le]
    constructor <;> rintro ⟨d, hd, hc⟩ <;> exact ⟨d, hd, hc⟩
  have hm : MeasurableSet A := intSupportJoin_cap_measurable μ t b q hq o D B
  change _ ≤ P A
  rw [← compl_compl A, measure_compl hm.compl (measure_ne_top P _), measure_univ]
  have hle := tsub_le_tsub_left (hAc ▸ hbad) (1 : ℝ≥0∞)
  have heq : 1 - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  rwa [heq] at hle

private theorem intSupportJoin_support_translate {M : Measure intEpiSpace} {E : intEpiSpace}
    (hE : E ∈ M.support) (d : ℝ) (hd : M.map (intTranslateEpi d) = M) :
    intTranslateEpi d E ∈ M.support := by
  rw [Measure.mem_support_iff_forall] at hE
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨V, hVU, hV, hEV⟩ := mem_nhds_iff.mp hU
  have hc := int_continuous_translateEpi d
  have hp := hE ((intTranslateEpi d) ⁻¹' V)
    ((hV.preimage hc).mem_nhds hEV)
  rw [← Measure.map_apply hc.measurable hV.measurableSet, hd] at hp
  exact hp.trans_le (measure_mono hVU)

private def intSupportJoinHit (d z r η : ℝ) : Set intEpiSpace :=
  {E | ∃ X Y Z : ℝ, |X| < r ∧ |Y - d| < r ∧ |Z - z| < η ∧ intEpiReach E X Y Z}

private theorem intSupportJoin_hit_open (d z r η : ℝ) :
    IsOpen (intSupportJoinHit d z r η) := by
  let U : Set (ℝ × ℝ × ℝ) :=
    {p | |p.1| < r ∧ |p.2.1 - d| < r ∧ |p.2.2 - z| < η}
  have hU : IsOpen U :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      ((isOpen_lt ((continuous_fst.comp continuous_snd).sub continuous_const).abs
        continuous_const).inter
      (isOpen_lt ((continuous_snd.comp continuous_snd).sub continuous_const).abs continuous_const))
  let V := ((↑) : ℝ × ℝ × ℝ → OnePoint (ℝ × ℝ × ℝ)) '' U
  have heq : intSupportJoinHit d z r η =
      {E : intEpiSpace | ((E : Set (OnePoint (ℝ × ℝ × ℝ))) ∩ V).Nonempty} := by
    ext E
    constructor
    · rintro ⟨X, Y, Z, hX, hY, hZ, hE⟩
      exact ⟨↑((X, Y, Z) : ℝ × ℝ × ℝ), hE, ⟨(X, Y, Z), ⟨hX, hY, hZ⟩, rfl⟩⟩
    · rintro ⟨_, hE, ⟨⟨X, Y, Z⟩, ⟨hX, hY, hZ⟩, rfl⟩⟩
      exact ⟨X, Y, Z, hX, hY, hZ, hE⟩
  rw [heq]
  exact TopologicalSpace.NonemptyCompacts.isOpen_inter_nonempty_of_isOpen
    (OnePoint.isOpen_image_coe.mpr hU)

private theorem intSupportJoin_strip_mono {ω ξ : Config 1} (h : ω ≤ ξ)
    (a c : ℤ) (x y : Vertex 1) : stripTime a c ω x y ≤ stripTime a c ξ x y := by
  refine le_iInf₂ fun γ hγ => (stripTime_le_walkCost _ _ _ _ hγ).trans ?_
  apply ENNReal.coe_le_coe.mpr
  clear hγ
  induction γ with
  | nil => exact le_rfl
  | cons hadj tail ih => exact add_le_add (h _) ih

private theorem intSupportJoin_hit_grid_lower (μ : PtNorm 1) (t b q w : ℝ)
    (hq : 0 < q) (hw : 0 < w) (a c : ℤ) (d z r η : ℝ) :
    IsLowerSet (intGridEpi μ t b q w hq hw a c ⁻¹' intSupportJoinHit d z r η) := by
  intro ξ ω hω hξ
  obtain ⟨X, Y, Z, hX, hY, hZ, hE⟩ := hξ
  refine ⟨X, Y, Z, hX, hY, hZ, (int_gridEpi_reach_iff μ t b q w hq hw a c ω X Y Z).2 ?_⟩
  obtain ⟨i, j, hi, hj, hz, ht⟩ := (int_gridEpi_reach_iff μ t b q w hq hw a c ξ X Y Z).1 hE
  exact ⟨i, j, hi, hj, hz, (intSupportJoin_strip_mono hω a c (vtx a i) (vtx c j)).trans ht⟩

private theorem intSupportJoin_hit_grid_cost (μ : PtNorm 1) (t b q w : ℝ)
    (hq : 0 < q) (hw : 0 < w) (a c : ℤ) (d z r η : ℝ) (ω : Config 1)
    (h : intGridEpi μ t b q w hq hw a c ω ∈ intSupportJoinHit d z r η) :
    ∃ i j : ℤ, |intSpace t w hw a i| < r ∧ |intSpace t w hw c j - d| < r ∧
      intFreeCost μ t b q hq ω (vtx a i) (vtx c j) ≤ z + η := by
  obtain ⟨X, Y, Z, hX, hY, hZ, hE⟩ := h
  obtain ⟨i, j, rfl, rfl, hz, ht⟩ := (int_gridEpi_reach_iff μ t b q w hq hw a c ω X Y Z).1 hE
  refine ⟨i, j, hX, hY, ?_⟩
  have hfree := (passageTime_le_stripTime a c ω (vtx a i) (vtx c j)).trans ht
  have hf := (ENNReal.le_ofReal_iff_toReal_le (by exact_mod_cast ENNReal.coe_ne_top) hz).1 hfree
  rw [ENNReal.coe_toReal] at hf
  unfold intFreeCost
  apply (div_le_iff₀ hq).2
  linarith only [hf, mul_le_mul_of_nonneg_left (sub_lt_iff_lt_add.mp (abs_lt.mp hZ).2).le hq.le]

private theorem intSupportJoin_width (μ : PtNorm 1) (n : ℕ → ℕ) (t : ℕ → ℝ)
    (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1) (K : ℝ) (hK : 1 ≤ K)
    (hcmp : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j)) :
    Tendsto (fun j => scaleR μ (n j) (t j) ^ 2) atTop atTop := by
  obtain ⟨c, _, hc, _, hB⟩ := envelopeB_bounds μ
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) ≤ 1 / 2)
  have hK₀ := zero_lt_one.trans_le hK
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hg := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hnR).const_mul_atTop
    (div_pos hc hK₀)
  have hq : Tendsto (fun j => scaleR μ (n j) (t j)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hg
    filter_upwards [hcmp, hnR.eventually_ge_atTop 1] with j hj hjn
    have hl := (hB (t j) ((ht j).trans (by norm_num)) 1 (n j) le_rfl hjn).1.trans hj
    rw [one_pow, mul_one, mul_comm K] at hl
    have hle := (div_le_iff₀ hK₀).2 hl
    change c / K * (n j : ℝ) ^ (1 / 10 : ℝ) ≤ _
    simpa only [div_mul_eq_mul_div] using hle
  exact (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hq

private theorem intSupportJoin_cap_parameters {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ (τ : ℚ) (v : ℝ), 0 < τ ∧ (τ : ℝ) ≤ 1 ∧ 1 ≤ v ∧
      C * (τ : ℝ) ^ (1 / 10 : ℝ) * v ^ 2 ≤ ε / 3 ∧
      C * Real.exp (-v) ≤ 1 / 2 := by
  let v : ℝ := max 1 (Real.log (2 * C))
  have hv : 1 ≤ v := le_max_left ..
  have he : 2 * C ≤ Real.exp v := by
    rw [← Real.exp_log (by positivity : 0 < 2 * C)]
    exact Real.exp_le_exp.mpr (le_max_right ..)
  have hfail : C * Real.exp (-v) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith only [he]
  have hc : Continuous (fun a : ℝ => C * a ^ (1 / 10 : ℝ) * v ^ 2) :=
    (continuous_const.mul (Real.continuous_rpow_const (by norm_num))).mul continuous_const
  have hzero : (0 : ℝ) ∈ (fun a : ℝ => C * a ^ (1 / 10 : ℝ) * v ^ 2) ⁻¹' Iio (ε / 3) := by
    change C * (0 : ℝ) ^ (1 / 10 : ℝ) * v ^ 2 < ε / 3
    rw [Real.zero_rpow (by norm_num), mul_zero, zero_mul]
    positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_Iio.preimage hc).mem_nhds hzero)
  obtain ⟨τ, hτ, hτδ⟩ := exists_rat_btwn (lt_min hδ (by norm_num : (0 : ℝ) < 1))
  have hτball : (τ : ℝ) ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ]
    exact hτδ.trans_le (min_le_left ..)
  exact ⟨τ, v, by exact_mod_cast hτ, hτδ.le.trans (min_le_right ..), hv,
    (show C * (τ : ℝ) ^ (1 / 10 : ℝ) * v ^ 2 < ε / 3 from hball hτball).le, hfail⟩

private def intSupportJoinDisplacements (t w θ a : ℝ) (n : ℕ) : Set (Vertex 1) :=
  {d | |(d.1 : ℝ) - a * n| ≤ θ * a * n ∧ |(d.2 0 : ℝ) - t * d.1| ≤ θ * a * w}

private theorem intSupportJoin_duration_bounds {h : ℚ} (hh : 0 < (h : ℝ)) (n : ℕ) :
    (intDuration h n : ℝ) ≤ (h : ℝ) * n ∧
      (h : ℝ) * n - 1 < (intDuration h n : ℝ) := by
  let a := (h : ℝ) * n
  have ha : 0 ≤ a := mul_nonneg hh.le (Nat.cast_nonneg n)
  have heq : (intDuration h n : ℤ) = ⌊a⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr ha)
  have heqR : (intDuration h n : ℝ) = (⌊a⌋ : ℤ) := by exact_mod_cast heq
  change (intDuration h n : ℝ) ≤ a ∧ a - 1 < (intDuration h n : ℝ)
  rw [heqR]
  exact ⟨Int.floor_le _, by linarith only [Int.lt_floor_add_one a]⟩

private theorem intSupportJoin_cap_geometry {h τ : ℚ} (hh : 0 < h) (hτ : 0 < τ)
    (n : ℕ) (t w θ d : ℝ) (hw : 0 < w)
    (hn : 2 ≤ (θ * (τ : ℝ)) * n) (hw' : 1 ≤ (θ * (τ : ℝ)) * w)
    (i j : ℤ)
    (hi : |intSpace t w hw (intDuration τ n) i| < θ * (τ : ℝ) / 2)
    (hj : |intSpace t w hw ((intDuration τ n : ℤ) + (intDuration h n : ℤ)) j - d| <
      θ * (τ : ℝ) / 2) :
    let a : ℤ := intDuration τ n
    let c : ℤ := a + (intDuration h n : ℤ)
    let m := intDuration (h + 2 * τ) n
    let k := round ((m : ℝ) * t + d * w)
    vtx a i ∈ intSupportJoinDisplacements t w θ (τ : ℝ) n ∧
      vtx (m : ℤ) k - vtx c j ∈ intSupportJoinDisplacements t w θ (τ : ℝ) n := by
  dsimp only
  let a : ℤ := intDuration τ n
  let c : ℤ := a + (intDuration h n : ℤ)
  let m := intDuration (h + 2 * τ) n
  let k := round ((m : ℝ) * t + d * w)
  have hτR : 0 < (τ : ℝ) := by exact_mod_cast hτ
  have hhR : 0 < (h : ℝ) := by exact_mod_cast hh
  have htotal : ((h + 2 * τ : ℚ) : ℝ) = (h : ℝ) + 2 * (τ : ℝ) := by push_cast; ring
  have ha := intSupportJoin_duration_bounds hτR n
  have hc := intSupportJoin_duration_bounds hhR n
  have hm := intSupportJoin_duration_bounds (show 0 < ((h + 2 * τ : ℚ) : ℝ) by
    rw [htotal]; positivity) n
  rw [htotal] at hm
  have hleft : |(a : ℝ) - (τ : ℝ) * n| ≤ 1 := by
    have hae : (a : ℝ) = (intDuration τ n : ℝ) := by simp [a]
    rw [hae, abs_le]
    constructor <;> linarith only [ha.1, ha.2]
  have hcR : (c : ℝ) = (intDuration τ n : ℝ) + (intDuration h n : ℝ) := by simp [c, a]
  have hright : |(m : ℝ) - c - (τ : ℝ) * n| ≤ 2 := by
    rw [hcR, abs_le]
    constructor <;> linarith only [ha.1, ha.2, hc.1, hc.2, hm.1, hm.2]
  have hi' : |(i : ℝ) - t * a| ≤ (θ * (τ : ℝ)) * w := by
    change |((i : ℝ) - t * a) / w| < _ at hi
    rw [abs_div, abs_of_pos hw, div_lt_iff₀ hw] at hi
    nlinarith only [hi, hw']
  have hj' : |(j : ℝ) - t * c - d * w| < (θ * (τ : ℝ) / 2) * w := by
    change |((j : ℝ) - t * c) / w - d| < _ at hj
    rw [div_sub' hw.ne', abs_div, abs_of_pos hw, div_lt_iff₀ hw, mul_comm w d] at hj
    exact hj
  have hk : |(k : ℝ) - ((m : ℝ) * t + d * w)| ≤ 1 / 2 :=
    (abs_sub_comm _ _).trans_le (abs_sub_round _)
  have hlast : |(k : ℝ) - j - t * ((m : ℝ) - c)| ≤ (θ * (τ : ℝ)) * w := by
    calc
      _ = |((k : ℝ) - ((m : ℝ) * t + d * w)) - ((j : ℝ) - t * c - d * w)| := by
        congr 1
        ring
      _ ≤ |(k : ℝ) - ((m : ℝ) * t + d * w)| + |(j : ℝ) - t * c - d * w| := abs_sub ..
      _ ≤ (θ * (τ : ℝ)) * w := by nlinarith only [hk, hj', hw']
  change vtx a i ∈ _ ∧ vtx (m : ℤ) k - vtx c j ∈ _
  constructor
  · exact ⟨hleft.trans (by linarith only [hn]), hi'⟩
  · change |(((m : ℤ) - c : ℤ) : ℝ) - (τ : ℝ) * n| ≤ _ ∧
      |((k - j : ℤ) : ℝ) - t * (((m : ℤ) - c : ℤ) : ℝ)| ≤ _
    push_cast
    exact ⟨hright.trans hn, hlast⟩

private theorem intSupportJoin_one_strip {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b q w : ℝ) (hq : 0 < q) (hw : 0 < w)
    (n : ℕ) {h τ : ℚ} (hh : 0 < h) (hτ : 0 < τ) (θ d z ε T : ℝ)
    (hn : 2 ≤ θ * (τ : ℝ) * n) (hw' : 1 ≤ θ * (τ : ℝ) * w) (hT : T ≤ ε / 3)
    (p : ℝ≥0∞)
    (hcap : ∀ o : Vertex 1, ENNReal.ofReal (1 / 2) ≤
      P (intSupportJoinCap μ t b q hq o (intSupportJoinDisplacements t w θ (τ : ℝ) n) T))
    (hmid : p ≤ P (intGridEpi μ t b q w hq hw (intDuration τ n)
      ((intDuration τ n : ℤ) + (intDuration h n : ℤ)) ⁻¹'
        intSupportJoinHit d z (θ * (τ : ℝ) / 2) (ε / 3))) :
    let m := intDuration (h + 2 * τ) n
    ENNReal.ofReal (1 / 2) * p * ENNReal.ofReal (1 / 2) ≤
      P {ω | intFreeCost μ t b q hq ω 0
        (vtx m (round ((m : ℝ) * t + d * w))) ≤ z + ε} := by
  let a : ℤ := intDuration τ n
  let c : ℤ := a + (intDuration h n : ℤ)
  let m := intDuration (h + 2 * τ) n
  let k := round ((m : ℝ) * t + d * w)
  let v := vtx m k
  let D := intSupportJoinDisplacements t w θ (τ : ℝ) n
  let A := intSupportJoinCap μ t b q hq 0 D T
  let B := intSupportJoinCap μ t b q hq v D T
  let M := intGridEpi μ t b q w hq hw a c ⁻¹' intSupportJoinHit d z (θ * (τ : ℝ) / 2) (ε / 3)
  have hAm : MeasurableSet A := intSupportJoin_cap_measurable μ t b q hq 0 D T
  have hBm : MeasurableSet B := intSupportJoin_cap_measurable μ t b q hq v D T
  have hMm : MeasurableSet M := (intSupportJoin_hit_open d z _ _).measurableSet.preimage
    (int_measurable_gridEpi μ t b q w hq hw a c)
  have hAl : IsLowerSet A := intSupportJoin_cap_lower μ t b q hq 0 D T
  have hBl : IsLowerSet B := intSupportJoin_cap_lower μ t b q hq v D T
  have hMl : IsLowerSet M := intSupportJoin_hit_grid_lower μ t b q w hq hw a c d z _ _
  have hprod : ENNReal.ofReal (1 / 2) * p * ENNReal.ofReal (1 / 2) ≤ P ((A ∩ M) ∩ B) := by
    calc
      _ ≤ P A * P M * P B := mul_le_mul' (mul_le_mul' (hcap 0) hmid) (hcap v)
      _ ≤ P (A ∩ M) * P B :=
        mul_le_mul' (measure_mul_measure_le_measure_inter_of_isLowerSet hP hAl hMl hAm hMm) le_rfl
      _ ≤ _ :=
        measure_mul_measure_le_measure_inter_of_isLowerSet hP (hAl.inter hMl) hBl (hAm.inter hMm)
          hBm
  refine hprod.trans (measure_mono ?_)
  rintro ω ⟨⟨hA, hM⟩, hB⟩
  obtain ⟨i, j, hi, hj, hcost⟩ :=
    intSupportJoin_hit_grid_cost μ t b q w hq hw a c d z _ _ ω hM
  obtain ⟨hD₁, hD₂⟩ := intSupportJoin_cap_geometry hh hτ n t w θ d hw hn hw' i j hi hj
  have hleft := (hA (vtx a i) hD₁).1
  have hright := (hB (v - vtx c j) hD₂).2
  rw [zero_add] at hleft
  rw [sub_sub_cancel] at hright
  have htri₁ := intSupportJoin_cost_triangle μ t b q hq ω 0 (vtx a i) v
  have htri₂ := intSupportJoin_cost_triangle μ t b q hq ω (vtx a i) (vtx c j) v
  change intFreeCost μ t b q hq ω 0 v ≤ z + ε
  linarith only [htri₁, htri₂, hleft, hcost, hright, hT]

private theorem intSupportJoin_hit_law {M : ProbabilityMeasure intEpiSpace}
    {Mdisc : ℕ → ProbabilityMeasure intEpiSpace} (hlim : Tendsto Mdisc atTop (𝓝 M))
    {x y z r η : ℝ} (hinv : (M : Measure intEpiSpace).map (intTranslateEpi (-x)) = M)
    (E : intEpiSpace) (hE : E ∈ (M : Measure intEpiSpace).support)
    (hreach : intEpiReach E x y z) (hr : 0 < r) (hη : 0 < η) :
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ j in atTop, ENNReal.ofReal (4 * p) ≤
      (Mdisc j : Measure intEpiSpace) (intSupportJoinHit (y - x) z r η) := by
  let U := intSupportJoinHit (y - x) z r η
  have hU : IsOpen U := intSupportJoin_hit_open (y - x) z r η
  have hs := intSupportJoin_support_translate hE (-x) hinv
  have hx : intEpiReach (intTranslateEpi (-x) E) (x + -x) (y + -x) z := by
    rw [intEpiReach, int_translateEpi_carrier]
    exact ⟨↑((x, y, z) : ℝ × ℝ × ℝ), hreach, rfl⟩
  have hx' : intEpiReach (intTranslateEpi (-x) E) 0 (y - x) z := by
    simpa only [add_neg_cancel, sub_eq_add_neg] using hx
  have hm : intTranslateEpi (-x) E ∈ U :=
    ⟨0, y - x, z, by simpa only [abs_zero] using hr,
      by simpa only [sub_self, abs_zero] using hr, by simpa only [sub_self, abs_zero] using hη, hx'⟩
  have hpos := (Measure.mem_support_iff_forall _).1 hs U (hU.mem_nhds hm)
  have hfin := measure_ne_top (M : Measure intEpiSpace) U
  have hreal := ENNReal.toReal_pos hpos.ne' hfin
  let p := ((M : Measure intEpiSpace) U).toReal / 8
  refine ⟨p, div_pos hreal (by norm_num), ?_⟩
  have hlt : ENNReal.ofReal (4 * p) < (M : Measure intEpiSpace) U := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hreal).2 (by dsimp only [p]; linarith only [hreal])
  let : MetricSpace intEpiSpace := TopologicalSpace.metrizableSpaceMetric intEpiSpace
  have hliminf := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hU
  exact (eventually_lt_of_lt_liminf (hlt.trans_le hliminf)).mono fun _ hj => hj.le

/-- A supported strip hit can be joined to prescribed rounded endpoints using free caps. -/
theorem int_support_point_connection_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_int_free_connect :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K : ℝ, 1 ≤ K → ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧
          ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 →
            ∀ n : ℕ, n₀ ≤ n → ∀ q w : ℝ, ∀ hq : 0 < q,
            0 < w → scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1
              n t ≤ K * q →
            (n : ℝ) * secondDiff μ t (w / n) = q →
            ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
              let b := symmSecant μ t (w / n)
              P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - a * n| ≤ θ * a * n ∧
                |(d.2 0 : ℝ) - t * d.1| ≤ θ * a * w ∧
                (C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω x (x + d) ∨
                  C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω (x - d) x)} ≤
                ENNReal.ofReal (C * Real.exp (-v)))
    (h_int_limit_epi_symmetries :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (n N : ℕ → ℕ) (t : ℕ → ℝ)
        (hq : ∀ j, 0 < scaleR μ (n j) (t j))
        (_hwidth : Tendsto (fun j => scaleR μ (n j) (t j) ^ 2) atTop atTop)
        (L : ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → ProbabilityMeasure intEpiSpace)
        (_hmap : ∀ j, (Ldisc j : Measure intEpiSpace) =
          P.map (intNaturalEpi μ (n j) (t j) (hq j) (N j)))
        (_hlim : Tendsto Ldisc atTop (𝓝 L)),
        (∀ d : ℝ, (L : Measure intEpiSpace).map (intTranslateEpi d) = L) ∧
          (L : Measure intEpiSpace).map intReverseEpi = L)
    (h_int_tendsto_translated_strip_law :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (n N : ℕ → ℕ) (t : ℕ → ℝ) (a : ℕ → ℤ)
        (hq : ∀ j, 0 < scaleR μ (n j) (t j))
        (_hwidth : Tendsto (fun j => scaleR μ (n j) (t j) ^ 2) atTop atTop)
        (L : ProbabilityMeasure intEpiSpace) (Ldisc Lshift : ℕ → ProbabilityMeasure intEpiSpace)
        (_hmap : ∀ j, (Ldisc j : Measure intEpiSpace) =
          P.map (intNaturalEpi μ (n j) (t j) (hq j) (N j)))
        (_hshift : ∀ j, (Lshift j : Measure intEpiSpace) =
          let q := scaleR μ (n j) (t j)
          let w := q ^ 2
          P.map (intGridEpi μ (t j) (symmSecant μ (t j) (w / n j)) q w
            (hq j) (sq_pos_of_pos (hq j)) (a j) (a j + N j)))
        (_hlim : Tendsto Ldisc atTop (𝓝 L)),
        Tendsto Lshift atTop (𝓝 L))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (K : ℝ) (hK : 1 ≤ K)
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.val (n j))))
    (hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h)))
    (h : {h : ℚ // 0 < h}) (E : intEpiSpace)
    (hE : E ∈ (L h : Measure intEpiSpace).support)
    (x y z : ℝ) (hreach : intEpiReach E x y z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ τ : ℚ, 0 < τ ∧ ∃ p : ℝ, 0 < p ∧
      ∀ᶠ j in atTop, ∀ a i : ℤ,
        let m := intDuration (h.val + 2 * τ) (n j)
        let q := scaleR μ (n j) (t j)
        let w := q ^ 2
        let b := symmSecant μ (t j) (w / n j)
        let u := vtx a i
        let v := vtx (a + m) (i + round ((m : ℝ) * t j + (y - x) * w))
        ENNReal.ofReal p ≤ P {ω | intFreeCost μ (t j) b q (hq j) ω u v ≤ z + ε} := by
  obtain ⟨C, θ, hC, hθ, _, hconnect⟩ := h_int_free_connect F hexp hatom P hP μ hμ K hK
  obtain ⟨τ, v, hτ, hτ₁, hv, hbudget, hfail⟩ := intSupportJoin_cap_parameters hC hε
  have hτR : 0 < (τ : ℝ) := by exact_mod_cast hτ
  obtain ⟨n₀, hn₀, hcap⟩ := hconnect (τ : ℝ) hτR hτ₁
  let a : ℕ → ℤ := fun j => intDuration τ (n j)
  let N : ℕ → ℕ := fun j => intDuration h.val (n j)
  let q : ℕ → ℝ := fun j => scaleR μ (n j) (t j)
  let w : ℕ → ℝ := fun j => q j ^ 2
  let b : ℕ → ℝ := fun j => symmSecant μ (t j) (w j / n j)
  have hw (j : ℕ) : 0 < w j := sq_pos_of_pos (hq j)
  have hwidth : Tendsto w atTop atTop := intSupportJoin_width μ n t hn ht K hK hcmp
  let G (j : ℕ) := intGridEpi μ (t j) (b j) (q j) (w j) (hq j) (hw j) (a j) (a j + N j)
  have hG (j : ℕ) : Measurable (G j) :=
    int_measurable_gridEpi μ (t j) (b j) (q j) (w j) (hq j) (hw j) (a j) (a j + N j)
  let Lshift (j : ℕ) : ProbabilityMeasure intEpiSpace :=
    ⟨P.map (G j), (Measure.isProbabilityMeasure_map_iff (hG j).aemeasurable).2 inferInstance⟩
  have hlimshift : Tendsto Lshift atTop (𝓝 (L h)) :=
    h_int_tendsto_translated_strip_law F P hP μ n N t a hq hwidth (L h)
      (fun j => Ldisc j h) Lshift (fun j => hmap j h) (fun _ => rfl) (hlim h)
  have hinv := (h_int_limit_epi_symmetries F P hP μ n N t hq hwidth
    (L h) (fun j => Ldisc j h) (fun j => hmap j h) (hlim h)).1 (-x)
  have hθτ : 0 < θ * (τ : ℝ) := mul_pos hθ hτR
  obtain ⟨p, hp, hmid⟩ := intSupportJoin_hit_law hlimshift hinv E hE hreach
    (show 0 < θ * (τ : ℝ) / 2 by positivity) (show 0 < ε / 3 by positivity)
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  refine ⟨τ, hτ, p, hp, ?_⟩
  filter_upwards [hmid, hcmp, hn.eventually_ge_atTop n₀, (hnR.const_mul_atTop
    hθτ).eventually_ge_atTop 2,
    (hwidth.const_mul_atTop hθτ).eventually_ge_atTop 1] with j hjmid hjcmp hjn hjlong hjwide
  intro a₀ i
  have hjnR : 1 ≤ (n j : ℝ) := by exact_mod_cast hn₀.trans hjn
  have hroot : (n j : ℝ) * secondDiff μ (t j) (w j / n j) = q j :=
    (scaleR_spec μ (zero_lt_one.trans_le hjnR) (t j)).2
  have hqB : q j ≤ envelopeB μ (1 / 10) 1 (n j) (t j) := by
    simpa only [scaleRA_one] using
      scaleRA_le_envelopeB μ (by norm_num : (0 : ℝ) < 1 / 10) zero_lt_one hjnR (t j)
  have hqBK := hqB.trans (le_mul_of_one_le_left ((hq j).le.trans hqB) hK)
  let T := C * (τ : ℝ) ^ (1 / 10 : ℝ) * v ^ 2
  have hcap' (o : Vertex 1) : ENNReal.ofReal (1 / 2) ≤
      P (intSupportJoinCap μ (t j) (b j) (q j) (hq j) o
        (intSupportJoinDisplacements (t j) (w j) θ (τ : ℝ) (n j)) T) := by
    apply intSupportJoin_cap_measure P μ (t j) (b j) (q j) (hq j) o _ T
    refine (measure_mono ?_).trans
      ((hcap (t j) (ht j) (n j) hjn (q j) (w j) (hq j) (hw j)
        le_rfl hqBK hjcmp hroot o v hv).trans (ENNReal.ofReal_le_ofReal hfail))
    rintro ω ⟨d, ⟨htime, hspace⟩, hcost⟩
    exact ⟨d, htime, hspace, hcost⟩
  change ENNReal.ofReal (4 * p) ≤ P.map (G j) _ at hjmid
  rw [Measure.map_apply (hG j) (intSupportJoin_hit_open _ _ _ _).measurableSet] at hjmid
  have hjoint := intSupportJoin_one_strip hP μ (t j) (b j) (q j) (w j) (hq j) (hw j)
    (n j) h.property hτ θ (y - x) z ε T hjlong hjwide hbudget (ENNReal.ofReal (4 * p)) hcap' hjmid
  have hp' : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (4 * p) * ENNReal.ofReal (1 / 2) =
      ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 / 2 : ℝ) * (4 * p))]
    congr 1
    ring
  rw [hp'] at hjoint
  let m := intDuration (h.val + 2 * τ) (n j)
  let k := round ((m : ℝ) * t j + (y - x) * w j)
  have htrans := intSupportJoin_measure_cost_translate hP μ (t j) (b j) (q j) (hq j)
    0 (vtx m k) (vtx a₀ i) (z + ε)
  refine hjoint.trans ?_
  rw [htrans, zero_add]
  have hvtx : vtx (m : ℤ) k + vtx a₀ i = vtx (a₀ + m) (i + k) := by
    rw [add_comm]
    rfl
  rw [hvtx]

end FPPLattice
