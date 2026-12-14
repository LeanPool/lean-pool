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
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.Dirs.Direction
import LeanPool.FPPFluctuations.Lattice.Dirs.Estimates
import LeanPool.FPPFluctuations.Lattice.Dirs.Geometry
import LeanPool.FPPFluctuations.Lattice.Dirs.Induction
import LeanPool.FPPFluctuations.Lattice.Dirs.Probability
import LeanPool.FPPFluctuations.Lattice.LocTest.Probability
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Free and strip passage times differ by at most the cost of the two short end connections. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP InnerProductGeometry

private theorem dirs_measure_compare_translate {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (a N i j : ℤ) (b : ℝ≥0∞) :
    P {ω | (passageTime ω (vtx a i) (vtx (a + N) j) : ℝ≥0∞) + b <
      stripTime a (a + N) ω (vtx a i) (vtx (a + N) j)} =
    P {ω | (passageTime ω (vtx 0 i) (vtx N j) : ℝ≥0∞) + b <
      stripTime 0 N ω (vtx 0 i) (vtx N j)} := by
  let S := {ω : Config 1 | (passageTime ω (vtx 0 i) (vtx N j) : ℝ≥0∞) + b <
    stripTime 0 N ω (vtx 0 i) (vtx N j)}
  have hm : MeasurableSet S := by
    have h := ENNReal.continuous_coe.measurable.comp (measurable_passageTime (vtx 0 i) (vtx N j))
    exact measurableSet_lt (h.add_const b) (measurable_stripTime 0 N _ _)
  have he : translate (vtx a 0) ⁻¹' S = {ω | (passageTime ω (vtx a i) (vtx (a + N) j) : ℝ≥0∞) + b <
      stripTime a (a + N) ω (vtx a i) (vtx (a + N) j)} := by
    ext ω
    have h (x z : ℤ) : vtx x z + vtx a 0 = vtx (x + a) z := by
      apply Prod.ext
      · rfl
      · funext k
        exact add_zero _
    simp only [S, mem_preimage, mem_ofPred_eq, passageTime_translate, stripTime_translate, h,
      zero_add, show (vtx a 0).1 = a from rfl, add_comm N a]
  rw [← he]
  exact (IsIIDWeights.measurePreserving_translate hP (vtx a 0)).measure_preimage
    hm.nullMeasurableSet

/-- Aperture l.207 and lattice Corollary freeapprox. A finite polynomial family follows by a union
bound.
-/
theorem exists_measure_stripTime_gt_passageTime_add_le_of_bounds (F : Measure ℝ≥0)
  [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
    (α L : ℝ) (hα : 0 < α) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧
      ∀ n : ℕ, 2 ≤ n → ∀ a i j : ℤ, |((j : ℝ) - i) / n - t₀| ≤ L * (n : ℝ) ^ (-α) →
        P {ω | (passageTime ω (vtx a i) (vtx (a + n) j) : ℝ≥0∞) +
            ENNReal.ofReal (C * Real.log n ^ C) < stripTime a (a + n) ω (vtx a i) (vtx (a + n) j)} ≤
          ENNReal.ofReal (Cq * (n : ℝ) ^ (-q)) := by
  let aS := (1 / 2 + min δ 0.6) / 2
  have haS : 1 / 2 < aS := by dsimp [aS]; linarith only [lt_min hδ (by norm_num : (1 / 2 : ℝ) <
    0.6)]
  have haS₁ : aS < 0.6 := by dsimp [aS]; linarith only [min_le_right δ (0.6 : ℝ)]
  have haSδ : aS < δ := by dsimp [aS]; linarith only [min_le_left δ (0.6 : ℝ), hδ]
  obtain ⟨v, _, θ, C₀, c₁, Cs, c, c₂, R₀, hθ, hC₀, hc₁, hCs, hc, hc₂, _, htest⟩ :=
    exists_measure_not_locGood_le F hexp hatom aS haS haS₁
  obtain ⟨A, T, hA, hT, hloc⟩ :=
    exists_regAbove_estimates μ v θ aS C₀ c₁ Cs hθ haS haS₁ hC₀ hc₁ hCs
  obtain ⟨B, η, U, hB, hη, _, _, _, hdir⟩ :=
    exists_angle_le_of_regAbove_of_bounds μ t₀ ht₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG α L hα hL
      v θ aS C₀ c₁ Cs hθ haS haS₁ haSδ hC₀ hc₁ hCs
  let d := 2 / c₂
  let C := max (4 * A) d
  have hC : 0 < C := (by positivity : 0 < 4 * A).trans_le (le_max_left _ _)
  let l (n : ℕ) := Real.log n ^ d
  have hlim := (tendsto_rpow_atTop (show 0 < d by positivity)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hwidth : ∀ᶠ n : ℕ in atTop, 4 * l n ≤ n := by
    have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h := hCast.eventually ((isLittleO_log_rpow_rpow_atTop d (show (0 : ℝ) < 1 by
      norm_num)).bound
      (show (0 : ℝ) < 1 / 4 by norm_num))
    filter_upwards [h] with n hn
    change ‖l n‖ ≤ (1 / 4 : ℝ) * ‖(n : ℝ) ^ (1 : ℝ)‖ at hn
    simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hn
    linarith only [(le_abs_self (l n)).trans hn]
  have hangleSmall : ∀ᶠ n : ℕ in atTop, B * l n ^ (-η) ≤ 1 / 4 := by
    have h := hlim.eventually (dirs_eventually_mul_rpow_le (C := B) (by norm_num : (0 : ℝ) < 1 / 4)
      hη)
    simpa only [Function.comp_def, l, neg_zero, Real.rpow_zero, mul_one] using h
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ)
  refine ⟨C, hC, ?_⟩
  intro q hq
  have hbad := dirs_measure_not_regAbove_le P μ v θ aS C₀ c₁ Cs c c₂ R₀ hC₀ hc hc₂
      (htest P hP μ hμ) q hq
  have hlarge : ∀ᶠ n : ℕ in atTop, max T U ≤ l n ∧ 4 * l n ≤ n ∧ B * l n ^ (-η) ≤ 1 / 4 ∧
      1 ≤ Real.log n ∧ ∀ (N : ℤ), 2 ≤ N → ∀ p : Vertex 1,
        P {ω | ¬ RegAbove μ v θ aS C₀ c₁ Cs N p (l n) ω} ≤ ENNReal.ofReal (2 * C₀ * (n : ℝ) ^ (-q))
          := by
    filter_upwards [hlim.eventually_ge_atTop (max T U), hwidth, hangleSmall, hlog, hbad] with n
    exact fun h₁ h₂ h₃ h₄ h₅ => ⟨h₁, h₂, h₃, h₄, h₅⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hlarge
  let Cq := max (4 * C₀) ((n₀ : ℝ) ^ q)
  refine ⟨Cq, (by positivity : 0 < 4 * C₀).trans_le (le_max_left _ _), ?_⟩
  intro n hn a i j hs
  rw [dirs_measure_compare_translate hP]
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  by_cases hnlarge : n₀ ≤ n
  · obtain ⟨hl, hw, hsmall, hlogn, hprob⟩ := hn₀ n hnlarge
    let x := vtx 0 i
    let y := vtx (0 + (n : ℤ)) j
    have hy₁ : y.1 = n := zero_add _
    have hn' : 2 ≤ (n : ℤ) := by exact_mod_cast hn
    have hxl : InStrip 0 n x := ⟨le_rfl, show 0 ≤ (n : ℤ) by omega⟩
    have hyr : InStrip 0 n y := by
      change 0 ≤ y.1 ∧ y.1 ≤ n
      rw [hy₁]
      omega
    have hl₁ : 1 ≤ l n := hT.trans ((le_max_left _ _).trans hl)
    have hgood : ∀ ω, RegAbove μ v θ aS C₀ c₁ Cs n x (l n) ω →
        RegAbove μ v θ aS C₀ c₁ Cs n y (l n) ω →
        stripTime 0 n ω x y ≤ (passageTime ω x y : ℝ≥0∞) + ENNReal.ofReal (C * Real.log n ^ C) := by
      intro ω hx hy
      obtain ⟨γ, hp, he⟩ := dirs_exists_free_geodesic (by linarith : 0 ≤ aS)
        (by linarith : aS < 1) hc₁ hCs hx x y
      have hxy : x.1 < y.1 := by rw [hy₁]; change 0 < (n : ℤ); omega
      obtain ⟨u, hu, w, hw', hux, hwy, ζ, hζ, hcost⟩ := exists_stripCrossing_walkCost_le γ (ω :=
        ω) hxy
      have hdir' := hdir (n : ℤ) hn' 0 i j (by simpa only [Int.cast_natCast] using hs) (l n)
        ((le_max_right _ _).trans hl) (by simpa only [Int.cast_natCast] using hw) ω hx
      have hds := hdir' hy γ hp he
      have hface (z : Pt 1) (hz : z.fst = 0)
          (ha : l n ≤ ‖z‖ → angle z (pt2 1 t₀) ≤ B * ‖z‖ ^ (-η)) : ‖z‖ ≤ l n := by
        by_contra! h
        have hne : z ≠ 0 := by intro he'; rw [he', norm_zero] at h; linarith
        have hpow := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < l n) h.le (by linarith : -η ≤ 0)
        have hq := (ha h.le).trans ((mul_le_mul_of_nonneg_left hpow hB.le).trans hsmall)
        exact (dirs_fst_pos_of_angle_le ht₀ hne hq).ne' hz
      have hu' : ‖point u - point x‖ ≤ l n := hface _ (by change (u.1 : ℝ) - x.1 = 0; rw [hux,
        sub_self])
        (hds u hu).1
      have hw'' : ‖point w - point y‖ ≤ l n := by
        rw [norm_sub_rev]
        exact hface _ (by change (y.1 : ℝ) - w.1 = 0; rw [hwy, sub_self]) (hds w hw').2
      have hus : InStrip 0 n u := by simpa only [InStrip, hux] using hxl
      have hws : InStrip 0 n w := by simpa only [InStrip, hwy] using hyr
      have hpow := Real.rpow_le_rpow_of_exponent_le hl₁ (show aS ≤ 1 by linarith)
      rw [Real.rpow_one] at hpow
      have hb (p z : Vertex 1) (hr : RegAbove μ v θ aS C₀ c₁ Cs n p (l n) ω)
          (hps : InStrip 0 n p) (hzs : InStrip 0 n z) (hz : ‖point z - point p‖ ≤ l n) :
          stripTime 0 n ω p z ≤ ENNReal.ofReal (2 * A * l n) := by
        have hh := ((hloc n hn' p (l n) ((le_max_left _ _).trans hl) ω hr (l n) le_rfl p z
          (by simpa using (show 0 ≤ l n by linarith)) hz).2.2.2 hps hzs).1
        rw [← ENNReal.ofReal_toReal (stripTime_lt_top (by simpa using hn') ω hps hzs).ne]
        apply ENNReal.ofReal_le_ofReal
        nlinarith only [hh, mul_le_mul_of_nonneg_left (add_le_add hz hpow) (show 0 ≤
          A by positivity)]
      have hcst : 4 * A * l n ≤ C * Real.log n ^ C := by
        exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hlogn (le_max_right _
          _))
          (by linarith) hC.le
      have hjoin := (stripTime_triangle 0 n ω x u y).trans
        (add_le_add_right (stripTime_triangle 0 n ω u w y) _)
      have hζ' : IsStripWalk 0 n ζ := by simpa only [show x.1 = 0 from rfl, hy₁] using hζ
      have hmid := (stripTime_le_walkCost 0 n ω ζ hζ').trans (ENNReal.coe_le_coe.mpr (he ▸ hcost))
      have htail := hb y w hy hyr hws hw''
      rw [stripTime_symm] at htail
      calc
        _ ≤ ENNReal.ofReal (2 * A * l n) + ((passageTime ω x y : ℝ≥0∞) + ENNReal.ofReal (2 * A * l
          n)) :=
          hjoin.trans (add_le_add (hb x u hx hxl hus hu') (add_le_add hmid htail))
        _ = (passageTime ω x y : ℝ≥0∞) + (ENNReal.ofReal (2 * A * l n) + ENNReal.ofReal (2 * A * l
          n)) := by
          ac_rfl
        _ ≤ _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact add_le_add_right (ENNReal.ofReal_le_ofReal (by linarith only [hcst])) _
    refine ((measure_mono (t := {ω | ¬ RegAbove μ v θ aS C₀ c₁ Cs n x (l n) ω} ∪
      {ω | ¬ RegAbove μ v θ aS C₀ c₁ Cs n y (l n) ω}) ?_).trans (measure_union_le _ _)).trans ?_
    · intro ω hω
      by_contra h
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
      have hh := hgood ω h.1 h.2
      exact (not_lt_of_ge (by simpa only [x, y, zero_add] using hh)) hω
    · refine (add_le_add (hprob _ hn' x) (hprob _ hn' y)).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hh := mul_le_mul_of_nonneg_right (le_max_left (4 * C₀) ((n₀ : ℝ) ^ q))
        (Real.rpow_nonneg hnpos.le (-q))
      linarith only [hh]
  · have hpow : (n : ℝ) ^ q ≤ Cq :=
      (Real.rpow_le_rpow hnpos.le (by exact_mod_cast (lt_of_not_ge hnlarge).le) hq.le).trans
        (le_max_right _ _)
    refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (n : ℝ) ^ q * (n : ℝ) ^ (-q) := by rw [← Real.rpow_add hnpos, add_neg_cancel,
        Real.rpow_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hnpos.le _)

end FPPLattice
