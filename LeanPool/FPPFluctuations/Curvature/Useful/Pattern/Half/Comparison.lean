/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.Point
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import LeanPool.FPPFluctuations.Lattice.Classical.Bump
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Pt2
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantLimit
import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Inputs.AeExistsIsPathWalkCostEqPassageTime
import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.Classical.BumpLaw
import LeanPool.FPPFluctuations.Lattice.Classical.BumpPassage
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.StrictCmp
import LeanPool.FPPFluctuations.Lattice.StrictCmp.Passage
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.Archimedean

/-! # Passage-time comparison for a threshold increase of the weights

The deterministic walk inequality is the last assertion of the pinned planar draft's
heavy-edge lemma (pl:282). Its application to old geodesics gives the second comparison
(pl:286). The small-atom case follows from the landed lattice comparison.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance CurvatureVariance.Infra.FPP
  FPPLattice
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

/-- `b:strict`, last sentence (pl:282): any walk has at least `T⁺(x,y) − T(π)` heavy traversals. -/
theorem passageTime_bumpConfig_sub_walkCost_le_heavyCount (v : ℝ≥0) (ω : Config 1)
    {x y : Vertex 1} (γ : (latticeGraph 1).Walk x y) :
    (passageTime (bumpConfig v ω) x y : ℝ) - walkCost ω γ ≤ heavyCount v ω γ := by
  rw [sub_le_iff_le_add, add_comm, ← walkCost_bumpConfig]
  exact NNReal.coe_le_coe.mpr (passageTime_le_walkCost (bumpConfig v ω) γ)

/-- Immediate producer for `F{τ_*} < 1/2` (CV-HALF), from the landed strict-comparison package. -/
theorem exists_strictComparison_of_atom_lt_half_planar (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) :
    ∃ v : ℝ≥0, minWeight F < v ∧ 0 < F (Ici v) ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
        ∀ μ μp : PtNorm 1, IsTimeConstant P μ → IsTimeConstant (P.map (bumpConfig v)) μp →
          ∀ a b : ℝ, μ.val (pt2 a b) + c * ‖pt2 a b‖ ≤ μp.val (pt2 a b) ∧
            (minWeight F : ℝ) * (|a| + |b|) + c * ‖pt2 a b‖ ≤ μ.val (pt2 a b) := by
  obtain ⟨v, hv, hmass, θ, c, C, hθ, _, _, hcmp⟩ :=
    exists_strictComparison_of_atom_lt_half F hexp hatom
  obtain ⟨k, hk, hgap⟩ := exists_gap_of_atom_lt_half F hatom
  refine ⟨v, hv, hmass, min θ k, lt_min hθ hk, fun P _ hP μ μp hμ hμp a b => ⟨?_, ?_⟩⟩
  · exact (add_le_add_right (mul_le_mul_of_nonneg_right (min_le_left θ k) (norm_nonneg _)) _).trans
      ((hcmp P hP).2.1 μ μp hμ hμp (pt2 a b))
  · have hn : ‖pt2 a b‖ ≤ |a| + |b| := by
      rw [apGeom_pt2_norm, Real.sqrt_le_left (by positivity)]
      nlinarith only [sq_abs a, sq_abs b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]
    calc
      _ ≤ (minWeight F : ℝ) * (|a| + |b|) + k * (|a| + |b|) :=
        add_le_add_right (mul_le_mul (min_le_right θ k) hn (norm_nonneg _) hk.le) _
      _ = ((minWeight F : ℝ) + k) * (|a| + |b|) := (add_mul _ _ _).symm
      _ ≤ _ := hgap P hP μ hμ a b

private theorem half_add_one_le_bumpWeight_iff (v x : ℝ≥0) :
    v + 1 ≤ bumpWeight v x ↔ v ≤ x := by
  by_cases hx : v ≤ x
  · simp only [bumpWeight, hx, ite_true, add_le_add_iff_right]
  · have hlt : bumpWeight v x < v + 1 := by
      rw [bumpWeight, ite_eq_right hx, add_zero]
      exact (lt_of_not_ge hx).trans_le (le_add_of_nonneg_right zero_le)
    simp only [hx, not_le.mpr hlt]

theorem heavyCount_add_one_bumpConfig (v : ℝ≥0) (ω : Config 1) {x y : Vertex 1}
    (γ : (latticeGraph 1).Walk x y) :
    heavyCount (v + 1) (bumpConfig v ω) γ = heavyCount v ω γ := by
  simp only [heavyCount, bumpConfig, half_add_one_le_bumpWeight_iff]

private theorem half_measurable_bumpWeight (v : ℝ≥0) : Measurable (bumpWeight v) :=
  measurable_id.add (Measurable.ite measurableSet_Ici measurable_const measurable_const)

private theorem half_bumpWeight_eq_of_lt {v x : ℝ≥0} (hx : x < v) : bumpWeight v x = x := by
  simp only [bumpWeight, ite_eq_right hx.not_ge, add_zero]

private theorem half_le_bumpWeight (v x : ℝ≥0) : x ≤ bumpWeight v x :=
  le_add_of_nonneg_right zero_le

private theorem half_preimage_bumpWeight_Iio {v a : ℝ≥0} (ha : a ≤ v) :
    bumpWeight v ⁻¹' Iio a = Iio a := by
  ext x
  change bumpWeight v x < a ↔ x < a
  exact ⟨fun hx => (half_le_bumpWeight v x).trans_lt hx,
    fun hx => (half_bumpWeight_eq_of_lt (hx.trans_le ha)).symm ▸ hx⟩

theorem minWeight_map_bumpWeight (F : Measure ℝ≥0) [IsProbabilityMeasure F] (v : ℝ≥0)
    (hv : minWeight F < v) :
    minWeight (F.map (bumpWeight v)) = minWeight F := by
  have hb (a : ℝ≥0) (ha : a ≤ v) : (F.map (bumpWeight v)) (Iio a) = F (Iio a) := by
    rw [Measure.map_apply (half_measurable_bumpWeight v) measurableSet_Iio,
      half_preimage_bumpWeight_Iio ha]
  have hbounded : BddAbove {a : ℝ≥0 | F (Iio a) = 0} := by
    have hcover : (⋃ n : ℕ, Iio (n : ℝ≥0)) = univ := by
      ext t
      simp only [mem_iUnion, mem_Iio, mem_univ, iff_true]
      exact exists_nat_gt t
    obtain ⟨n, hn⟩ : ∃ n : ℕ, F (Iio (n : ℝ≥0)) ≠ 0 := by
      by_contra! h
      have hz := measure_iUnion_null h
      rw [hcover, measure_univ] at hz
      exact one_ne_zero hz
    exact ⟨n, fun a ha => le_of_not_gt fun hna => hn (measure_mono_null (Iio_subset_Iio hna.le) ha)⟩
  have hnonzero : F (Iio v) ≠ 0 := fun h => hv.not_ge (le_csSup hbounded h)
  have heq : {a : ℝ≥0 | (F.map (bumpWeight v)) (Iio a) = 0} = {a : ℝ≥0 | F (Iio a) = 0} := by
    ext a
    change (F.map (bumpWeight v)) (Iio a) = 0 ↔ F (Iio a) = 0
    by_cases ha : a ≤ v
    · rw [hb a ha]
    · have hsub : Iio v ⊆ Iio a := Iio_subset_Iio (le_of_not_ge ha)
      have hmap : (F.map (bumpWeight v)) (Iio v) ≠ 0 := (hb v le_rfl).symm ▸ hnonzero
      exact ⟨fun h => (hmap (measure_mono_null hsub h)).elim,
        fun h => (hnonzero (measure_mono_null hsub h)).elim⟩
  unfold minWeight
  rw [heq]

theorem map_bumpWeight_apply_singleton_minWeight (F : Measure ℝ≥0)
    (v : ℝ≥0) (hv : minWeight F < v) :
    (F.map (bumpWeight v)) {minWeight F} = F {minWeight F} := by
  rw [Measure.map_apply (half_measurable_bumpWeight v) (measurableSet_singleton _)]
  congr 1
  ext x
  simp only [mem_preimage, mem_singleton_iff]
  constructor
  · intro hx
    have hxv := ((half_le_bumpWeight v x).trans_eq hx).trans_lt hv
    rwa [half_bumpWeight_eq_of_lt hxv] at hx
  · rintro rfl
    exact half_bumpWeight_eq_of_lt hv

-- A common denominator scales each rational pair to a lattice point.
theorem patternLe_of_lattice (f g : ℝ → ℝ → ℝ)
    (hf : Continuous (fun q : ℝ × ℝ => f q.1 q.2)) (hg : Continuous (fun q : ℝ × ℝ => g q.1 q.2))
    (hfmul : ∀ t a b, 0 < t → f (t * a) (t * b) = t * f a b)
    (hgmul : ∀ t a b, 0 < t → g (t * a) (t * b) = t * g a b)
    (h : ∀ a b : ℤ, f a b ≤ g a b) : ∀ a b : ℝ, f a b ≤ g a b := by
  intro a b
  refine DenseRange.induction_on₂ (p := fun a b => f a b ≤ g a b)
    (Rat.denseRange_cast (𝕜 := ℝ)) (isClosed_le hf hg) ?_ a b
  intro u w
  let t : ℝ := (u.den : ℝ) * (w.den : ℝ)
  have hu : 0 < (u.den : ℝ) := Nat.cast_pos.mpr u.den_pos
  have hw : 0 < (w.den : ℝ) := Nat.cast_pos.mpr w.den_pos
  have ht : 0 < t := mul_pos hu hw
  have htu : t * (u : ℝ) = ((u.num * (w.den : ℤ) : ℤ) : ℝ) := by
    dsimp [t]
    rw [Rat.cast_def, Int.cast_mul, Int.cast_natCast]
    field_simp
  have htw : t * (w : ℝ) = ((w.num * (u.den : ℤ) : ℤ) : ℝ) := by
    dsimp [t]
    rw [Rat.cast_def, Int.cast_mul, Int.cast_natCast]
    field_simp
  apply le_of_mul_le_mul_left _ ht
  rw [← hfmul _ _ _ ht, ← hgmul _ _ _ ht, htu, htw]
  exact h _ _

private theorem half_continuous_norm_pt2 (μ : PtNorm 1) :
    Continuous (fun q : ℝ × ℝ => μ.val (pt2 q.1 q.2)) := by
  have h : Continuous (fun q : ℝ × ℝ => fun _ : Fin 1 => q.2) :=
    continuous_pi fun _ => continuous_snd
  have h' : Continuous (fun q : ℝ × ℝ => WithLp.toLp 2 (fun _ : Fin 1 => q.2)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp h
  have hpt : Continuous (fun q : ℝ × ℝ => pt2 q.1 q.2) :=
    (WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin 1))).comp
      (continuous_fst.prodMk h')
  exact (continuousOn_univ.mp (μ.val.convexOn.continuousOn isOpen_univ)).comp hpt

private theorem half_norm_pt2_mul (μ : PtNorm 1) (t a b : ℝ) (ht : 0 < t) :
    μ.val (pt2 (t * a) (t * b)) = t * μ.val (pt2 a b) := by
  rw [← apGeom_pt2_smul, map_smul_eq_mul, Real.norm_of_nonneg ht.le]

private theorem half_abs_add_mul (t a b : ℝ) (ht : 0 < t) :
    |t * a| + |t * b| = t * (|a| + |b|) := by
  rw [abs_mul, abs_mul, abs_of_nonneg ht.le, mul_add]

private theorem half_point_vtx (a b : ℤ) : point (vtx a b) = pt2 a b := by
  refine pt_ext rfl ?_
  ext j
  rfl

private theorem half_l1Dist_nsmul (n : ℕ) (z : Vertex 1) :
    (l1Dist 0 (n • z) : ℝ) = n * (l1Dist 0 z : ℝ) := by
  rw [strictCmp_l1Dist_eq, strictCmp_l1Dist_eq]
  change |((n • z.1 : ℤ) : ℝ)| + |((n • z.2 0 : ℤ) : ℝ)| = _
  simp [abs_mul, mul_add]

private theorem half_walkCost_lower {v τ : ℝ≥0} {ω : Config 1} (hω : ∀ e, τ ≤ ω e)
    {x y : Vertex 1} (γ : (latticeGraph 1).Walk x y) :
    (τ : ℝ) * γ.length + ((v : ℝ) - τ) * heavyCount v ω γ ≤ (walkCost ω γ : ℝ) := by
  induction γ with
  | nil => simp [heavyCount, walkCost]
  | @cons u w y h γ ih =>
    let e : Edge 1 := ⟨s(u, w), h⟩
    let d : (latticeGraph 1).Dart := ⟨(u, w), h⟩
    let keep (t : (latticeGraph 1).Dart) := decide (v ≤ ω ⟨t.edge, t.edge_mem⟩)
    have hcount : heavyCount v ω (γ.cons h) =
        heavyCount v ω γ + (if v ≤ ω e then 1 else 0) := by
      change ((d :: γ.darts).filter keep).length = (γ.darts.filter keep).length + _
      rw [List.filter_cons]
      change (if decide (v ≤ ω e) = true then d :: γ.darts.filter keep
        else γ.darts.filter keep).length = _
      by_cases hv : v ≤ ω e
      · simp only [hv, decide_true, ite_true, List.length_cons]
      · simp only [hv, decide_false, Bool.false_eq_true, ite_false, add_zero]
    rw [walkCost_cons, NNReal.coe_add, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one,
      hcount]
    change _ ≤ (ω e : ℝ) + (walkCost ω γ : ℝ)
    by_cases hv : v ≤ ω e
    · simp only [hv, ite_true, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      linarith only [ih, NNReal.coe_le_coe.mpr hv]
    · simp only [hv, ite_false, add_zero, mul_add, mul_one]
      linarith only [ih, NNReal.coe_le_coe.mpr (hω e)]

private theorem half_tendsto_mean_error_div (C r : ℝ) (hC : 0 ≤ C) (hr : 0 < r) :
    Tendsto (fun n : ℕ => C * Real.sqrt (n * r) * Real.log (2 + n * r) / n) atTop (𝓝 0) := by
  let s (n : ℕ) : ℝ := 2 + n * r
  have hs : Tendsto s atTop atTop :=
    tendsto_atTop_add_const_left _ 2 (tendsto_natCast_atTop_atTop.atTop_mul_const hr)
  have hlog : Tendsto (fun n => Real.log (s n) / Real.sqrt (s n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
      ((isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero.comp hs)
  have hupper := hlog.const_mul (C * (r + 2))
  rw [mul_zero] at hupper
  apply squeeze_zero' _ _ hupper
  · exact Eventually.of_forall fun n => by
      have hlog : 0 ≤ Real.log (2 + (n : ℝ) * r) :=
        Real.log_nonneg (by linarith only [mul_nonneg (Nat.cast_nonneg n) hr.le])
      positivity
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hs' : 0 < s n := by dsimp [s]; positivity
    have hsqrt := Real.sqrt_pos.2 hs'
    have hlog : 0 ≤ Real.log (s n) :=
      Real.log_nonneg (by dsimp [s]; linarith only [mul_nonneg hn'.le hr.le])
    have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hratio : s n / n ≤ r + 2 := by
      apply (div_le_iff₀ hn').2
      dsimp [s]
      linarith only [show (r + 2) * (n : ℝ) = n * r + 2 * n by ring, hn₁]
    calc
      _ ≤ C * Real.sqrt (s n) * Real.log (s n) / n := by
        dsimp only [s]
        gcongr
        linarith
      _ = C * (s n / n) * (Real.log (s n) / Real.sqrt (s n)) := by
        field_simp [hn'.ne', hsqrt.ne']
        linear_combination C * Real.log (s n) * Real.sq_sqrt hs'.le
      _ ≤ _ := by gcongr

private theorem half_tendsto_normalized_mean (A : Vertex 1 → ℝ) (μ : PtNorm 1) (C : ℝ)
    (hC : 0 ≤ C) (h0 : A 0 = 0)
    (hA : ∀ z ≠ 0, μ.val (point z) ≤ A z ∧
      A z ≤ μ.val (point z) + C * Real.sqrt ‖point z‖ * Real.log (2 + ‖point z‖))
    (z : Vertex 1) :
    Tendsto (fun n : ℕ => A (n • z) / n) atTop (𝓝 (μ.val (point z))) := by
  by_cases hz : z = 0
  · simp [hz, h0, point_zero]
  let r := ‖point z‖
  have hr : 0 < r := norm_point_pos hz
  have herr := (half_tendsto_mean_error_div C r hC hr).const_add (μ.val (point z))
  rw [add_zero] at herr
  have hbounds : ∀ᶠ n : ℕ in atTop, μ.val (point z) ≤ A (n • z) / n ∧
      A (n • z) / n ≤ μ.val (point z) + C * Real.sqrt (n * r) * Real.log (2 + n * r) / n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnz : n • z ≠ 0 := by
      intro heq
      have hnorm : ‖point (n • z)‖ = (n : ℝ) * r := by
        rw [point_nsmul, norm_smul, Real.norm_of_nonneg hn'.le]
      rw [heq, point_zero, norm_zero] at hnorm
      exact (mul_pos hn' hr).ne' hnorm.symm
    have h := hA (n • z) hnz
    rw [point_nsmul, map_smul_eq_mul, norm_smul, Real.norm_of_nonneg hn'.le] at h
    change (n : ℝ) * μ.val (point z) ≤ A (n • z) ∧
      A (n • z) ≤ (n : ℝ) * μ.val (point z) + C * Real.sqrt (n * r) * Real.log (2 + n * r) at h
    refine ⟨(le_div_iff₀ hn').2 (by simpa only [mul_comm] using h.1), ?_⟩
    have hdiv := div_le_div_of_nonneg_right h.2 hn'.le
    rwa [add_div, mul_comm (n : ℝ), mul_div_cancel_right₀ _ hn'.ne'] at hdiv
  exact tendsto_const_nhds.squeeze' herr (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

private theorem half_tendsto_passage_means (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (v : ℝ≥0)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ μp : PtNorm 1) (hμ : IsTimeConstant P μ) (hμp : IsTimeConstant (P.map (bumpConfig v)) μp)
    (z : Vertex 1) :
    Tendsto (fun n : ℕ => (∫ ω, (passageTime ω 0 (n • z) : ℝ) ∂P) / n) atTop
      (𝓝 (μ.val (point z))) ∧
    Tendsto (fun n : ℕ => (∫ ω, (passageTime (bumpConfig v ω) 0 (n • z) : ℝ) ∂P) / n) atTop
      (𝓝 (μp.val (point z))) := by
  obtain ⟨C, hC, hbase⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  obtain ⟨Cp, hCp, hbump⟩ := integral_passageTime_bumpConfig_sub_timeConstant_bounds F hW v
  constructor
  · refine half_tendsto_normalized_mean (fun z => ∫ ω, (passageTime ω 0 z : ℝ) ∂P) μ C hC.le
      (by simp [passageTime_self]) (fun u hu => ?_) z
    simpa only [point_zero, sub_zero] using hbase P hP μ hμ 0 u hu.symm
  · refine half_tendsto_normalized_mean (fun z => ∫ ω, (passageTime (bumpConfig v ω) 0 z : ℝ) ∂P)
      μp Cp hCp.le (by simp [passageTime_self]) (fun u hu => ?_) z
    simpa only [point_zero, sub_zero] using hbump P hP μp hμp 0 u hu.symm

private theorem half_integral_old_geodesic_lower (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (v : ℝ≥0) (hv : minWeight F ≤ v)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (z : Vertex 1) :
    (minWeight F : ℝ) * (l1Dist 0 z : ℝ) + ((v : ℝ) - minWeight F) *
        ((∫ ω, (passageTime (bumpConfig v ω) 0 z : ℝ) ∂P) -
          (∫ ω, (passageTime ω 0 z : ℝ) ∂P)) ≤
      ∫ ω, (passageTime ω 0 z : ℝ) ∂P := by
  let d : ℝ := (v : ℝ) - minWeight F
  let L : ℝ := (minWeight F : ℝ) * (l1Dist 0 z : ℝ)
  have hd : 0 ≤ d := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hv)
  have hI := integrable_passageTime_of_exp F hW.1 P hP 0 z
  have hIp := integrable_passageTime_bumpConfig_of_exp F hW.1 P hP v 0 z
  have hae : ∀ᵐ ω ∂P, L + d * ((passageTime (bumpConfig v ω) 0 z : ℝ) -
        passageTime ω 0 z) ≤ (passageTime ω 0 z : ℝ) := by
    filter_upwards [ae_minWeight_le_config hP,
      CurvatureVariance.ae_exists_isPath_walkCost_eq_passageTime le_rfl F hW.2 P hP]
      with ω hω hgeo
    obtain ⟨γ, _, hγ⟩ := hgeo 0 z
    rw [← hγ]
    exact (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (l1Dist_le_length γ))
      (NNReal.coe_nonneg _)) (mul_le_mul_of_nonneg_left
        (passageTime_bumpConfig_sub_walkCost_le_heavyCount v ω γ) hd)).trans
      (half_walkCost_lower hω γ)
  have hD : Integrable (fun ω => d * ((passageTime (bumpConfig v ω) 0 z : ℝ) -
      passageTime ω 0 z)) P := by
    simpa only [Pi.sub_apply] using (hIp.sub hI).const_mul d
  have hi := integral_mono_ae ((integrable_const L).add hD) hI hae
  change (∫ ω, L + d * ((passageTime (bumpConfig v ω) 0 z : ℝ) - passageTime ω 0 z) ∂P) ≤
    ∫ ω, (passageTime ω 0 z : ℝ) ∂P at hi
  rw [integral_add (integrable_const L) hD, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_sub hIp hI] at hi
  exact hi

theorem bump_sub_mul_le_timeConstant_sub_minWeight (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (v : ℝ≥0) (hv : minWeight F ≤ v)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ μp : PtNorm 1) (hμ : IsTimeConstant P μ) (hμp : IsTimeConstant (P.map (bumpConfig v)) μp)
    (a b : ℝ) :
    ((v : ℝ) - minWeight F) * (μp.val (pt2 a b) - μ.val (pt2 a b)) ≤
      μ.val (pt2 a b) - (minWeight F : ℝ) * (|a| + |b|) := by
  let d : ℝ := (v : ℝ) - minWeight F
  let τ : ℝ := minWeight F
  refine patternLe_of_lattice (fun a b => d * (μp.val (pt2 a b) - μ.val (pt2 a b)))
    (fun a b => μ.val (pt2 a b) - τ * (|a| + |b|))
    (continuous_const.mul ((half_continuous_norm_pt2 μp).sub (half_continuous_norm_pt2 μ)))
    ((half_continuous_norm_pt2 μ).sub (continuous_const.mul (continuous_fst.abs.add
      continuous_snd.abs)))
    ?_ ?_ ?_ a b
  · intro t x y ht
    rw [half_norm_pt2_mul μp t x y ht, half_norm_pt2_mul μ t x y ht]
    ring
  · intro t x y ht
    rw [half_norm_pt2_mul μ t x y ht, half_abs_add_mul t x y ht]
    ring
  · intro x y
    let z := vtx x y
    change d * (μp.val (pt2 x y) - μ.val (pt2 x y)) ≤ μ.val (pt2 x y) - τ * (|↑x| + |↑y|)
    rw [← half_point_vtx x y, ← show (l1Dist 0 z : ℝ) = |(x : ℝ)| + |(y : ℝ)| from
      strictCmp_l1Dist_eq z]
    obtain ⟨hm, hmp⟩ := half_tendsto_passage_means F hW v P hP μ μp hμ hμp z
    apply le_of_tendsto_of_tendsto ((hmp.sub hm).const_mul d) (hm.sub_const _)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmean := half_integral_old_geodesic_lower F hW v hv P hP (n • z)
    rw [half_l1Dist_nsmul] at hmean
    have hdiv := div_le_div_of_nonneg_right hmean hn'.le
    rw [add_div, mul_left_comm _ (n : ℝ), mul_div_cancel_left₀ _ hn'.ne', mul_div_assoc,
      sub_div] at hdiv
    exact le_sub_iff_add_le'.mpr hdiv

theorem timeConstant_add_le_bump_of_integral (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (v : ℝ≥0) (c C : ℝ)
    (h : ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ z : Vertex 1, c * (l1Dist 0 z : ℝ) - C ≤
        ∫ ω, ((passageTime (bumpConfig v ω) 0 z : ℝ) - passageTime ω 0 z) ∂P)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ μp : PtNorm 1) (hμ : IsTimeConstant P μ) (hμp : IsTimeConstant (P.map (bumpConfig v)) μp)
    (a b : ℝ) :
    μ.val (pt2 a b) + c * (|a| + |b|) ≤ μp.val (pt2 a b) := by
  refine patternLe_of_lattice (fun a b => μ.val (pt2 a b) + c * (|a| + |b|))
    (fun a b => μp.val (pt2 a b))
    ((half_continuous_norm_pt2 μ).add (continuous_const.mul (continuous_fst.abs.add
      continuous_snd.abs)))
    (half_continuous_norm_pt2 μp) ?_ (half_norm_pt2_mul μp) ?_ a b
  · intro t x y ht
    rw [half_norm_pt2_mul μ t x y ht, half_abs_add_mul t x y ht]
    ring
  · intro x y
    let z := vtx x y
    change μ.val (pt2 x y) + c * (|(x : ℝ)| + |(y : ℝ)|) ≤ μp.val (pt2 x y)
    rw [← half_point_vtx x y, ← show (l1Dist 0 z : ℝ) = |(x : ℝ)| + |(y : ℝ)| from
      strictCmp_l1Dist_eq z]
    apply le_sub_iff_add_le'.mp
    obtain ⟨hm, hmp⟩ := half_tendsto_passage_means F hW v P hP μ μp hμ hμp z
    have hl := (tendsto_const_div_atTop_nhds_zero_nat C).const_sub (c * (l1Dist 0 z : ℝ))
    rw [sub_zero] at hl
    apply le_of_tendsto_of_tendsto hl (hmp.sub hm)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hi := h P hP (n • z)
    rw [half_l1Dist_nsmul, integral_sub
      (integrable_passageTime_bumpConfig_of_exp F hW.1 P hP v 0 (n • z))
      (integrable_passageTime_of_exp F hW.1 P hP 0 (n • z))] at hi
    have hdiv := div_le_div_of_nonneg_right hi hn'.le
    rwa [sub_div, mul_left_comm _ (n : ℝ), mul_div_cancel_left₀ _ hn'.ne', sub_div] at hdiv

end FPPCurvature
