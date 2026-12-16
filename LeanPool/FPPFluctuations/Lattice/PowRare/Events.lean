/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTest.Certificate
public import LeanPool.FPPFluctuations.Lattice.CorCoarse.Regularity
public import LeanPool.FPPFluctuations.Lattice.PowRare.Decay
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry
import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Local failure events for power tests and the largest coarse failure. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators

namespace FPPLattice

open CurvatureVariance

/-- Event that a nearby vertex fails the fine-scale regularity test at a comparable scale. -/
@[expose] def powRareFineEvent (μ : PtNorm 1) (n K r : ℕ) (A a l M : ℝ)
    (x : Vertex 1) : Set (Config 1) :=
  {ω | ∃ s : ℕ, s ≤ r ∧ l ≤ s ∧ (r : ℝ) ≤ M * s ∧
    ∃ y ∈ stripCompareBox x 1, ¬ PowLocalTest μ n y s K A (powDelta a s) ω}

theorem powRare_mem_box_zero {x z : Vertex 1} {r : ℕ} :
    z ∈ corBox 0 x r ↔ z ∈ stripCompareBox x r := by
  rw [mem_corBox_iff, pow_mem_box_iff]
  simp only [corColumn, zero_mul, add_zero, abs_le]
  omega

theorem powRareFineEvent_measurable (μ : PtNorm 1) (n K r : ℕ) (A a l M : ℝ)
    (x : Vertex 1) : MeasurableSet (powRareFineEvent μ n K r A a l M x) := by
  classical
  rw [show powRareFineEvent μ n K r A a l M x = ⋃ s : ℕ, {ω | s ≤ r ∧ l ≤ s ∧
      (r : ℝ) ≤ M * s ∧ ∃ y ∈ stripCompareBox x 1,
        ¬ PowLocalTest μ n y s K A (powDelta a s) ω} by
      ext ω
      simp only [powRareFineEvent, mem_iUnion, mem_ofPred_eq]]
  apply MeasurableSet.iUnion
  intro s
  rw [show {ω : Config 1 | s ≤ r ∧ l ≤ s ∧ (r : ℝ) ≤ M * s ∧
    ∃ y ∈ stripCompareBox x 1, ¬ PowLocalTest μ n y s K A (powDelta a s) ω} =
    {ω | s ≤ r ∧ l ≤ s ∧ (r : ℝ) ≤ M * s} ∩
      ⋃ y : {y // y ∈ stripCompareBox x 1}, {ω | ¬ PowLocalTest μ n y s K A (powDelta a s) ω} by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, Subtype.exists]
      tauto]
  exact measurable_const.setOf.inter (MeasurableSet.iUnion fun y =>
    (measurableSet_powLocalTest μ n y s K A (powDelta a s)).compl)

theorem powRareFineEvent_congr {μ : PtNorm 1} {n K r : ℕ} {A a l M : ℝ}
    {x : Vertex 1} {ω ξ : Config 1} (hr : 2 ≤ r)
    (h : ∀ e ∈ corInternalEdges (corBox 0 x ((K + 1) * r)), ω e = ξ e) :
    ω ∈ powRareFineEvent μ n K r A a l M x ↔ ξ ∈ powRareFineEvent μ n K r A a l M x := by
  have ht (s : ℕ) (hs : s ≤ r) (y : Vertex 1) (hy : y ∈ stripCompareBox x 1) :=
    powLocalTest_congr μ n y s K A (powDelta a s) (ω := ω) (ξ := ξ) (by
      intro e he
      apply h e
      intro z hz
      have hy' := powRare_mem_box_zero.mpr hy
      have hz' := powRare_mem_box_zero.mpr (he z hz)
      have hadd := corCoarse_radius_sub_le_add 0 x y z
      change corRadius 0 (y - x) ≤ 1 at hy'
      change corRadius 0 (z - y) ≤ K * s + 1 at hz'
      change corRadius 0 (z - x) ≤ (K + 1) * r
      rw [Nat.add_mul, one_mul]
      have hKs := Nat.mul_le_mul_left K hs
      omega)
  constructor
  · rintro ⟨s, hs, hls, hMs, y, hy, hbad⟩
    exact ⟨s, hs, hls, hMs, y, hy, mt (ht s hs y hy).mpr hbad⟩
  · rintro ⟨s, hs, hls, hMs, y, hy, hbad⟩
    exact ⟨s, hs, hls, hMs, y, hy, mt (ht s hs y hy).mp hbad⟩

theorem powRareFineEvent_measure {P : Measure (Config 1)}
    {μ : PtNorm 1} {n K r : ℕ} {A a l M b d D : ℝ}
    (hl : 2 ≤ l) (hlr : l ≤ r) (hM : 0 < M) (hb : 0 ≤ b) (hd : 0 < d) (hD : 0 < D)
    (hpoly : (r : ℝ) ≤ Real.exp (d / (2 * M) * powRareRate b r))
    (hf : ∀ s : ℕ, l ≤ s → ∀ y : Vertex 1,
      P {ω | ¬ PowLocalTest μ n y s K A (powDelta a s) ω} ≤
        ENNReal.ofReal (D * Real.exp (-(d * powRareRate b s)))) (x : Vertex 1) :
    P (powRareFineEvent μ n K r A a l M x) ≤
      ENNReal.ofReal (18 * D * Real.exp (-(d / (2 * M) * powRareRate b r))) := by
  classical
  let S := (Finset.range (r + 1)).filter (fun s : ℕ => l ≤ s ∧ (r : ℝ) ≤ M * s)
  let Y := stripCompareBox x 1
  let E (p : ℕ × Vertex 1) := {ω | ¬ PowLocalTest μ n p.2 p.1 K A (powDelta a p.1) ω}
  let T := ENNReal.ofReal (D * Real.exp (-(d / M * powRareRate b r)))
  have hsub : powRareFineEvent μ n K r A a l M x ⊆ ⋃ p ∈ S ×ˢ Y, E p := by
    rintro ω ⟨s, hs, hls, hMr, y, hy, hw⟩
    refine mem_iUnion.mpr ⟨(s, y), mem_iUnion.mpr ⟨?_, hw⟩⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hls, hMr⟩, hy⟩
  have hterm (p : ℕ × Vertex 1) (hp : p ∈ S ×ˢ Y) : P (E p) ≤ T := by
    obtain ⟨hs, hls, hMs⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hp).1
    have hsr : (p.1 : ℝ) ≤ r := by
      exact_mod_cast (show p.1 ≤ r by
        have := Finset.mem_range.mp hs
        omega)
    have hrate := powRareRate_le_mul hb (show 1 < (p.1 : ℝ) by linarith) hsr hMs
    have hrate' : d / M * powRareRate b r ≤ d * powRareRate b p.1 := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hM).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hrate hd.le]
    exact (hf p.1 hls p.2).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg hrate')) hD.le))
  have hcard : ((S ×ˢ Y).card : ℝ) ≤ 18 * r := by
    have hS : S.card ≤ r + 1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have hY : Y.card ≤ 9 := (stripCompare_card_box_le x 1).trans (by decide)
    have hr : 1 ≤ r := by
      exact_mod_cast (show (1 : ℝ) ≤ r by linarith)
    exact_mod_cast (show (S ×ˢ Y).card ≤ 18 * r by
      rw [Finset.card_product]
      exact (Nat.mul_le_mul hS hY).trans (by omega))
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  change ((S ×ˢ Y).card : ℝ≥0∞) * ENNReal.ofReal _ ≤ _
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  let t := d / (2 * M) * powRareRate b r
  have he : -(d / M * powRareRate b r) = -t + -t := by dsimp [t]; ring
  rw [he, Real.exp_add]
  calc
    _ ≤ (18 * r) * (D * (Real.exp (-t) * Real.exp (-t))) := by
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (18 * D * Real.exp (-t)) * ((r : ℝ) * Real.exp (-t)) := by ring
    _ ≤ _ := by
      apply mul_le_of_le_one_right (by positivity)
      calc
        _ ≤ Real.exp t * Real.exp (-t) := mul_le_mul_of_nonneg_right hpoly (by positivity)
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem powRare_ae_coarse_finite {P : Measure (Config 1)} {μ : PtNorm 1}
    {N : ℤ} {ε C D d : ℝ} {K R : ℕ} (hD : 0 < D) (hd : 0 < d)
    (hprob : ∀ x : Vertex 1, corInStrip 0 0 N x → ∀ r : ℕ, R ≤ r →
      P {ω | ¬corCoarse μ 0 N ε C K ω x r} ≤ ENNReal.ofReal (D * Real.exp (-(d * (r : ℝ))))) :
    ∀ᵐ ω ∂P, ∀ x : Vertex 1, corInStrip 0 0 N x →
      {j : ℕ | ¬corCoarse μ 0 N ε C K ω x (2 ^ j)}.Finite := by
  apply ae_all_iff.mpr
  intro x
  by_cases hx : corInStrip 0 0 N x
  · let E (j : ℕ) := {ω | ¬corCoarse μ 0 N ε C K ω x (2 ^ (j + R))}
    let f (j : ℕ) := D * Real.exp (-(d * (j : ℝ)))
    have hf : Summable f := by
      simpa only [f, mul_neg, mul_comm _ d] using
        (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hd)).mul_left D
    have hsum : (∑' j, P (E j)) ≤ ENNReal.ofReal (∑' j, f j) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by dsimp [f]; positivity) hf]
      apply tsum_le_tsum
      intro j
      have hrad : j + R ≤ 2 ^ (j + R) := (j + R).lt_two_pow_self.le
      refine (hprob x hx _ (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hj : (j : ℝ) ≤ ((2 ^ (j + R) : ℕ) : ℝ) := by
        exact_mod_cast (show j ≤ 2 ^ (j + R) by omega)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left hj hd.le))) hD.le
    filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum)] with ω
      hω _
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hω
    refine (Finset.range (j₀ + R)).finite_toSet.subset ?_
    intro j hj
    apply Finset.mem_range.mpr
    by_contra! h
    have hs := hj₀ (j - R) (by omega)
    have he : j - R + R = j := by omega
    change ¬corCoarse μ 0 N ε C K ω x (2 ^ j) at hj
    exact hs (by simpa only [E, he, mem_ofPred_eq] using hj)
  · exact Eventually.of_forall fun _ h => (hx h).elim

theorem powRare_promote_scale {μ : PtNorm 1} {N : ℤ} {ε C : ℝ} {K : ℕ}
    {x : Vertex 1} {ω : Config 1} {j : ℕ}
    (hf : {i : ℕ | ¬corCoarse μ 0 N ε C K ω x (2 ^ i)}.Finite) :
    ∃ i : ℕ, j ≤ i ∧ corRegularAbove μ 0 N ε C K ω x (2 * 2 ^ i) ∧
      (i = j ∨ ¬corCoarse μ 0 N ε C K ω x (2 ^ i)) := by
  classical
  have hp {i i' : ℕ} (h : i ≤ i') : (2 : ℕ) ^ i ≤ 2 ^ i' :=
    Nat.pow_le_pow_right (by decide) h
  by_cases h : corRegularAbove μ 0 N ε C K ω x (2 * 2 ^ j)
  · exact ⟨j, le_rfl, h, Or.inl rfl⟩
  · simp only [corRegularAbove, not_forall] at h
    obtain ⟨i, hi, hib⟩ := h
    have hi' : j ≤ i := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (by omega)
    let B := hf.toFinset
    have hib' : i ∈ B := (Set.Finite.mem_toFinset hf).mpr hib
    obtain ⟨m, hm, hmax⟩ := B.exists_max_image id ⟨i, hib'⟩
    refine ⟨m, hi'.trans (hmax _ hib'), ?_, Or.inr ((Set.Finite.mem_toFinset hf).mp hm)⟩
    intro k hk
    by_contra hbad
    have hidx : k ≤ m := hmax k ((Set.Finite.mem_toFinset hf).mpr hbad)
    have hkm := hp hidx
    have hpos : 0 < (2 : ℕ) ^ m := by positivity
    omega

end FPPLattice
