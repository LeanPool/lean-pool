/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HeatLocal.CenterCell
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.ConjugatingWeights
public import LeanPool.KPZDirectedLandscape.TASEP.QPower.Defs
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HeatTail.HeatParameters
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HeatTail.HeatTailMajorant
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HeatLocal.HeatSplit
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HeatTail.ContinuumHeat
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.WalkClt.GeometricLaw
import Mathlib.MeasureTheory.Function.Floor

/-! The two exact lattice factors for the conjugated ordered heat term. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The two packed discrete heat factors at a middle height. -/
noncomputable def discreteHeatFactors {k m : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (ξ b : Fin m → ℝ) (i j : Fin m) (z : ℝ) :
    (Fin m × ℝ → ℝ) × (Fin m × ℝ → ℝ) :=
  let n := packedLabel h ε r (ξ j) (b j)
  let d := packedLabel h ε r (ξ i) (b i) - n
  let l := n + d / 2
  let w := heatMiddleCell h ε r l z
  let M := Real.sqrt (packedConjugatingWeight ξ (i, z) * packedConjugatingWeight ξ (j, z))
  (fun u => if ξ i < ξ j ∧ u.1 = i then
    (Real.sqrt ε.val)⁻¹ * TASEP.qPower (d - d / 2) w (packedCell h ε (ξ i) (b i) u.2) *
      packedConjugatingWeight ξ u / M else 0,
   fun v => if ξ i < ξ j ∧ v.1 = j then
    (Real.sqrt ε.val)⁻¹ * TASEP.qPower (d / 2) (packedCell h ε (ξ j) (b j) v.2) w *
      M / packedConjugatingWeight ξ v else 0)

theorem heatTail_discrete_measurable {k m : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (ξ b : Fin m → ℝ) (i j : Fin m) :
    Measurable (fun w : ℝ × (Fin m × ℝ) => (discreteHeatFactors h ε r ξ b i j w.1).1 w.2) ∧
    Measurable (fun w : ℝ × (Fin m × ℝ) => (discreteHeatFactors h ε r ξ b i j w.1).2 w.2) := by
  let X := ℝ × (Fin m × ℝ)
  let d := packedLabel h ε r (ξ i) (b i) - packedLabel h ε r (ξ j) (b j)
  let l := packedLabel h ε r (ξ j) (b j) + d / 2
  have hw : Measurable (fun w : X => heatMiddleCell h ε r l w.1) :=
    (measurable_heatMiddleCell h ε r l).comp measurable_fst
  have hp (s : Fin m) : Measurable (fun w : X => packedCell h ε (ξ s) (b s) w.2.2) :=
    measurable_const.sub (Int.measurable_floor.comp
      ((measurable_snd.comp measurable_snd).sub_const _ |>.div_const _))
  have hM : Measurable (fun w : X => Real.sqrt
      (packedConjugatingWeight ξ (i, w.1) * packedConjugatingWeight ξ (j, w.1))) := by
    exact Real.continuous_sqrt.measurable.comp
      (((packedConjugatingWeight_measurable ξ).comp (measurable_const.prodMk measurable_fst)).mul
       ((packedConjugatingWeight_measurable ξ).comp (measurable_const.prodMk measurable_fst)))
  have hpw := (packedConjugatingWeight_measurable ξ).comp (measurable_snd : Measurable (Prod.snd : X
    → _))
  have hq₁ : Measurable (fun w : X =>
      TASEP.qPower (d - d / 2) (heatMiddleCell h ε r l w.1) (packedCell h ε (ξ i) (b i) w.2.2)) :=
    (Measurable.of_discrete : Measurable (fun pq : ℤ × ℤ => TASEP.qPower (d - d / 2) pq.1
      pq.2)).comp
      (hw.prodMk (hp i))
  have hq₂ : Measurable (fun w : X =>
      TASEP.qPower (d / 2) (packedCell h ε (ξ j) (b j) w.2.2) (heatMiddleCell h ε r l w.1)) :=
    (Measurable.of_discrete : Measurable (fun pq : ℤ × ℤ => TASEP.qPower (d / 2) pq.1 pq.2)).comp
      ((hp j).prodMk hw)
  have htag (s : Fin m) : MeasurableSet {w : X | ξ i < ξ j ∧ w.2.1 = s} := by
    by_cases hij : ξ i < ξ j
    · simp only [hij, true_and]
      exact (measurableSet_singleton s).preimage (measurable_fst.comp measurable_snd)
    · simp [hij]
  exact ⟨(((hq₁.const_mul _).mul hpw).div hM).ite (htag i) measurable_const,
    (((hq₂.const_mul _).mul hM).div hpw).ite (htag j) measurable_const⟩

private theorem heatTail_tendsto_of_box {f : TASEP.Positive → ℝ} {a : ℝ}
    (h : ∀ η > (0 : ℝ), ∀ᶠ ε in positiveAtZero, |f ε - a| ≤ η) :
    Tendsto f positiveAtZero (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [h (η / 2) (by positivity)] with ε he
  rw [Real.dist_eq]
  linarith

theorem heatTail_discrete_tendsto {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (i j : Fin m) (z : ℝ) (u : Fin m × ℝ) :
    Tendsto (fun ε => (discreteHeatFactors h ε r ξ b i j z).1 u) positiveAtZero
      (𝓝 ((continuumHeatFactors ξ i j z).1 u)) ∧
    Tendsto (fun ε => (discreteHeatFactors h ε r ξ b i j z).2 u) positiveAtZero
      (𝓝 ((continuumHeatFactors ξ i j z).2 u)) := by
  by_cases hij : ξ i < ξ j
  · let t : TASEP.Positive := ⟨(ξ j - ξ i) / 2, div_pos (sub_pos.mpr hij) two_pos⟩
    let d := fun ε => packedLabel h ε r (ξ i) (b i) - packedLabel h ε r (ξ j) (b j)
    let l := fun ε => packedLabel h ε r (ξ j) (b j) + d ε / 2
    let R := max |z| |u.2|
    have hR : 0 ≤ R := (abs_nonneg z).trans (le_max_left _ _)
    have hbox (η : ℝ) (hη : 0 < η) :=
      packedHeat_halfCell_local_limits h r hij (b i) (b j) R η hR hη
    have h₁ : Tendsto (fun ε => (Real.sqrt ε.val)⁻¹ * TASEP.qPower (d ε - d ε / 2)
        (heatMiddleCell h ε r (l ε) z) (packedCell h ε (ξ i) (b i) u.2))
        positiveAtZero (𝓝 (heatKernel t u.2 z)) := by
      apply heatTail_tendsto_of_box
      intro η hη
      filter_upwards [hbox η hη] with ε he
      rw [heatTail_kernel_swap t u.2 z]
      exact (he u.2 u.2 z (le_max_right _ _) (le_max_right _ _) (le_max_left _ _)).2
    have h₂ : Tendsto (fun ε => (Real.sqrt ε.val)⁻¹ * TASEP.qPower (d ε / 2)
        (packedCell h ε (ξ j) (b j) u.2) (heatMiddleCell h ε r (l ε) z))
        positiveAtZero (𝓝 (heatKernel t z u.2)) := by
      apply heatTail_tendsto_of_box
      intro η hη
      filter_upwards [hbox η hη] with ε he
      rw [heatTail_kernel_swap t z u.2]
      exact (he u.2 u.2 z (le_max_right _ _) (le_max_right _ _) (le_max_left _ _)).1
    constructor
    · by_cases hi : u.1 = i
      · simpa only [discreteHeatFactors, continuumHeatFactors, hij, hi, true_and, ite_true,
          dite_true, l, d] using (h₁.mul_const _).div_const _
      · simp only [discreteHeatFactors, continuumHeatFactors, hij, hi, true_and, ite_false,
          dite_true]
        exact tendsto_const_nhds
    · by_cases hj : u.1 = j
      · simpa only [discreteHeatFactors, continuumHeatFactors, hij, hj, true_and, ite_true,
          dite_true, l, d] using (h₂.mul_const _).div_const _
      · simp only [discreteHeatFactors, continuumHeatFactors, hij, hj, true_and, ite_false,
          dite_true]
        exact tendsto_const_nhds
  · simp only [discreteHeatFactors, continuumHeatFactors, hij, false_and, ite_false,
      dite_false, Pi.zero_apply]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

private theorem heatTail_shift_exp {C : ℝ} (hC : 0 ≤ C) {x y d f : ℝ}
    (hd : d ≤ 1) (hxy : |x - y| ≤ 5 * d) (hf : f ≤ C * Real.exp (-|x|)) :
    f ≤ (C * Real.exp 5) * Real.exp (-|y|) := by
  have ht := abs_sub_le y x 0
  rw [sub_zero, sub_zero, abs_sub_comm y x] at ht
  have ht' := ht.trans (add_le_add_left hxy |x|)
  have he : |y| ≤ |x| + 5 := by linarith only [ht', hd]
  rw [mul_assoc, ← Real.exp_add]
  exact hf.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC)

private theorem heatTail_raw_bounds {k : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) {x y : ℝ} (hxy : x < y) (b c : ℝ) :
    let D := fun ε => packedLabel h ε r x b - packedLabel h ε r y c
    let a := fun ε => D ε / 2
    let a' := fun ε => D ε - a ε
    let l := fun ε => packedLabel h ε r y c + a ε
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in positiveAtZero, ∀ u v z : ℝ,
      (let f := (Real.sqrt ε.val)⁻¹ * TASEP.qPower (a ε)
        (packedCell h ε y c v) (heatMiddleCell h ε r (l ε) z)
       0 ≤ f ∧ f ≤ C * Real.exp (-|z - v|)) ∧
      (let f := (Real.sqrt ε.val)⁻¹ * TASEP.qPower (a' ε)
        (heatMiddleCell h ε r (l ε) z) (packedCell h ε x b u)
       0 ≤ f ∧ f ≤ C * Real.exp (-|u - z|)) := by
  dsimp only
  let d := fun ε : TASEP.Positive => Real.sqrt ε.val
  let t : TASEP.Positive := ⟨(y - x) / 2, div_pos (sub_pos.mpr hxy) two_pos⟩
  let D := fun ε => packedLabel h ε r x b - packedLabel h ε r y c
  let a := fun ε => D ε / 2
  let a' := fun ε => D ε - a ε
  let l := fun ε => packedLabel h ε r y c + a ε
  have hd (ε : TASEP.Positive) : 0 < d ε := Real.sqrt_pos_of_pos ε.property
  have hd₀ : Tendsto d positiveAtZero (𝓝 0) := by
    simpa only [Real.sqrt_zero] using heatLocal_mesh_tendsto.sqrt
  obtain ⟨_, ha, ha'⟩ := heatLocal_packedLabel_halves h r hxy b c
  have hd₂ (ε : TASEP.Positive) : d ε ^ 2 = ε.val := Real.sq_sqrt ε.property.le
  obtain ⟨C₁, hC₁, h₁⟩ := heatTail_qPower_majorant hd hd₀ t a (by simpa only [hd₂] using ha)
  obtain ⟨C₂, hC₂, h₂⟩ := heatTail_qPower_majorant hd hd₀ t a' (by simpa only [hd₂] using ha')
  refine ⟨max C₁ C₂ * Real.exp 5, mul_pos (hC₁.trans_le (le_max_left _ _)) (Real.exp_pos _), ?_⟩
  filter_upwards [h₁, h₂, heatTail_half_displacement h r hxy b c,
    hd₀.eventually_lt_const zero_lt_one] with ε hε₁ hε₂ hδ hε u v z
  have e₁ := hε₁ (packedCell h ε y c v) (heatMiddleCell h ε r (l ε) z)
  have e₂ := hε₂ (heatMiddleCell h ε r (l ε) z) (packedCell h ε x b u)
  have hδ' := hδ u v z
  exact ⟨⟨e₁.1, heatTail_shift_exp (hC₁.trans_le (le_max_left _ _)).le hε.le hδ'.1
      (e₁.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)))⟩,
    ⟨e₂.1, heatTail_shift_exp (hC₂.trans_le (le_max_right _ _)).le hε.le hδ'.2
      (e₂.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)))⟩⟩

private theorem heatTail_weighted_bound (p : ℕ) {C f w : ℝ}
    (x z : ℝ) (hf : 0 ≤ f) (hf' : f ≤ C * Real.exp (-|x|))
    (hw : w ^ 2 ≤ (2 * (1 + x ^ 2)) ^ p / (1 + z ^ 2)) :
    (f * w) ^ 2 ≤
      (C ^ 2 * 2 ^ p * (2 * p + 2).factorial * Real.exp 1) /
        (1 + z ^ 2) / (1 + x ^ 2) := by
  have hz : 0 < 1 + z ^ 2 := by positivity
  have hx : 0 < 1 + x ^ 2 := by positivity
  have hbase : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by
    nlinarith only [abs_nonneg x, sq_abs x]
  have hfact : (0 : ℝ) < (2 * p + 2).factorial := by
    exact_mod_cast Nat.factorial_pos _
  have he := (div_le_iff₀ hfact).mp
    (Real.pow_div_factorial_le_exp (1 + |x|) (by positivity) (2 * p + 2))
  have hpoly : (2 * (1 + x ^ 2)) ^ p * (1 + x ^ 2) ≤
      2 ^ p * (Real.exp (1 + |x|) * (2 * p + 2).factorial) := by
    rw [mul_pow, mul_assoc, ← pow_succ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (pow_le_pow_left₀ hx.le hbase (p + 1))
    rwa [← pow_mul, show 2 * (p + 1) = 2 * p + 2 by omega]
  rw [mul_pow]
  apply le_trans (mul_le_mul (pow_le_pow_left₀ hf hf' 2) hw (sq_nonneg _) (by positivity))
  rw [mul_pow]
  apply (le_div_iff₀ hx).mpr
  rw [le_div_iff₀ hz]
  calc
    C ^ 2 * Real.exp (-|x|) ^ 2 * ((2 * (1 + x ^ 2)) ^ p / (1 + z ^ 2)) *
        (1 + x ^ 2) * (1 + z ^ 2) =
        C ^ 2 * Real.exp (-|x|) ^ 2 * ((2 * (1 + x ^ 2)) ^ p * (1 + x ^ 2)) := by
      field_simp
    _ ≤ C ^ 2 * Real.exp (-|x|) ^ 2 *
        (2 ^ p * (Real.exp (1 + |x|) * (2 * p + 2).factorial)) :=
      mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ ≤ _ := by
      have hh : Real.exp (-|x|) ^ 2 * Real.exp (1 + |x|) ≤ Real.exp 1 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [abs_nonneg x])
      calc
        _ = (C ^ 2 * 2 ^ p * (2 * p + 2).factorial) *
            (Real.exp (-|x|) ^ 2 * Real.exp (1 + |x|)) := by ring
        _ ≤ _ := by gcongr

theorem heatTail_discrete_sq_bound {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (i j : Fin m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in positiveAtZero, ∀ z (u : Fin m × ℝ),
      (discreteHeatFactors h ε r ξ b i j z).1 u ^ 2 ≤ C / (1 + z ^ 2) / (1 + (u.2 - z) ^ 2) ∧
      (discreteHeatFactors h ε r ξ b i j z).2 u ^ 2 ≤ C / (1 + z ^ 2) / (1 + (u.2 - z) ^ 2) := by
  by_cases hij : ξ i < ξ j
  · obtain ⟨C, hC, hraw⟩ := heatTail_raw_bounds h r hij (b i) (b j)
    let p (s : Fin m) := 2 * ((Finset.univ.filter fun k => ξ k < ξ s).card + 1)
    let K (s : Fin m) := C ^ 2 * 2 ^ p s * ((2 * p s + 2).factorial : ℝ) * Real.exp 1
    have hK (s : Fin m) : 0 < K s := by dsimp [K]; positivity
    refine ⟨max (K i) (K j), (hK i).trans_le (le_max_left _ _), ?_⟩
    filter_upwards [hraw] with ε he z u
    obtain ⟨h₁, h₂⟩ := he u.2 u.2 z
    constructor
    · by_cases hi : u.1 = i
      · have hu : u = (i, u.2) := Prod.ext hi rfl
        simp only [discreteHeatFactors, hij, hi, and_self, ite_true]
        rw [mul_div_assoc]
        apply le_trans (heatTail_weighted_bound (p i) (u.2 - z) z h₂.1 h₂.2 ?_)
        · gcongr
          exact le_max_left _ _
        · conv_lhs => rw [hu]
          exact heatTail_weight_left ξ hij _ _
      · simp only [discreteHeatFactors, hi, and_false, ite_false, zero_pow (by decide : 2 ≠ 0)]
        positivity
    · by_cases hj : u.1 = j
      · have hu : u = (j, u.2) := Prod.ext hj rfl
        simp only [discreteHeatFactors, hij, hj, and_self, ite_true]
        rw [mul_div_assoc, show (u.2 - z) ^ 2 = (z - u.2) ^ 2 by ring]
        apply le_trans (heatTail_weighted_bound (p j) (z - u.2) z h₁.1 h₁.2 ?_)
        · gcongr
          exact le_max_right _ _
        · conv_lhs => rw [hu]
          exact heatTail_weight_right ξ hij _ _
      · simp only [discreteHeatFactors, hj, and_false, ite_false, zero_pow (by decide : 2 ≠ 0)]
        positivity
  · refine ⟨1, one_pos, Eventually.of_forall fun ε z u => ?_⟩
    simp only [discreteHeatFactors, hij, false_and, ite_false, zero_pow (by decide : 2 ≠ 0)]
    exact ⟨by positivity, by positivity⟩

theorem heatTail_discrete_convolution {k m : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (ξ b : Fin m → ℝ) {i j : Fin m} (hij : ξ i < ξ j) (u v : ℝ) :
    let d := packedLabel h ε r (ξ i) (b i) - packedLabel h ε r (ξ j) (b j)
    Integrable (fun z =>
      (discreteHeatFactors h ε r ξ b i j z).1 (i, u) *
        (discreteHeatFactors h ε r ξ b i j z).2 (j, v)) ∧
    (∫ z, (discreteHeatFactors h ε r ξ b i j z).1 (i, u) *
        (discreteHeatFactors h ε r ξ b i j z).2 (j, v)) =
      (Real.sqrt ε.val)⁻¹ * TASEP.qPower d (packedCell h ε (ξ j) (b j) v)
        (packedCell h ε (ξ i) (b i) u) *
          (packedConjugatingWeight ξ (i, u) / packedConjugatingWeight ξ (j, v)) := by
  dsimp only
  let d := packedLabel h ε r (ξ i) (b i) - packedLabel h ε r (ξ j) (b j)
  let l := packedLabel h ε r (ξ j) (b j) + d / 2
  let p := packedCell h ε (ξ j) (b j) v
  let q := packedCell h ε (ξ i) (b i) u
  let w := heatMiddleCell h ε r l
  let s := (Real.sqrt ε.val)⁻¹
  let W := packedConjugatingWeight ξ (i, u) / packedConjugatingWeight ξ (j, v)
  have he (z : ℝ) :
      (discreteHeatFactors h ε r ξ b i j z).1 (i, u) *
        (discreteHeatFactors h ε r ξ b i j z).2 (j, v) =
      W * ((s * TASEP.qPower (d / 2) p (w z)) * (s * TASEP.qPower (d - d / 2) (w z) q)) := by
    simp only [discreteHeatFactors, hij, and_self, ite_true]
    have hm : 0 < Real.sqrt (packedConjugatingWeight ξ (i, z) *
        packedConjugatingWeight ξ (j, z)) :=
      Real.sqrt_pos_of_pos (mul_pos (packedConjugatingWeight_pos ξ _) (packedConjugatingWeight_pos ξ
        _))
    dsimp only [W, s, w, l, d, p, q]
    field_simp [hm.ne']
  simp_rw [he]
  obtain ⟨hint, hval⟩ := scaled_qPower_eq_halfCell_integral h ε r l (d / 2) (d - d / 2) p q
  have hadd : d / 2 + (d - d / 2) = d := by omega
  rw [hadd] at hval
  refine ⟨?_, ?_⟩
  · have hh := hint.const_mul (W * (s * s))
    apply hh.congr
    exact Eventually.of_forall fun z => by
      change _ = W * ((s * TASEP.qPower (d / 2) p (w z)) * (s * TASEP.qPower (d - d / 2) (w z) q))
      ring
  · rw [integral_const_mul, ← hval]
    exact mul_comm _ _

end KPZDirectedLandscape.KPZFixedPoint
