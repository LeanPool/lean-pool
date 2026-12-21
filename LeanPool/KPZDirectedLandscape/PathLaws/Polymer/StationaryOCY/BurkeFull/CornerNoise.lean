/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.Notation
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.CornerGaussian
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.FirstJumpDerivative

/-! # Corner noise -/

@[expose] public section

/-!
# The first-jump noise kernel at a corner

Z, `eq:J-diagonal-limit` and `eq:white-noise-identity`. The Gibbs-density
error is removed before taking the bounded primitive limit.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set Filter TopologicalSpace
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF.Gamma

private theorem positive_primitive_eq_half {f : ℝ → ℝ}
    (he : Function.Even f) (_hi : Integrable f) (hm : (∫ t, f t) = 1)
    {R d : ℝ} (hR : 0 ≤ R) (hs : tsupport f ⊆ Icc (-R) R) (hd : R < d) :
    (∫ t in 0..d, f t) = 1 / 2 := by
  -- Reflection splits the mass of an even probability density equally.
  have heven : (fun t => f |t|) = f := by
    funext t
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, he]
  have hhalf : (∫ t in Ioi 0, f t) = 1 / 2 := by
    have hh := integral_comp_abs (f := f)
    rw [heven, hm] at hh
    linarith only [hh]
  -- The remaining positive tail vanishes past the support radius.
  rw [intervalIntegral.integral_of_le (hR.trans hd.le), ← hhalf,
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : 0 < t
  · by_cases htd : t ≤ d
    · simp only [mem_Ioc, ht, htd, and_self, mem_Ioi, indicator_of_mem]
    · have hz : f t = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        exact (not_le.mpr (hd.trans (lt_of_not_ge htd))) (hs hmem).2
      simp only [mem_Ioc, ht, htd, and_false, not_false_eq_true,
        indicator_of_notMem, mem_Ioi, indicator_of_mem, hz]
  · simp only [mem_Ioc, ht, false_and, not_false_eq_true,
      indicator_of_notMem, mem_Ioi]

/-- At a positive displacement the mollified primitive tends to one half;
at zero its oddness gives zero. This is the primitive limit in Z,
`eq:J-diagonal-limit`. -/
theorem primitive_tendsto_of_nonneg (φ : RealMollifier) (d : ℝ) (hd : 0 ≤ d) :
    Tendsto (fun ε : Scale => (primitiveε φ ε).val d) smoothingLimit
      (𝓝 (if d = 0 then (0 : ℝ) else 1 / 2)) := by
  by_cases hzero : d = 0
  · subst d
    have hz (ε : Scale) : (primitiveε φ ε).val 0 = 0 :=
      intervalIntegral.integral_same
    simp_rw [hz]
    exact tendsto_const_nhds
  · have hpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hzero)
    have hscale : Tendsto (fun ε : Scale => ε.val) smoothingLimit (𝓝 (0 : ℝ)) :=
      (tendsto_comap : Tendsto Subtype.val smoothingLimit (𝓝[>] (0 : ℝ))).mono_right
        nhdsWithin_le_nhds
    have hsmall : ∀ᶠ ε : Scale in smoothingLimit, 2 * φ.radius * ε.val < d :=
      (hscale.const_mul (2 * φ.radius)).eventually
        (by simpa only [mul_zero] using gt_mem_nhds hpos)
    apply tendsto_const_nhds.congr'
    filter_upwards [hsmall] with ε hε
    obtain ⟨_, he, _, hs, hi, hm, _⟩ :=
      φ.covariance_properties_provider ⟨ε.val, ε.property.1⟩
    simp only [hzero, ↓reduceIte]
    exact (positive_primitive_eq_half he hi hm
      (mul_nonneg (mul_nonneg (by norm_num) φ.radius_pos.le) ε.property.1.le) hs hε).symm

private theorem noise_measurable {n : ℕ+} (ψ : Primitive) (x y : ℝ) :
    Measurable (noiseIntegrand (n := n) ψ.val x y) := by
  change Measurable (fun γ : JumpTimes n.val =>
    ψ.val (y + γ ⟨0, n.pos⟩ - x) - ψ.val (y - x))
  exact (ψ.property.1.comp
    ((measurable_const.add (measurable_pi_apply _)).sub measurable_const)).sub
      measurable_const

private theorem noise_bound {n : ℕ+} (ψ : Primitive) (x y : ℝ)
    (γ : JumpTimes n.val) : |noiseIntegrand (n := n) ψ.val x y γ| ≤ 1 := by
  have h₁ := ψ.property.2 (y + jump γ ⟨1, by have := n.pos; omega⟩ - x)
  have h₂ := ψ.property.2 (y - x)
  exact (abs_sub _ _).trans (by linarith only [h₁, h₂])

private theorem ae_first_jump_pos {β : PositiveReal} {n : ℕ+}
    (M : Model β n.val) (y : ℝ) :
    ∀ᵐ (γ : JumpTimes n.val) ∂Q M y 0,
      0 < jump γ (⟨1, by have := n.pos; omega⟩ : Fin (n.val + 1)) := by
  have href : ∀ᵐ γ ∂reference β n.val, γ ∈ simplex n.val := by
    rw [reference_density_provider β n.val n.pos]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (isOpen_simplex n.val).measurableSet)
  have hQ : Q M y 0 ≪ reference β n.val :=
    withDensity_absolutelyContinuous _ _
  filter_upwards [hQ.ae_le href] with γ hγ
  change γ ∈ simplex n.val at hγ
  have hh := hγ (show (0 : Fin (n.val + 1)) <
    (⟨1, by have := n.pos; omega⟩ : Fin (n.val + 1)) from Nat.zero_lt_one)
  rw [jump_zero] at hh
  exact hh

/-- Bounded first-jump tests have vanishing Gibbs-density error under the
actual mollification. This is the total-variation term in Z,
`eq:J-diagonal-limit`, using R, `TV_unif`. -/
theorem noise_density_error_tendsto {β : PositiveReal} {n : ℕ+}
    (M : PolyModel β n.val) (φ : RealMollifier) (x y : ℝ) :
    (∀ ε, Integrable (noiseIntegrand (n := n) (primitiveε φ ε).val x y)
      (Q M.val y 0)) ∧
    Tendsto (fun ε => Jε M φ ε x y -
      ∫ γ, noiseIntegrand (primitiveε φ ε).val x y γ ∂Q M.val y 0)
      smoothingLimit (𝓝 0) := by
  refine ⟨fun ε => (noise_kernel_spec M.val (primitiveε φ ε) x y).1, ?_⟩
  have : smoothingLimit.IsCountablyGenerated := by
    unfold smoothingLimit
    infer_instance
  apply tendsto_of_seq_tendsto
  intro σ hσ
  let ε : ℕ → ℝ≥0 := fun r => ⟨(σ r).val, (σ r).property.1.le⟩
  have hε : Tendsto ε atTop (𝓝 0) := NNReal.tendsto_coe.mp
    (((tendsto_comap : Tendsto Subtype.val smoothingLimit
      (𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds).comp hσ)
  let K : Compacts ℝ := ⟨{y}, isCompact_singleton⟩
  obtain ⟨D, hD, hbε, hb₀, _, _, _, hd⟩ :=
    compact_uniform_mollifier_limits M.val M.property.1 _ ENNReal.toReal_nonneg
      (polynomial_bound M) φ.toFun (mollifier_domain φ) ε hε
      (fun r => (σ r).property.2) K 0
  let Mε := fun r => smoothedModel M φ (σ r)
  have hbε' (r : ℕ) (i : Fin (n.val + 1)) (t : ℝ) :
      |(Mε r).val i t| ≤ D * (1 + |t| ^ (3 / 4 : ℝ)) := hbε r i t
  have hmajor (r : ℕ) :
      |Jε M φ (σ r) x y -
        ∫ γ, noiseIntegrand (primitiveε φ (σ r)).val x y γ ∂Q M.val y 0| ≤
      ∫ γ, ‖densityOn (Mε r) D (zero_le_one.trans hD) (hbε' r) K 0 γ -
        densityOn M.val D (zero_le_one.trans hD) hb₀ K 0 γ‖ ∂reference β n.val := by
    have hdiff := bounded_test_Q_difference_le (Mε r) M.val y 0
      (noiseIntegrand (primitiveε φ (σ r)).val x y)
      (noise_measurable _ x y) 1 (noise_bound _ x y)
    have hprof := integral_density_error_le_profile_error (Mε r) M.val D
      (zero_le_one.trans hD) (hbε' r) hb₀ K 0 ⟨y, mem_singleton y⟩
    exact hdiff.2.2.2.trans ((one_mul _).trans_le hprof.2.2)
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (squeeze_zero (fun _ => abs_nonneg _) hmajor hd)

/-- The first-jump noise kernel tends to one half at the corner and zero
to its right; Z, `eq:J-diagonal-limit`, `eq:white-noise-identity`. -/
theorem noise_pairing_tendsto {β : PositiveReal} {n : ℕ+}
    (M : PolyModel β n.val) (φ : RealMollifier) (x y : ℝ) (hxy : x ≤ y) :
    Tendsto (fun ε => Jε M φ ε x y) smoothingLimit
      (𝓝 (if y = x then (1 / 2 : ℝ) else 0)) := by
  have : smoothingLimit.IsCountablyGenerated := by
    unfold smoothingLimit
    infer_instance
  have : IsProbabilityMeasure (Q M.val y 0) := (Q_probability M.val y 0).2
  have hlim : ∀ᵐ γ ∂Q M.val y 0,
      Tendsto (fun ε => noiseIntegrand (n := n) (primitiveε φ ε).val x y γ)
        smoothingLimit (𝓝 (if y = x then (1 / 2 : ℝ) else 0)) := by
    filter_upwards [ae_first_jump_pos M.val y] with γ hγ
    change 0 < jump γ (⟨1, by have := n.pos; omega⟩ : Fin (n.val + 1)) at hγ
    have hp : 0 < y + jump γ ⟨1, by have := n.pos; omega⟩ - x := by
      linarith only [hxy, hγ]
    have ht := (primitive_tendsto_of_nonneg φ _ hp.le).sub
      (primitive_tendsto_of_nonneg φ (y - x) (sub_nonneg.mpr hxy))
    have hz : y - x = 0 ↔ y = x := sub_eq_zero
    have hv : (1 / 2 : ℝ) - (if y = x then 0 else 1 / 2) =
        (if y = x then 1 / 2 else 0) := by split_ifs <;> norm_num
    simpa only [noiseIntegrand, ne_of_gt hp, hz, ↓reduceIte, hv] using ht
  have hfixed := tendsto_integral_filter_of_dominated_convergence
    (μ := Q M.val y 0) (fun _ => (1 : ℝ))
    (Eventually.of_forall fun ε => (noise_measurable (primitiveε φ ε) x y).aestronglyMeasurable)
    (Eventually.of_forall fun ε => Eventually.of_forall (noise_bound (primitiveε φ ε) x y))
    (integrable_const 1) hlim
  simp only [integral_const, probReal_univ, one_smul] at hfixed
  have ht := (noise_density_error_tendsto M φ x y).2.add hfixed
  simpa only [sub_add_cancel, zero_add] using ht


open CornerGaussian

/-- The repeated bottom vertex receives the same half weight in both
occurrences; Z, `eq:corner-diagonal-identity`, `eq:white-noise-identity`. -/
def cornerCoefficients (p q m : ℕ) (A B C : ℝ) :
    Fin (VertexCount p q (m + 1)) → ℝ :=
  Fin.append (Fin.cons B (fun _ : Fin (m + 1) => C))
    (Fin.append (fun _ : Fin (p + q + 1) => A)
      (Fin.snoc (fun _ : Fin (p + q) => A) B))

private theorem raw_coefficients (p q m : ℕ) (A B C : ℝ) :
    rawMap p q (m + 1) (cornerCoefficients p q m A B C) =
      ((0, (C - B) • Pi.single 0 1), A - B) := by
  classical
  apply Prod.ext
  · apply Prod.ext
    · funext r
      simp only [rawMap, edgeMap, cornerCoefficients, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.pi_apply, sub_apply, ContinuousLinearMap.proj_apply,
        Fin.append_right, Fin.append_left, Fin.snoc_castSucc, sub_self, Pi.zero_apply]
    · funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [rawMap, cornerCoefficients, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.pi_apply, sub_apply, ContinuousLinearMap.proj_apply,
          Fin.append_left, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero,
          Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      · simp only [rawMap, cornerCoefficients, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.pi_apply, sub_apply, ContinuousLinearMap.proj_apply,
          Fin.append_left, ← Fin.succ_castSucc, Fin.cons_succ, sub_self,
          Pi.smul_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i), smul_eq_mul, mul_zero]
  · simp only [rawMap, edgeMap, cornerCoefficients, ContinuousLinearMap.prod_apply,
      sub_apply, ContinuousLinearMap.proj_apply, Fin.append_right, Fin.append_left,
      Fin.snoc_last]

/-- The two corner contractions retain arbitrary upper vertical variables;
Z, `eq:corner-derivative`, `eq:corner-telescoping`. -/
theorem coefficient_contraction {p q m : ℕ} (f : FullCornerTest p q (m + 1))
    (b : ℝ) (z : Fin (VertexCount p q (m + 1)) → ℝ) (A B C : ℝ) :
    (∑ r, testPartial (vertexTest f b) r z * cornerCoefficients p q m A B C r) =
      b * (expCorner b (rawMap p q (m + 1) z)).2 * (A - B) *
        verticalPartial f (expCorner b (rawMap p q (m + 1) z)) +
      (C - B) * horizontalPartial f 0 (expCorner b (rawMap p q (m + 1) z)) := by
  rw [vertex_direction f b z _ 0 (C - B) (A - B) (raw_coefficients p q m A B C)]
  ring

private theorem endpoint_before {n : ℕ+} (x : DownRightPath n)
    (k : Fin (n.val + 1)) (hk : 0 < k.val) (u : horizontalInterval x k) :
    endpoint x k hk u ≤ x.val 0 := by
  unfold endpoint
  split_ifs with ht
  · exact (sub_le_self _ u.val.property).trans (x.property (Fin.zero_le _))
  · have hkn : k.val < n.val := by omega
    have hu : u.val.val ≤ x.val ⟨k.val - 1, by omega⟩ - x.val ⟨k.val, hkn⟩ := by
      have he : horizontalInterval x k =
          {z : ℝ≥0 | z.val ≤ x.val ⟨k.val - 1, by omega⟩ - x.val ⟨k.val, hkn⟩} := by
        unfold horizontalInterval
        exact dite_eq_left ⟨hk, hkn⟩
      exact (congrArg (fun S : Set ℝ≥0 => u.val ∈ S) he).mp u.property
    have hb := x.property (Fin.zero_le ⟨k.val - 1, by omega⟩)
    linarith only [hu, hb]

private theorem plus_properties {n : ℕ+} (x : DownRightPath n) {p q : ℕ}
    (k : Fin p → Fin (n.val + 1)) (hk : ∀ r, 0 < (k r).val)
    (s t : (r : Fin p) → horizontalInterval x (k r)) (ℓ : Fin q → Fin n.val)
    (r : Fin (p + q + 1)) :
    0 < (plusVertex x k hk s t ℓ r).2.val ∧
      (plusVertex x k hk s t ℓ r).1 ≤ x.val 0 := by
  refine Fin.lastCases ?_ (fun i => ?_) r
  · simp only [plusVertex, Fin.snoc_last, Fin.val_mk, le_refl, and_true]
    exact Nat.zero_lt_one
  · simp only [plusVertex, Fin.snoc_castSucc]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      exact ⟨hk i, endpoint_before x _ _ _⟩
    · simp only [Fin.append_right]
      exact ⟨Nat.zero_lt_succ _, x.property (Fin.zero_le _)⟩

private theorem minus_properties {n : ℕ+} (x : DownRightPath n) {p q : ℕ}
    (k : Fin p → Fin (n.val + 1)) (hk : ∀ r, 0 < (k r).val)
    (s t : (r : Fin p) → horizontalInterval x (k r)) (ℓ : Fin q → Fin n.val)
    (hℓ : ∀ r, 0 < (ℓ r).val) (r : Fin (p + q)) :
    0 < (minusVertex x k hk s t ℓ r.castSucc).2.val ∧
      (minusVertex x k hk s t ℓ r.castSucc).1 ≤ x.val 0 := by
  simp only [minusVertex, Fin.snoc_castSucc]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) r
  · simp only [Fin.append_left]
    exact ⟨hk i, endpoint_before x _ _ _⟩
  · simp only [Fin.append_right]
    exact ⟨hℓ i, x.property (Fin.zero_le _)⟩

private theorem kappa_upper {β : PositiveReal} {n : ℕ+} (M : Model β n.val)
    (x y : ℝ) (k : Fin (n.val + 1)) (hk : 0 < k.val) (hy : y ≤ x) :
    κ M k x y = ((Q M x 0) {γ | -x < jump γ (Fin.last n.val)}).toReal - 1 := by
  let : IsProbabilityMeasure (Q M x 0) := (Q_probability M x 0).2
  have hp : (Q M x 0) {γ | y - x < jump γ k} = 1 := by
    calc
      _ = (Q M x 0) univ := by
        apply measure_congr
        filter_upwards [ae_first_jump_pos M x, ae_Q_closedSimplex M x 0] with γ hγ hc
        have hpos : 0 < jump γ k := hγ.trans_le
          (hc (show (⟨1, by have := n.pos; omega⟩ : Fin (n.val + 1)) ≤ k from hk))
        exact propext (iff_of_true ((sub_nonpos.mpr hy).trans_lt hpos) (mem_univ _))
      _ = 1 := measure_univ
  have hk0 : k ≠ 0 := by intro he; have := hk; simp only [he, Fin.val_zero] at this; omega
  simp only [κ, hp, ENNReal.toReal_one, hk0, and_false, ↓reduceIte, sub_zero]

/-- The entrance coefficients at the bottom corner, with both repeated
half weights retained; Z, `eq:corner-diagonal-identity`. -/
theorem diagonal_coefficients {β : PositiveReal} {n : ℕ+}
    (M : Model β n.val) (x : DownRightPath n) {p q m : ℕ}
    (k : Fin p → Fin (n.val + 1)) (hk : ∀ r, 0 < (k r).val)
    (s t : (r : Fin p) → horizontalInterval x (k r)) (ℓ : Fin q → Fin n.val)
    (hℓ : ∀ r, 0 < (ℓ r).val) (a : Fin (m + 2) → ℝ)
    (ha : StrictMono a) (ha0 : a 0 = x.val 0)
    (r : Fin (VertexCount p q (m + 1))) :
    κ M (vertexList x k hk s t ℓ a r).2 (x.val 0)
      (vertexList x k hk s t ℓ a r).1 =
    cornerCoefficients p q m
      (((Q M (x.val 0) 0) {γ | -x.val 0 < jump γ (Fin.last n.val)}).toReal - 1)
      (((Q M (x.val 0) 0) {γ | -x.val 0 < jump γ (Fin.last n.val)}).toReal - 1 / 2)
      (((Q M (x.val 0) 0) {γ | -x.val 0 < jump γ (Fin.last n.val)}).toReal) r := by
  let μ : Measure (JumpTimes n.val) := Q M (x.val 0) 0
  have hbase : κ M 0 (x.val 0) (x.val 0) =
      ((Q M (x.val 0) 0) {γ | -x.val 0 < jump γ (Fin.last n.val)}).toReal - 1 / 2 := by
    change (μ {γ | -x.val 0 < jump γ (Fin.last n.val)}).toReal -
      (μ {γ | x.val 0 - x.val 0 < jump γ (0 : Fin (n.val + 1))}).toReal -
      (if x.val 0 = x.val 0 ∧ (0 : Fin (n.val + 1)) = 0 then 1 / 2 else 0) =
      (μ {γ | -x.val 0 < jump γ (Fin.last n.val)}).toReal - 1 / 2
    simp only [sub_self, jump_zero, lt_self_iff_false, Set.ofPred_false,
      measure_empty, ENNReal.toReal_zero, sub_zero, and_self, ↓reduceIte]
  have hright (y : ℝ) (hy : x.val 0 < y) : κ M 0 (x.val 0) y =
      ((Q M (x.val 0) 0) {γ | -x.val 0 < jump γ (Fin.last n.val)}).toReal := by
    have he : {γ : JumpTimes n.val | y - x.val 0 < jump γ 0} = ∅ := by
      ext γ
      simp only [jump_zero, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact not_lt.mpr (sub_nonneg.mpr hy.le)
    change (μ {γ | -x.val 0 < jump γ (Fin.last n.val)}).toReal -
      (μ {γ | y - x.val 0 < jump γ (0 : Fin (n.val + 1))}).toReal -
      (if y = x.val 0 ∧ (0 : Fin (n.val + 1)) = 0 then 1 / 2 else 0) =
      (μ {γ | -x.val 0 < jump γ (Fin.last n.val)}).toReal
    rw [he, measure_empty, ENNReal.toReal_zero]
    simp only [hy.ne', false_and, ↓reduceIte, sub_zero]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) r
  · simp only [vertexList, cornerCoefficients, Fin.append_left]
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero, ha0] using hbase
    · simp only [Fin.cons_succ]
      exact hright _ (ha0 ▸ ha (Fin.succ_pos j))
  · simp only [vertexList, cornerCoefficients, Fin.append_right]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact kappa_upper M _ _ _ (plus_properties x k hk s t ℓ j).1
        (plus_properties x k hk s t ℓ j).2
    · simp only [Fin.append_right]
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa only [minusVertex, Fin.snoc_last] using hbase
      · simp only [Fin.snoc_castSucc]
        exact kappa_upper M _ _ _ (minus_properties x k hk s t ℓ hℓ j).1
          (minus_properties x k hk s t ℓ hℓ j).2

/-- Only the repeated corner marks survive the noise-kernel limit;
Z, `eq:white-noise-identity`. -/
theorem vertex_noise_limit {β : PositiveReal} {n : ℕ+}
    (M : PolyModel β n.val) (φ : RealMollifier) (x : DownRightPath n) {p q m : ℕ}
    (k : Fin p → Fin (n.val + 1)) (hk : ∀ r, 0 < (k r).val)
    (s t : (r : Fin p) → horizontalInterval x (k r)) (ℓ : Fin q → Fin n.val)
    (hℓ : ∀ r, 0 < (ℓ r).val) (a : Fin (m + 2) → ℝ)
    (ha : StrictMono a) (ha0 : a 0 = x.val 0)
    (r : Fin (VertexCount p q (m + 1))) :
    Tendsto (fun ε => if (vertexList x k hk s t ℓ a r).2 = 0 then
      Jε M φ ε (x.val 0) (vertexList x k hk s t ℓ a r).1 else 0)
      smoothingLimit (𝓝 (cornerCoefficients p q m 0 (1 / 2) 0 r)) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) r
  · simp only [vertexList, cornerCoefficients, Fin.append_left, ↓reduceIte]
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero, ha0, ↓reduceIte] using
        noise_pairing_tendsto M φ (x.val 0) (a 0) (ha0 ▸ le_rfl)
    · have hne : a j.succ ≠ x.val 0 := (ha0 ▸ ha (Fin.succ_pos j)).ne'
      simpa only [Fin.cons_succ, hne, ↓reduceIte] using
        noise_pairing_tendsto M φ (x.val 0) (a j.succ)
          (ha0 ▸ ha.monotone (Fin.zero_le j.succ))
  · simp only [vertexList, cornerCoefficients, Fin.append_right]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have hn : (plusVertex x k hk s t ℓ j).2 ≠ 0 := by
        intro he; have hh := (plus_properties x k hk s t ℓ j).1
        simp only [he, Fin.val_zero] at hh; omega
      simp only [Fin.append_left, hn, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [Fin.append_right]
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa only [minusVertex, Fin.snoc_last, ↓reduceIte] using
          noise_pairing_tendsto M φ (x.val 0) (x.val 0) le_rfl
      · have hn : (minusVertex x k hk s t ℓ j.castSucc).2 ≠ 0 := by
          intro he; have hh := (minus_properties x k hk s t ℓ hℓ j).1
          simp only [he, Fin.val_zero] at hh; omega
        simp only [Fin.snoc_castSucc, hn, ↓reduceIte]
        exact tendsto_const_nhds

/-- The noise kernel is uniformly bounded before taking expectations;
Z, `eq:white-noise-kernel`. -/
theorem noise_kernel_bound {β : PositiveReal} {n : ℕ+}
    (M : PolyModel β n.val) (φ : RealMollifier) (ε : Scale) (x y : ℝ) :
    |Jε M φ ε x y| ≤ 1 := by
  let : IsProbabilityMeasure (Q (smoothedModel M φ ε) y 0) :=
    (Q_probability (smoothedModel M φ ε) y 0).2
  have hi := (noise_kernel_spec (smoothedModel M φ ε) (primitiveε φ ε) x y).1
  calc
    _ ≤ ∫ γ, |noiseIntegrand (primitiveε φ ε).val x y γ|
        ∂Q (smoothedModel M φ ε) y 0 := abs_integral_le_integral_abs
    _ ≤ ∫ _γ, (1 : ℝ) ∂Q (smoothedModel M φ ε) y 0 :=
      integral_mono hi.abs (integrable_const 1) (noise_bound _ x y)
    _ = 1 := by simp only [integral_const, probReal_univ, one_smul]

end PathLaws.StationaryOCY.BF.Gamma
