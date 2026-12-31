/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Theorem
public import LeanPool.FPPFluctuations.AhlbergHoffman.Statements.Main.ExistsIsShapeNorm
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# The shape norm as a limit of mean passage times

Let `P` satisfy A1 and let `μ` be the norm of the shape theorem, `IsShapeNorm P μ`. For every
`x ∈ ℝ²`, with `⌊y⌋` the lattice point below `y` (the floor of each coordinate),
`E T(0, ⌊n x⌋) / n → μ(x)` as `n → ∞` (`tendsto_integral_passageTime_floorPt_div`).

* Almost surely `T(0, ⌊n x⌋) / n → μ(x)`: the shape theorem along the lattice points `⌊n x⌋`,
  which leave every finite set, together with `|⌊n x⌋ - n x| ≤ 2` and the Lipschitz bound on `μ`
  (`ae_tendsto_passageTime_floorPt_div`).
* The second moments of `T(0, ⌊n x⌋) / n` are bounded: `T(0, z)` is at most a sum of
  `|z₁| + |z₂|` edge costs, each with second moment at most `9⁶ E Y²`, where `Y` is the minimum of
  the four weights at the origin (`lintegral_sq_passageTime_le`).
* Bounded second moments give uniform integrability, so Vitali's theorem turns the almost sure
  convergence into convergence of the means (`tendsto_integral_of_ae_tendsto`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Release

/-! ### Convergence of means -/

/-- On a probability space, a finite second moment gives a finite first moment. -/
theorem lintegral_enorm_lt_top_of_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (h : ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P < ∞) :
    ∫⁻ ω, ‖f ω‖ₑ ∂P < ∞ := by
  have hle : ∀ ω, ‖f ω‖ₑ ≤ 1 + ‖f ω‖ₑ ^ 2 := by
    intro ω
    rcases le_total ‖f ω‖ₑ 1 with h1 | h1
    · exact h1.trans le_self_add
    · calc ‖f ω‖ₑ = ‖f ω‖ₑ * 1 := (mul_one _).symm
        _ ≤ ‖f ω‖ₑ * ‖f ω‖ₑ := by gcongr
        _ = ‖f ω‖ₑ ^ 2 := (sq _).symm
        _ ≤ 1 + ‖f ω‖ₑ ^ 2 := le_add_self
  calc ∫⁻ ω, ‖f ω‖ₑ ∂P ≤ ∫⁻ ω, 1 + ‖f ω‖ₑ ^ 2 ∂P := lintegral_mono hle
    _ = 1 + ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, h⟩

/-- **Convergence of means.** On a probability space, if `f n → c` almost everywhere and the second
moments of the `f n` are bounded, then `E f n → c`. Bounded second moments make the sequence
uniformly integrable, and Vitali's theorem gives convergence in `L¹`. -/
theorem tendsto_integral_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {c : ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) P)
    {K : ℝ≥0∞} (hK : K ≠ ∞) (hsq : ∀ n, ∫⁻ ω, ‖f n ω‖ₑ ^ 2 ∂P ≤ K)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 c)) :
    Tendsto (fun n ↦ ∫ ω, f n ω ∂P) atTop (𝓝 c) := by
  have hui : UnifIntegrable f 1 P := by
    refine unifIntegrable_of le_rfl ENNReal.one_ne_top hf fun ε hε ↦ ?_
    by_cases hεtop : ε = ∞
    · exact ⟨0, fun _ ↦ hεtop ▸ le_top⟩
    set C : ℝ≥0 := (K / ε).toNNReal + 1 with hCdef
    have hC0 : (C : ℝ≥0∞) ≠ 0 :=
      ENNReal.coe_ne_zero.2 (ne_of_gt (lt_of_lt_of_le one_pos le_add_self))
    have hKC : K / C ≤ ε := by
      rw [ENNReal.div_le_iff hC0 ENNReal.coe_ne_top]
      calc K = ε * (K / ε) := (ENNReal.mul_div_cancel hε.ne' hεtop).symm
        _ ≤ ε * C := by
          gcongr
          rw [hCdef, ENNReal.coe_add, ENNReal.coe_toNNReal (ENNReal.div_ne_top hK hε.ne')]
          exact le_self_add
    refine ⟨C, fun n ↦ ?_⟩
    rw [MeasureTheory.eLpNorm_one_eq_lintegral_eNorm ((hf n).indicator₀
      (nullMeasurableSet_le aemeasurable_const (hf n).nnNorm.aemeasurable))]
    refine le_trans ?_ hKC
    rw [ENNReal.le_div_iff_mul_le (Or.inl hC0) (Or.inl ENNReal.coe_ne_top),
      ← lintegral_mul_const' _ _ ENNReal.coe_ne_top]
    refine (lintegral_mono fun ω ↦ ?_).trans (hsq n)
    by_cases hω : C ≤ ‖f n ω‖₊
    · rw [Set.indicator_of_mem (show ω ∈ {x | C ≤ ‖f n x‖₊} from hω), sq]
      gcongr
      rw [eNorm_eq_nnNorm]
      exact ENNReal.coe_le_coe.2 hω
    · rw [Set.indicator_of_notMem (show ω ∉ {x | C ≤ ‖f n x‖₊} from hω), eNorm_zero, zero_mul]
      exact zero_le
  have hint : ∀ n, Integrable (f n) P := fun n ↦
    ⟨hf n, lintegral_enorm_lt_top_of_sq ((hsq n).trans_lt hK.lt_top)⟩
  have hL1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hf
    (memLp_const c) hui hae
  have h := tendsto_integral_of_L1' (fun _ : Ω ↦ c) (Eventually.of_forall hint) hL1
  simpa using h

/-! ### Lattice points below points of the plane -/

/-- The lattice point `⌊x⌋` below a point `x` of the plane: the floor of each coordinate. -/
noncomputable def floorPt (x : Plane) : ℤ × ℤ := (⌊x 0⌋, ⌊x 1⌋)

theorem floorPt_zero : floorPt 0 = 0 := by
  simp [floorPt]

/-- `⌊x⌋` is within distance `2` of `x`. -/
theorem norm_toPlane_floorPt_sub_le (x : Plane) : ‖toPlane (floorPt x) - x‖ ≤ 2 := by
  have h0 : (toPlane (floorPt x) - x) 0 ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, PiLp.sub_apply, Shape.toPlane_apply_zero, floorPt, abs_le]
    constructor <;> linarith [Int.floor_le (x 0), Int.lt_floor_add_one (x 0)]
  have h1 : (toPlane (floorPt x) - x) 1 ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, PiLp.sub_apply, Shape.toPlane_apply_one, floorPt, abs_le]
    constructor <;> linarith [Int.floor_le (x 1), Int.lt_floor_add_one (x 1)]
  have hsq := Convex.norm_sq_eq (toPlane (floorPt x) - x)
  nlinarith [norm_nonneg (toPlane (floorPt x) - x)]

/-- `|⌊t x_i⌋| ≤ t (|x| + 1)` for `t ≥ 1`. -/
theorem natAbs_floor_mul_le (x : Plane) (i : Fin 2) {n : ℕ} (hn : 1 ≤ n) :
    ((⌊(n : ℝ) * x i⌋).natAbs : ℝ) ≤ n * (⌈‖x‖⌉₊ + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hxi : |x i| ≤ ‖x‖ := Convex.abs_apply_le_norm x i
  have hceil : ‖x‖ ≤ ⌈‖x‖⌉₊ := Nat.le_ceil _
  have hy : |(n : ℝ) * x i| ≤ n * ‖x‖ := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left hxi (Nat.cast_nonneg n)
  have hfl : |(⌊(n : ℝ) * x i⌋ : ℝ)| ≤ |(n : ℝ) * x i| + 1 := by
    have h1 := Int.floor_le ((n : ℝ) * x i)
    have h2 := Int.lt_floor_add_one ((n : ℝ) * x i)
    rw [abs_le]
    constructor <;> linarith [neg_abs_le ((n : ℝ) * x i), le_abs_self ((n : ℝ) * x i)]
  rw [Nat.cast_natAbs, Int.cast_abs]
  nlinarith

/-- A sequence of lattice points whose norms tend to infinity leaves every finite set. -/
theorem tendsto_cofinite_of_tendsto_norm_toPlane {ι : Type*} {l : Filter ι} {f : ι → ℤ × ℤ}
    (h : Tendsto (fun i ↦ ‖toPlane (f i)‖) l atTop) : Tendsto f l cofinite := by
  intro s hs
  rw [mem_cofinite] at hs
  obtain ⟨R, hR⟩ := (hs.image fun z ↦ ‖toPlane z‖).bddAbove
  rw [Filter.mem_map]
  filter_upwards [h.eventually_gt_atTop R] with i hi
  by_contra hmem
  exact absurd (hR (Set.mem_image_of_mem _ (show f i ∈ sᶜ from hmem))) (not_le.2 hi)

/-! ### Almost sure convergence along `⌊n x⌋` -/

/-- If `μ` is the shape norm, then for every `x ∈ ℝ²`, almost surely `T(0, ⌊n x⌋) / n → μ(x)`. -/
theorem ae_tendsto_passageTime_floorPt_div {P : Measure Config} {μ : PlaneNorm}
    (hμ : IsShapeNorm P μ) (x : Plane) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (passageTime ω 0 (floorPt ((n : ℝ) • x)) : ℝ) / n) atTop
      (𝓝 (μ.val x)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · refine ae_of_all _ fun ω ↦ ?_
    simp only [smul_zero, floorPt_zero, Shape.passageTime_self, NNReal.coe_zero, zero_div,
      map_zero]
    exact tendsto_const_nhds
  obtain ⟨A, hA0, hA⟩ := Convex.exists_le_mul_norm μ.val
  set z : ℕ → ℤ × ℤ := fun n ↦ floorPt ((n : ℝ) • x) with hz
  have hdist : ∀ n : ℕ, ‖toPlane (z n) - (n : ℝ) • x‖ ≤ 2 := fun n ↦
    norm_toPlane_floorPt_sub_le _
  have hnorm : ∀ n : ℕ, ‖(n : ℝ) • x‖ = n * ‖x‖ := fun n ↦ by
    rw [norm_smul, Real.norm_natCast]
  have hup : ∀ n : ℕ, ‖toPlane (z n)‖ ≤ n * ‖x‖ + 2 := fun n ↦ by
    have := norm_le_norm_add_norm_sub' (toPlane (z n)) ((n : ℝ) • x)
    rw [hnorm] at this
    linarith [hdist n]
  have hlow : ∀ n : ℕ, n * ‖x‖ + -2 ≤ ‖toPlane (z n)‖ := fun n ↦ by
    have := norm_sub_norm_le ((n : ℝ) • x) (toPlane (z n))
    rw [hnorm, norm_sub_rev] at this
    linarith [hdist n]
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hnormtop : Tendsto (fun n ↦ ‖toPlane (z n)‖) atTop atTop :=
    tendsto_atTop_mono hlow (tendsto_atTop_add_const_right _ (-2)
      (Tendsto.atTop_mul_const hx0 tendsto_natCast_atTop_atTop))
  have hzc : Tendsto z atTop cofinite := tendsto_cofinite_of_tendsto_norm_toPlane hnormtop
  filter_upwards [hμ] with ω hω
  set e : ℕ → ℝ := fun n ↦
    |(passageTime ω 0 (z n) : ℝ) - μ.val (toPlane (z n))| / ‖toPlane (z n)‖ with he_def
  have he : Tendsto e atTop (𝓝 0) := hω.comp hzc
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖(passageTime ω 0 (z n) : ℝ) / n - μ.val x‖ ≤ e n * (‖x‖ + 2) + 2 * A / n := by
    filter_upwards [eventually_ge_atTop 1, hnormtop.eventually_gt_atTop 0] with n hn hpos
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hμz : |μ.val (toPlane (z n)) - n * μ.val x| ≤ 2 * A := by
      have h := abs_sub_map_le_sub μ.val (toPlane (z n)) ((n : ℝ) • x)
      rw [map_smul_eq_mul, Real.norm_natCast] at h
      refine h.trans ((hA _).trans ?_)
      nlinarith [hdist n]
    have he0 : 0 ≤ e n := by positivity
    have hT : |(passageTime ω 0 (z n) : ℝ) - μ.val (toPlane (z n))| = e n * ‖toPlane (z n)‖ := by
      rw [he_def, div_mul_cancel₀ _ hpos.ne']
    have key : (passageTime ω 0 (z n) : ℝ) / n - μ.val x =
        (((passageTime ω 0 (z n) : ℝ) - μ.val (toPlane (z n))) +
          (μ.val (toPlane (z n)) - n * μ.val x)) / n := by
      field_simp
      ring
    have hzn : ‖toPlane (z n)‖ ≤ n * (‖x‖ + 2) := by nlinarith [hup n]
    rw [Real.norm_eq_abs, key, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
    calc |((passageTime ω 0 (z n) : ℝ) - μ.val (toPlane (z n))) +
          (μ.val (toPlane (z n)) - n * μ.val x)|
        ≤ |(passageTime ω 0 (z n) : ℝ) - μ.val (toPlane (z n))| +
          |μ.val (toPlane (z n)) - n * μ.val x| := abs_add_le _ _
      _ ≤ e n * (n * (‖x‖ + 2)) + 2 * A := by
          rw [hT]
          exact add_le_add (mul_le_mul_of_nonneg_left hzn he0) hμz
      _ = (e n * (‖x‖ + 2) + 2 * A / n) * n := by
          field_simp
  have hlim : Tendsto (fun n : ℕ ↦ e n * (‖x‖ + 2) + 2 * A / n) atTop (𝓝 0) := by
    have h1 := he.mul_const (‖x‖ + 2)
    have h2 : Tendsto (fun n : ℕ ↦ 2 * A / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using h1.add h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) hbound hlim

/-! ### Second moments of passage times -/

section Moments

variable {P : Measure Config} {F : Measure ℝ≥0}

/-- The second moment of a sum of `N` variables, each with second moment at most `K`, is at most
`N² K`. -/
theorem lintegral_sq_sum_le {X : ℕ → Config → ℝ≥0} (hX : ∀ k, Measurable (X k)) {K : ℝ≥0∞}
    (hK : ∀ k, ∫⁻ ω, (X k ω : ℝ≥0∞) ^ 2 ∂P ≤ K) (N : ℕ) :
    ∫⁻ ω, ((∑ k ∈ Finset.range N, X k ω : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P ≤ (N : ℝ≥0∞) ^ 2 * K := by
  calc ∫⁻ ω, ((∑ k ∈ Finset.range N, X k ω : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P
      ≤ ∫⁻ ω, (N : ℝ≥0∞) * ∑ k ∈ Finset.range N, (X k ω : ℝ≥0∞) ^ 2 ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        have h := sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := fun k ↦ X k ω)
        rw [Finset.card_range] at h
        have h' := ENNReal.coe_le_coe.2 h
        push_cast at h' ⊢
        exact h'
    _ = (N : ℝ≥0∞) * ∑ k ∈ Finset.range N, ∫⁻ ω, (X k ω : ℝ≥0∞) ^ 2 ∂P := by
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N),
          lintegral_finsetSum _ fun k _ ↦ (hX k).coe_nnreal_ennreal.pow_const 2]
    _ ≤ (N : ℝ≥0∞) * ∑ _k ∈ Finset.range N, K := by
        gcongr with k
        exact hK k
    _ = (N : ℝ≥0∞) ^ 2 * K := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

variable [IsProbabilityMeasure P] [IsProbabilityMeasure F]

/-- **Second moment of a passage time**: `E T(0, z)² ≤ 4 (|z₁|² + |z₂|²) 9⁶ E Y²`, where `Y` is
the minimum of the four weights at the origin. -/
theorem lintegral_sq_passageTime_le (hP : IsIIDWeights P F) (z : ℤ × ℤ) :
    ∫⁻ ω, (passageTime ω 0 z : ℝ≥0∞) ^ 2 ∂P ≤
      4 * (((z.1.natAbs : ℝ≥0∞) ^ 2 + (z.2.natAbs : ℝ≥0∞) ^ 2) *
        (9 ^ 6 * ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P)) := by
  set K := 9 ^ 6 * ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P with hK
  set H : Config → ℝ≥0 := fun ω ↦
    if 0 ≤ z.1 then Shape.hSum ω 0 z.1.toNat else Shape.hSum' ω 0 (-z.1).toNat with hH
  set V : Config → ℝ≥0 := fun ω ↦
    if 0 ≤ z.2 then Shape.vSum ω (z.1, 0) z.2.toNat else Shape.vSum' ω (z.1, 0) (-z.2).toNat
    with hV
  have hpt : ∀ ω, passageTime ω 0 z ≤ H ω + V ω := by
    intro ω
    have h1 := Shape.passageTime_le_hSum_int ω 0 z.1
    have h2 := Shape.passageTime_le_vSum_int ω (z.1, 0) z.2
    rw [zero_add] at h1
    have hz : ((z.1, 0) : ℤ × ℤ) + (0, z.2) = z := by ext <;> simp
    rw [hz] at h2
    exact (Shape.passageTime_triangle ω 0 (z.1, 0) z).trans (add_le_add h1 h2)
  have hHm : Measurable fun ω ↦ (H ω : ℝ≥0∞) := by
    refine Measurable.coe_nnreal_ennreal ?_
    simp only [hH, Shape.hSum, Shape.hSum']
    split_ifs <;> exact Finset.measurable_sum _ fun k _ ↦ Shape.measurable_hCost _
  have hHsq : ∫⁻ ω, (H ω : ℝ≥0∞) ^ 2 ∂P ≤ (z.1.natAbs : ℝ≥0∞) ^ 2 * K := by
    by_cases h : 0 ≤ z.1
    · have hN : z.1.toNat = z.1.natAbs := by omega
      simp only [hH, ite_eq_left h]
      rw [← hN]
      exact lintegral_sq_sum_le (X := fun k ω ↦ Shape.hCost ω (0 + ((k : ℤ), 0)))
        (fun k ↦ Shape.measurable_hCost _) (fun k ↦ Shape.lintegral_sq_hCost hP _) _
    · have hN : (-z.1).toNat = z.1.natAbs := by omega
      simp only [hH, ite_eq_right h]
      rw [← hN]
      exact lintegral_sq_sum_le (X := fun k ω ↦ Shape.hCost ω (0 - ((k : ℤ) + 1, 0)))
        (fun k ↦ Shape.measurable_hCost _) (fun k ↦ Shape.lintegral_sq_hCost hP _) _
  have hVsq : ∫⁻ ω, (V ω : ℝ≥0∞) ^ 2 ∂P ≤ (z.2.natAbs : ℝ≥0∞) ^ 2 * K := by
    by_cases h : 0 ≤ z.2
    · have hN : z.2.toNat = z.2.natAbs := by omega
      simp only [hV, ite_eq_left h]
      rw [← hN]
      exact lintegral_sq_sum_le (X := fun k ω ↦ Shape.vCost ω ((z.1, 0) + (0, (k : ℤ))))
        (fun k ↦ Shape.measurable_vCost _) (fun k ↦ Shape.lintegral_sq_vCost hP _) _
    · have hN : (-z.2).toNat = z.2.natAbs := by omega
      simp only [hV, ite_eq_right h]
      rw [← hN]
      exact lintegral_sq_sum_le (X := fun k ω ↦ Shape.vCost ω ((z.1, 0) - (0, (k : ℤ) + 1)))
        (fun k ↦ Shape.measurable_vCost _) (fun k ↦ Shape.lintegral_sq_vCost hP _) _
  calc ∫⁻ ω, (passageTime ω 0 z : ℝ≥0∞) ^ 2 ∂P
      ≤ ∫⁻ ω, ((H ω : ℝ≥0∞) + V ω) ^ 2 ∂P := lintegral_mono fun ω ↦ by
        gcongr
        exact (ENNReal.coe_le_coe.mpr (hpt ω)).trans_eq (ENNReal.coe_add _ _)
    _ ≤ ∫⁻ ω, 4 * ((H ω : ℝ≥0∞) ^ 2 + (V ω : ℝ≥0∞) ^ 2) ∂P :=
        lintegral_mono fun ω ↦ Shape.add_sq_le_four_mul _ _
    _ = 4 * (∫⁻ ω, (H ω : ℝ≥0∞) ^ 2 ∂P + ∫⁻ ω, (V ω : ℝ≥0∞) ^ 2 ∂P) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left (hHm.pow_const 2)]
    _ ≤ 4 * ((z.1.natAbs : ℝ≥0∞) ^ 2 * K + (z.2.natAbs : ℝ≥0∞) ^ 2 * K) := by
        gcongr
    _ = 4 * (((z.1.natAbs : ℝ≥0∞) ^ 2 + (z.2.natAbs : ℝ≥0∞) ^ 2) * K) := by
        ring

/-- The second moments of `T(0, ⌊n x⌋) / n` are bounded uniformly in `n`. -/
theorem lintegral_sq_passageTime_floorPt_div_le (hP : IsIIDWeights P F) (x : Plane) (n : ℕ) :
    ∫⁻ ω, ‖(passageTime ω 0 (floorPt ((n : ℝ) • x)) : ℝ) / n‖ₑ ^ 2 ∂P ≤
      8 * ((⌈‖x‖⌉₊ + 1 : ℕ) : ℝ≥0∞) ^ 2 * (9 ^ 6 * ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set M : ℕ := ⌈‖x‖⌉₊ + 1 with hM
  set K := 9 ^ 6 * ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P with hK
  set z := floorPt ((n : ℝ) • x) with hz
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnE0 : ((n : ℝ≥0∞) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hn.ne')
  have hnEtop : ((n : ℝ≥0∞) ^ 2) ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top n)
  have hpt : ∀ ω, ‖(passageTime ω 0 z : ℝ) / n‖ₑ ^ 2 =
      (passageTime ω 0 z : ℝ≥0∞) ^ 2 * ((n : ℝ≥0∞) ^ 2)⁻¹ := fun ω ↦ by
    rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_div_of_pos hn0,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
  have hcoord : ∀ i : Fin 2, ⌊(n : ℝ) * x i⌋.natAbs ≤ n * M := by
    intro i
    have h := natAbs_floor_mul_le x i hn
    have h' : ((⌊(n : ℝ) * x i⌋.natAbs : ℕ) : ℝ) ≤ ((n * M : ℕ) : ℝ) := by
      rw [hM]
      push_cast
      exact h
    exact_mod_cast h'
  have hz1 : z.1 = ⌊(n : ℝ) * x 0⌋ := by simp [hz, floorPt]
  have hz2 : z.2 = ⌊(n : ℝ) * x 1⌋ := by simp [hz, floorPt]
  simp_rw [hpt]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hnE0)]
  calc (∫⁻ ω, (passageTime ω 0 z : ℝ≥0∞) ^ 2 ∂P) * ((n : ℝ≥0∞) ^ 2)⁻¹
      ≤ (4 * (((z.1.natAbs : ℝ≥0∞) ^ 2 + (z.2.natAbs : ℝ≥0∞) ^ 2) * K)) *
          ((n : ℝ≥0∞) ^ 2)⁻¹ := by
        gcongr
        exact lintegral_sq_passageTime_le hP z
    _ ≤ (4 * ((((n * M : ℕ) : ℝ≥0∞) ^ 2 + ((n * M : ℕ) : ℝ≥0∞) ^ 2) * K)) *
          ((n : ℝ≥0∞) ^ 2)⁻¹ := by
        rw [hz1, hz2]
        gcongr
        · exact hcoord 0
        · exact hcoord 1
    _ = 8 * (M : ℝ≥0∞) ^ 2 * K * ((n : ℝ≥0∞) ^ 2 * ((n : ℝ≥0∞) ^ 2)⁻¹) := by
        push_cast
        ring
    _ = 8 * (M : ℝ≥0∞) ^ 2 * K := by
        rw [ENNReal.mul_inv_cancel hnE0 hnEtop, mul_one]

end Moments

/-! ### The limit of the mean passage times -/

/-- **The shape norm as a limit of mean passage times.** Under A1, if `μ` is the shape norm, then
for every `x ∈ ℝ²`, `E T(0, ⌊n x⌋) / n → μ(x)`. -/
theorem tendsto_integral_passageTime_floorPt_div {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) (x : Plane) :
    Tendsto (fun n : ℕ ↦ (∫ ω, (passageTime ω 0 (floorPt ((n : ℝ) • x)) : ℝ) ∂P) / n) atTop
      (𝓝 (μ.val x)) := by
  obtain ⟨F, hF1, hiid, -, hmom⟩ := hP
  have hK : 8 * ((⌈‖x‖⌉₊ + 1 : ℕ) : ℝ≥0∞) ^ 2 *
      (9 ^ 6 * ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)))
      (ENNReal.mul_ne_top (by norm_num) hmom.ne)
  have h := tendsto_integral_of_ae_tendsto (P := P)
    (f := fun n ω ↦ (passageTime ω 0 (floorPt ((n : ℝ) • x)) : ℝ) / n) (c := μ.val x)
    (fun n ↦ ((Shape.measurable_passageTime_real _ _).div_const _).aestronglyMeasurable) hK
    (lintegral_sq_passageTime_floorPt_div_le hiid x) (ae_tendsto_passageTime_floorPt_div hμ x)
  exact h.congr fun n ↦ integral_div _ _

/-- Under A1 the shape norm exists (`exists_isShapeNorm`), and it is the limit of the normalized
mean passage times along `⌊n x⌋`. -/
theorem exists_isShapeNorm_tendsto (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) :
    ∃ μ : PlaneNorm, IsShapeNorm P μ ∧ ∀ x : Plane,
      Tendsto (fun n : ℕ ↦ (∫ ω, (passageTime ω 0 (floorPt ((n : ℝ) • x)) : ℝ) ∂P) / n) atTop
        (𝓝 (μ.val x)) := by
  obtain ⟨μ, hμ⟩ := AhlbergHoffman.exists_isShapeNorm P hP
  exact ⟨μ, hμ, fun x ↦ tendsto_integral_passageTime_floorPt_div hP hμ x⟩

end AhlbergHoffman.Release
