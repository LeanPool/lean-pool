/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import LeanPool.SolaUnique.Frozen.Definitions
public import LeanPool.SolaUnique.Library.Common.Potential.SobolevPairing
public import LeanPool.SolaUnique.Library.Common.Potential.WeakGradientProduct
public import LeanPool.SolaUnique.Library.Common.Sobolev.Convergence
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
public import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation
public import LeanPool.SolaUnique.Library.Sobolev.Product.ZeroMultiplier
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Defs
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Reflexive
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Subsequence

/-!
# Truncations, positive parts, and testing in the zero-trace space
-/

public section

namespace PLaplace

section

section

open MeasureTheory Filter Topology
open Set
open scoped ContDiff Interval
variable {n : ℕ}

/-- The bump of level `m` on `ℝ`: equal to `1` on `|t| ≤ k - k/(m+2)`, to `0` on `|t| ≥ k`. -/
@[expose] noncomputable def truncationBump (k : ℝ) (hk : 0 < k) (m : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := k - k / ((m : ℝ) + 2)
  rOut := k
  rIn_pos := by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    exact sub_pos.2 (div_lt_self hk (by linarith))
  rIn_lt_rOut := sub_lt_self k (by positivity)

/-- The smooth approximation `F_m(t) = ∫₀ᵗ g_m` of the truncation `T_k`. -/
@[expose] noncomputable def smoothTruncation (k : ℝ) (hk : 0 < k) (m : ℕ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, truncationBump k hk m s

/-- `|F_m t| ≤ |t|`. -/
theorem abs_smoothTruncation_le (k : ℝ) (hk : 0 < k) (m : ℕ) (t : ℝ) : |smoothTruncation k hk m
    t| ≤ |t| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 1)
    (f := fun s => truncationBump k hk m s) fun s _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((truncationBump k hk m).nonneg' s)]
      exact (truncationBump k hk m).le_one
  rw [Real.norm_eq_abs, one_mul, sub_zero] at h
  exact h

/-- `|F_m t - T_k t| ≤ 2k/(m+2)`. -/
theorem abs_smoothTruncation_sub_trunc_le (k : ℝ) (hk : 0 < k) (m : ℕ) (t : ℝ) :
    |smoothTruncation k hk m t - trunc k hk t| ≤ 2 * (k / ((m : ℝ) + 2)) := by
  set δ := k / ((m : ℝ) + 2) with hδdef
  have hδ : 0 < δ := by positivity
  have ha : 0 < k - δ := (truncationBump k hk m).rIn_pos
  set c := max (-(k - δ)) (min t (k - δ)) with hcdef
  have hint : ∀ x y : ℝ, IntervalIntegrable (fun s => truncationBump k hk m s) volume x y :=
    fun x y => (truncationBump k hk m).continuous.intervalIntegrable x y
  have h1 : smoothTruncation k hk m c = c := by
    unfold smoothTruncation
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) ?_]
    · simp
    · intro s hs
      refine (truncationBump k hk m).one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      change |s| ≤ k - δ
      rw [Set.mem_uIcc] at hs
      rw [abs_le]
      have hc1 : -(k - δ) ≤ c := le_max_left _ _
      have hc2 : c ≤ k - δ := max_le (by linarith) (min_le_right _ _)
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  have h2 : ∫ s in trunc k hk t..t, truncationBump k hk m s = 0 := by
    by_cases ht : |t| < k
    · have : trunc k hk t = t := by
        unfold trunc
        rw [min_eq_left (abs_lt.1 ht).2.le, max_eq_right (abs_lt.1 ht).1.le]
      rw [this, intervalIntegral.integral_same]
    · rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_,
        intervalIntegral.integral_zero]
      intro s hs
      refine (truncationBump k hk m).zero_of_le_dist ?_
      rw [Real.dist_eq, sub_zero]
      change k ≤ |s|
      rw [not_lt, le_abs] at ht
      rw [Set.mem_uIcc] at hs
      rw [le_abs]
      simp only [trunc, max_def, min_def] at hs
      rcases ht with ht | ht
      · left
        split_ifs at hs <;> rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      · right
        split_ifs at hs <;> rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have h3 : smoothTruncation k hk m t = smoothTruncation k hk m c + (∫ s in c..trunc k hk t,
      truncationBump k hk m s) +
      ∫ s in trunc k hk t..t, truncationBump k hk m s := by
    unfold smoothTruncation
    rw [intervalIntegral.integral_add_adjacent_intervals (hint 0 c) (hint c (trunc k hk t)),
      intervalIntegral.integral_add_adjacent_intervals (hint 0 _) (hint _ t)]
  have h4 : |∫ s in c..trunc k hk t, truncationBump k hk m s| ≤ |trunc k hk t - c| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := trunc k hk t)
      (C := 1) (f := fun s => truncationBump k hk m s) fun s _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((truncationBump k hk m).nonneg' s)]
        exact (truncationBump k hk m).le_one
    rw [Real.norm_eq_abs, one_mul] at h
    exact h
  have h5 : |trunc k hk t - c| ≤ δ := by
    rw [hcdef, abs_le]
    simp only [trunc, max_def, min_def]
    split_ifs <;> constructor <;> linarith
  rw [h3, h1, h2, add_zero]
  calc |c + (∫ s in c..trunc k hk t, truncationBump k hk m s) - trunc k hk t|
      = |(∫ s in c..trunc k hk t, truncationBump k hk m s) - (trunc k hk t - c)| := by ring_nf
    _ ≤ |∫ s in c..trunc k hk t, truncationBump k hk m s| + |trunc k hk t - c| := abs_sub _ _
    _ ≤ 2 * δ := by linarith

/-- The derivative of the smooth truncation is its cutoff bump. -/
theorem hasDerivAt_smoothTruncation (k : ℝ) (hk : 0 < k) (m : ℕ) (t : ℝ) :
    HasDerivAt (smoothTruncation k hk m) (truncationBump k hk m t) t :=
  ((truncationBump k hk m).continuous.integral_hasStrictDerivAt 0 t).hasDerivAt

/-- The smooth approximations of truncation are infinitely differentiable. -/
theorem contDiff_smoothTruncation (k : ℝ) (hk : 0 < k) (m : ℕ) : ContDiff ℝ ∞ (smoothTruncation
    k hk m) := by
  have hd : deriv (smoothTruncation k hk m) = truncationBump k hk m :=
    funext fun t => (hasDerivAt_smoothTruncation k hk m t).deriv
  rw [contDiff_infty_iff_deriv, hd]
  exact ⟨fun t => (hasDerivAt_smoothTruncation k hk m t).differentiableAt, (truncationBump k hk
      m).contDiff⟩

/-- The width `k / (m + 2)` tends to zero. -/
theorem tendsto_truncationWidth (k : ℝ) :
    Tendsto (fun m : ℕ => k / ((m : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)

/-- `F_m → T_k` pointwise. -/
theorem tendsto_smoothTruncation (k : ℝ) (hk : 0 < k) (t : ℝ) :
    Tendsto (fun m => smoothTruncation k hk m t) atTop (𝓝 (trunc k hk t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) (by
    simpa using (tendsto_truncationWidth k).const_mul 2)
  rw [Real.norm_eq_abs]
  exact abs_smoothTruncation_sub_trunc_le k hk m t

/-- `F_m' = g_m → 1_{(-k,k)}` pointwise everywhere, also at `±k`. -/
theorem tendsto_truncationBump (k : ℝ) (hk : 0 < k) (t : ℝ) :
    Tendsto (fun m => truncationBump k hk m t) atTop (𝓝 (if |t| < k then 1 else 0)) := by
  split_ifs with ht
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_truncationWidth k).eventually (gt_mem_nhds (sub_pos.2 ht))] with m hm
    refine ((truncationBump k hk m).one_of_mem_closedBall ?_).symm
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    change |t| ≤ k - k / ((m : ℝ) + 2)
    linarith
  · refine tendsto_const_nhds.congr fun m => ((truncationBump k hk m).zero_of_le_dist ?_).symm
    rw [Real.dist_eq, sub_zero]
    exact not_lt.1 ht

/-- Every smooth truncation vanishes at zero. -/
theorem smoothTruncation_zero (k : ℝ) (hk : 0 < k) (m : ℕ) : smoothTruncation k hk m 0 = 0 :=
  intervalIntegral.integral_same

/-- The truncation of the class of one test lies in `W^{1,r}_0(Ω)`. -/
theorem truncation_mem_zeroTrace_of_smoothTest {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    [Fact (1 ≤ r)]
    (k : ℝ) (hk : 0 < k) {v z : SobolevSpace Ω r} (hv : v ∈ smoothSobolevTests Ω r)
    (hz : IsTruncationOf k hk v z) : z ∈ zeroTraceSubspace Ω r := by
  obtain ⟨φ, hφ, hc, hs, hval, hgrad⟩ := hv
  have hψ : ∀ m, ContDiff ℝ ∞ (smoothTruncation k hk m ∘ φ) := fun m =>
      (contDiff_smoothTruncation k hk m).comp hφ
  have hcψ : ∀ m, HasCompactSupport (smoothTruncation k hk m ∘ φ) := fun m =>
    hc.comp_left (smoothTruncation_zero k hk m)
  have hsψ : ∀ m, tsupport (smoothTruncation k hk m ∘ φ) ⊆ (Ω : Set (Fin n → ℝ)) := fun m =>
    (tsupport_comp_subset (smoothTruncation_zero k hk m) φ).trans hs
  have hdψ : ∀ m x, fderiv ℝ (smoothTruncation k hk m ∘ φ) x = truncationBump k hk m (φ x) •
      fderiv ℝ φ x :=
    fun m x => ((hasDerivAt_smoothTruncation k hk m (φ x)).comp_hasFDerivAt x
      ((hφ.differentiable (by simp) x).hasFDerivAt)).fderiv
  choose u hu1 hu2 using fun m => exists_sobolev_of_smooth_compactSupport (Ω := Ω) (r := r) (hψ
      m) (hcψ m)
  have hmem : ∀ m, u m ∈ zeroTraceSubspace Ω r := fun m =>
    Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨_, hψ m, hcψ m, hsψ m, hu1 m, hu2 m⟩)
  have hvg : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), v.grad x = smoothGradient φ x := by
    filter_upwards [hgrad] with x hx
    exact WithLp.ofLp_injective _ (hx.trans (ofLp_smoothGradient φ x).symm)
  have hug : ∀ m, ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      (u m).grad x = truncationBump k hk m (φ x) • smoothGradient φ x := fun m => by
    filter_upwards [hu2 m] with x hx
    apply WithLp.ofLp_injective
    rw [hx, WithLp.ofLp_smul, ofLp_smoothGradient, hdψ m x]
    rfl
  have hH1 : MemLp (fun x => ‖φ x‖) (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (hφ.continuous.norm.memLp_of_hasCompactSupport (μ := volume) hc.norm).restrict _
  have hH2 : MemLp (fun x => ‖smoothGradient φ x‖) (ENNReal.ofReal r)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((continuous_smoothGradient hφ).norm.memLp_of_hasCompactSupport (μ := volume)
      (hasCompactSupport_smoothGradient hc).norm).restrict _
  refine (zeroTraceSubspace_isClosed Ω r).mem_of_tendsto (tendsto_of_sobolev_components ?_ ?_)
    (Eventually.of_forall hmem)
  · refine tendsto_Lp_of_dominated _ _ (hH1.toLp _) ?_ ?_
    · filter_upwards [ae_all_iff.2 hu1, hz.1, hval, hH1.coeFn_toLp] with x h1 h2 h3 h4
      refine ⟨fun m => ?_, ?_⟩
      · rw [h1 m, h4, Real.norm_eq_abs, Real.norm_eq_abs]
        exact abs_smoothTruncation_le k hk m (φ x)
      · rw [h2, h3, h4, Real.norm_eq_abs, Real.norm_eq_abs]
        exact abs_trunc_le k hk (φ x)
    · filter_upwards [ae_all_iff.2 hu1, hz.1, hval] with x h1 h2 h3
      rw [h2, h3]
      exact (tendsto_smoothTruncation k hk (φ x)).congr fun m => (h1 m).symm
  · refine tendsto_Lp_of_dominated _ _ (hH2.toLp _) ?_ ?_
    · filter_upwards [ae_all_iff.2 hug, hz.2, hval, hvg, hH2.coeFn_toLp] with x h1 h2 h3 h4 h5
      refine ⟨fun m => ?_, ?_⟩
      · rw [h1 m, h5, norm_smul, Real.norm_eq_abs, abs_of_nonneg ((truncationBump k hk
          m).nonneg' _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (truncationBump k hk m).le_one
      · rw [h2, h3, h4, h5]
        split_ifs <;> simp
    · filter_upwards [ae_all_iff.2 hug, hz.2, hval, hvg] with x h1 h2 h3 h4
      rw [h2, h3, h4]
      have e : (if |φ x| < k then (1 : ℝ) else 0) • smoothGradient φ x =
          if |φ x| < k then smoothGradient φ x else 0 := by
        split_ifs <;> simp
      have := (tendsto_truncationBump k hk (φ x)).smul_const (smoothGradient φ x)
      rw [e] at this
      exact this.congr fun m => (h1 m).symm

end

end

section

open MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

/-- A smooth compactly supported test gives an element of the zero-trace Sobolev space. -/
theorem exists_zeroTrace_test {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (Ω : Set (Fin n → ℝ))) :
    ∃ z : zeroTraceSubspace Ω p,
      (⇑(z : SobolevSpace Ω p).value : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        φ ∧
      ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ i,
        (z : SobolevSpace Ω p).grad x i = fderiv ℝ φ x (Pi.single i 1) := by
  have hdφ : Continuous (fun x (i : Fin n) => fderiv ℝ φ x (Pi.single i 1)) :=
    continuous_pi fun i => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport (fun x (i : Fin n) => fderiv ℝ φ x (Pi.single i 1)) := by
    refine HasCompactSupport.intro hc fun x hx => ?_
    funext i
    rw [PLaplace.fderiv_eq_zero_of_notMem subset_rfl hx]
    simp
  obtain ⟨z, hzv, hzg, -⟩ := PLaplace.exists_sobolev_of_weakGradient_memLp (W := Ω) (p := p)
    (hφ.continuous.memLp_of_hasCompactSupport hc) (hdφ.memLp_of_hasCompactSupport hdc)
    (PLaplace.hasWeakGradient_of_contDiff hφ)
  refine ⟨⟨z, Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨φ, hφ, hc, hs, hzv, ?_⟩)⟩, hzv, hzg⟩
  filter_upwards [hzg] with x hx
  funext i
  exact hx i

/-- Smooth compactly supported tests span a dense subspace of the zero-trace space. -/
theorem span_smoothTests_dense_zeroTrace {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {s : SobolevSpace B p}
    (hs : s ∈ Submodule.span ℝ {w : SobolevSpace B p | ∃ φ : (Fin n → ℝ) → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (B : Set (Fin n → ℝ)) ∧
      w.value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))] φ ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ φ x (Pi.single i 1)}) :
    ∃ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ (B : Set (Fin n → ℝ)) ∧
      s.value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))] φ ∧
      (fun x => WithLp.ofLp (s.grad x)) =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ φ x (Pi.single i 1) := by
  induction hs using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    refine ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, by simp [tsupport], ?_, ?_⟩
    · exact Lp.coeFn_zero _ _ _
    · have e : (0 : SobolevSpace B p).grad = 0 := rfl
      rw [e]
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
        (volume.restrict (B : Set (Fin n → ℝ)))] with x hx
      rw [hx]
      funext i
      simp
  | add x y _ _ hx hy =>
    obtain ⟨φ, h1, h2, h3, h4, h5⟩ := hx
    obtain ⟨χ, k1, k2, k3, k4, k5⟩ := hy
    refine ⟨fun z => φ z + χ z, h1.add k1, h2.add k2,
      ((closure_mono (Function.support_add φ χ)).trans closure_union.subset).trans
        (Set.union_subset h3 k3), ?_, ?_⟩
    · have e : (x + y).value = x.value + y.value := rfl
      rw [e]
      filter_upwards [Lp.coeFn_add x.value y.value, h4, k4] with z hz hz1 hz2
      rw [hz, Pi.add_apply, hz1, hz2]
    · have e : (x + y).grad = x.grad + y.grad := rfl
      rw [e]
      filter_upwards [Lp.coeFn_add x.grad y.grad, h5, k5] with z hz hz1 hz2
      rw [hz, Pi.add_apply, WithLp.ofLp_add, hz1, hz2]
      funext i
      change _ = fderiv ℝ (φ + χ) z (Pi.single i 1)
      rw [fderiv_add (h1.differentiable (by simp) z) (k1.differentiable (by simp) z)]
      rfl
  | smul a x _ hx =>
    obtain ⟨φ, h1, h2, h3, h4, h5⟩ := hx
    refine ⟨fun z => a * φ z, contDiff_const.mul h1, h2.mul_left,
      tsupport_mul_subset_right.trans h3, ?_, ?_⟩
    · have e : (a • x).value = a • x.value := rfl
      rw [e]
      filter_upwards [Lp.coeFn_smul a x.value, h4] with z hz hz1
      rw [hz, Pi.smul_apply, hz1, smul_eq_mul]
    · have e : (a • x).grad = a • x.grad := rfl
      rw [e]
      filter_upwards [Lp.coeFn_smul a x.grad, h5] with z hz hz1
      rw [hz, Pi.smul_apply, WithLp.ofLp_smul, hz1]
      funext i
      rw [Pi.smul_apply, fderiv_const_mul (h1.differentiable (by simp) z)]
      rfl

/-- The coordinate line derivatives of a Lipschitz obstacle are Lᵖ on a bounded set. -/
theorem memLp_lipschitzGrad {n : ℕ} {ψ : (Fin n → ℝ) → ℝ} {K : NNReal}
    (hψ : LipschitzWith K ψ) {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] (q : ENNReal) :
    MemLp (fun x (i : Fin n) => lineDeriv ℝ ψ x (Pi.single i 1)) q μ := by
  have hm : Measurable (fun x (i : Fin n) => lineDeriv ℝ ψ x (Pi.single i (1 : ℝ))) :=
    measurable_pi_iff.2 fun i => measurable_lineDeriv hψ.continuous
  refine MemLp.of_bound hm.aestronglyMeasurable (K : ℝ) (ae_of_all _ fun x => ?_)
  refine (pi_norm_le_iff_of_nonneg K.coe_nonneg).2 fun i => ?_
  have h0 := norm_lineDeriv_le_of_lipschitz ℝ (x₀ := x) (v := Pi.single i (1 : ℝ)) hψ
  have h1 : ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  exact h0.trans ((mul_le_mul_of_nonneg_left h1 K.coe_nonneg).trans_eq (mul_one _))

/-- Multiplying a zero-trace element by a supported test yields another zero-trace element. -/
theorem exists_mul_zeroTrace {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (θ : zeroTraceSubspace B p) :
    ∃ P : zeroTraceSubspace B p,
      ⇑(P : SobolevSpace B p).value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
        (fun x => φ x * (θ : SobolevSpace B p).value x) ∧
      (fun x => (EuclideanSpace.equiv (Fin n) ℝ) ((P : SobolevSpace B p).grad x)) =ᵐ[
        volume.restrict (B : Set (Fin n → ℝ))]
        (fun x => φ x • (EuclideanSpace.equiv (Fin n) ℝ) ((θ : SobolevSpace B p).grad x) +
          (θ : SobolevSpace B p).value x • fun i => fderiv ℝ φ x (Pi.single i 1)) := by
  have hp1' : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (Fact.out : (1 : ℝ) ≤ p)
  set Dφ : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => fderiv ℝ φ x (Pi.single i 1) with hDφ
  have hDφc : Continuous Dφ :=
    continuous_pi fun i => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDφs : HasCompactSupport Dφ := by
    refine HasCompactSupport.intro hφc fun x hx => ?_
    funext i
    rw [hDφ]
    simp only
    rw [PLaplace.fderiv_eq_zero_of_notMem subset_rfl hx]
    simp
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨CD, hCD⟩ := hDφc.bounded_above_of_compact_support hDφs
  set t : SobolevSpace B p := (θ : SobolevSpace B p) with ht
  have hval : MemLp (fun x => φ x * t.value x) (ENNReal.ofReal p)
      (volume.restrict (B : Set (Fin n → ℝ))) :=
    ((Lp.memLp t.value).norm.const_mul Cφ).mono'
      (hφ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
      (ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hCφ x) (norm_nonneg _))
  set E : (Fin n → ℝ) → (Fin n → ℝ) := fun x =>
    φ x • (EuclideanSpace.equiv (Fin n) ℝ) (t.grad x) + t.value x • Dφ x with hE
  have hEm : MemLp E (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))) :=
    (((PLaplace.memLp_gradField t).norm.const_mul Cφ).add
      ((Lp.memLp t.value).norm.const_mul CD)).mono'
      ((hφ.continuous.aestronglyMeasurable.smul (PLaplace.memLp_gradField
          t).aestronglyMeasurable).add
        ((Lp.aestronglyMeasurable t.value).smul hDφc.aestronglyMeasurable :
          AEStronglyMeasurable (fun x => t.value x • Dφ x) _))
      (ae_of_all _ fun x => by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul]
        exact add_le_add (mul_le_mul_of_nonneg_right (hCφ x) (norm_nonneg _))
          ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right (hCD x) (norm_nonneg _))))
  have hint : ∀ L : Set (Fin n → ℝ), IsCompact L → L ⊆ (B : Set (Fin n → ℝ)) →
      IntegrableOn (⇑t.value) L := fun L _ hLB =>
    IntegrableOn.mono_set ((Lp.memLp t.value).integrable hp1') hLB
  have hintG : ∀ L : Set (Fin n → ℝ), IsCompact L → L ⊆ (B : Set (Fin n → ℝ)) →
      IntegrableOn (fun x i => t.grad x i) L := fun L _ hLB =>
    IntegrableOn.mono_set ((PLaplace.memLp_gradField t).integrable hp1') hLB
  have hw : HasWeakGradient B (fun x => φ x * t.value x) E := by
    have h0 : HasWeakGradient B (⇑t.value) (fun x i => t.grad x i) := t.property
    have h1 := PLaplace.hasWeakGradient_mul_test hint hintG h0 (hφ.of_le (by simp))
    refine PLaplace.hasWeakGradient_congr_ae_coord h1 (ae_of_all _ fun _ => rfl)
      (ae_of_all _ fun x i => ?_)
    rw [hE]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  obtain ⟨s, hsv, hsg, -⟩ := PLaplace.exists_sobolev_of_weakGradient_memLp (W := B) (p := p)
      hval hEm hw
  have hmem : s ∈ zeroTraceSubspace B p := by
    refine mulW_mem_zero (η := φ) (H := Dφ)
      (memLp_top_of_bound hφ.continuous.aestronglyMeasurable Cφ (ae_of_all _ hCφ))
      (memLp_top_of_bound hDφc.aestronglyMeasurable CD (ae_of_all _ hCD))
      (PLaplace.hasWeakGradient_of_contDiff hφ) θ.property ⟨hsv, ?_⟩
    filter_upwards [hsg] with x hx
    funext i
    rw [hx i, hE]
    rfl
  refine ⟨⟨s, hmem⟩, hsv, ?_⟩
  filter_upwards [hsg] with x hx
  funext i
  exact hx i

/-- The positive part of a smooth test can be realized in the zero-trace space with its truncated
gradient. -/
theorem exists_posPart_test {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {g : (Fin n → ℝ) → ℝ} {K : NNReal} (hg : LipschitzWith K g) (hg0 : ∀ x, 0 ≤ g x)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφB : tsupport φ ⊆ (B : Set (Fin n → ℝ))) :
    ∃ z : zeroTraceSubspace B p,
      ⇑(z : SobolevSpace B p).value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
        (fun x => max (φ x - g x - 0) 0) ∧
      ‖z‖ ≤ (eLpNorm φ (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ)))).toReal +
        (eLpNorm (fun x => len (fun i => fderiv ℝ φ x (Pi.single i 1))) (ENNReal.ofReal p)
          (volume.restrict (B : Set (Fin n → ℝ)))).toReal +
        (eLpNorm (fun x => len (fun i => lineDeriv ℝ g x (Pi.single i 1))) (ENNReal.ofReal p)
          (volume.restrict (B : Set (Fin n → ℝ)))).toReal := by
  have hp : 1 ≤ p := Fact.out
  set Dφ : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => fderiv ℝ φ x (Pi.single i 1) with hDφ
  set Dg : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => lineDeriv ℝ g x (Pi.single i 1) with hDg
  have hDφc : Continuous Dφ :=
    continuous_pi fun i => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDφs : HasCompactSupport Dφ := by
    refine HasCompactSupport.intro hφc fun x hx => ?_
    funext i
    rw [hDφ]
    simp only
    rw [PLaplace.fderiv_eq_zero_of_notMem subset_rfl hx]
    simp
  have hDgm : Measurable Dg := measurable_pi_iff.2 fun i => measurable_lineDeriv hg.continuous
  have hφm : MemLp φ (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))) :=
    hφ.continuous.memLp_of_hasCompactSupport hφc
  have hDφm : MemLp Dφ (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))) :=
    hDφc.memLp_of_hasCompactSupport hDφs
  have hDgL : MemLp Dg (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))) :=
    memLp_lipschitzGrad hg _
  have hw : HasWeakGradient B (fun x => φ x - g x) (fun x => Dφ x - Dg x) :=
    PLaplace.hasWeakGradient_sub (PLaplace.hasWeakGradient_of_contDiff hφ)
      (PLaplace.hasWeakGradient_of_lipschitz hg)
  have hjet : MemSobolevLoc B p hp (fun x => φ x - g x) (fun x => Dφ x - Dg x) :=
    ⟨fun V hVc _ => PLaplace.memLp_of_continuous (hφ.continuous.sub hg.continuous) hVc _,
      fun V _ hVB => (hDφm.sub hDgL).mono_measure
        (Measure.restrict_mono (subset_closure.trans hVB) le_rfl), hw⟩
  have hpp := PLaplace.posPart_locJet hp hjet 0
  set G : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun x => if 0 < φ x - g x then Dφ x - Dg x else 0 with hGdef
  have hGm : Measurable G :=
    Measurable.ite ((isOpen_lt continuous_const (hφ.continuous.sub hg.continuous)).measurableSet)
      (hDφc.measurable.sub hDgm) measurable_const
  have hGle : ∀ x, len (G x) ≤ len (Dφ x) + len (Dg x) := fun x => by
    rw [hGdef]
    simp only
    split_ifs
    · calc len (Dφ x - Dg x) = len (Dφ x + -Dg x) := by rw [sub_eq_add_neg]
        _ ≤ len (Dφ x) + len (-Dg x) := PLaplace.len_add_le _ _
        _ = len (Dφ x) + len (Dg x) := by rw [PLaplace.len_neg]
    · rw [PLaplace.len_zero]
      exact add_nonneg (PLaplace.len_nonneg _) (PLaplace.len_nonneg _)
  have hvle : ∀ x, ‖max (φ x - g x - 0) 0‖ ≤ ‖φ x‖ := fun x => by
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    refine max_le ?_ (abs_nonneg _)
    linarith [le_abs_self (φ x), hg0 x]
  have hvm : MemLp (fun x => max (φ x - g x - 0) 0) (ENNReal.ofReal p)
      (volume.restrict (B : Set (Fin n → ℝ))) :=
    hφm.norm.mono' ((((hφ.continuous.sub hg.continuous).sub continuous_const).max
      continuous_const).aestronglyMeasurable) (ae_of_all _ hvle)
  have hlenDφ := PLaplace.memLp_len hDφm
  have hlenDg := PLaplace.memLp_len hDgL
  have hGL : MemLp G (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))) :=
    (hlenDφ.add hlenDg).mono' hGm.aestronglyMeasurable (ae_of_all _ fun x =>
      (PLaplace.norm_le_len _).trans (hGle x))
  obtain ⟨z, hzv, -, hzn⟩ := PLaplace.exists_sobolev_of_weakGradient_memLp (W := B) (p := p) hvm
      hGL hpp.2.2
  have hmem : z ∈ zeroTraceSubspace B p := by
    refine mem_zeroTraceSubspace_of_isCompact z hφc hφB ?_
    filter_upwards [hzv] with x hx hxK
    rw [hx, image_eq_zero_of_notMem_tsupport hxK]
    exact max_eq_right (by linarith [hg0 x])
  refine ⟨⟨z, hmem⟩, hzv, hzn.trans ?_⟩
  have h1 : (eLpNorm (fun x => max (φ x - g x - 0) 0) (ENNReal.ofReal p)
      (volume.restrict (B : Set (Fin n → ℝ)))).toReal ≤
      (eLpNorm φ (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ)))).toReal :=
    ENNReal.toReal_mono hφm.eLpNorm_ne_top (eLpNorm_mono hvm.aestronglyMeasurable hvle)
  have h2 : (eLpNorm (fun x => len (G x)) (ENNReal.ofReal p)
      (volume.restrict (B : Set (Fin n → ℝ)))).toReal ≤
      (eLpNorm (fun x => len (Dφ x)) (ENNReal.ofReal p)
          (volume.restrict (B : Set (Fin n → ℝ)))).toReal +
        (eLpNorm (fun x => len (Dg x)) (ENNReal.ofReal p)
          (volume.restrict (B : Set (Fin n → ℝ)))).toReal := by
    rw [← ENNReal.toReal_add hlenDφ.eLpNorm_ne_top hlenDg.eLpNorm_ne_top]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hlenDφ.eLpNorm_ne_top,
      hlenDg.eLpNorm_ne_top⟩) ((eLpNorm_mono_real (g := fun x => len (Dφ x) + len (Dg x))
        (PLaplace.memLp_len hGL).aestronglyMeasurable fun x => ?_).trans
          (eLpNorm_add_le (f := fun x => len (Dφ x)) (g := fun x => len (Dg x))
            (by simpa using ENNReal.ofReal_le_ofReal hp)))
    rw [Real.norm_of_nonneg (PLaplace.len_nonneg _)]
    exact hGle x
  linarith

/-- Smooth approximants to a zero-trace element give Lᵖ approximants to its positive part. -/
theorem posPart_approx {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {g : (Fin n → ℝ) → ℝ} {K : NNReal} (hg : LipschitzWith K g) (hg0 : ∀ x, 0 ≤ g x)
    (w : zeroTraceSubspace B p) :
    ∃ (z : ℕ → zeroTraceSubspace B p) (s : ℕ → SobolevSpace B p) (C : ℝ), (∀ j, ‖z j‖ ≤ C) ∧
      Tendsto (fun j => (s j).value) atTop (𝓝 (w : SobolevSpace B p).value) ∧
      ∀ j, ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))),
        |((z j : zeroTraceSubspace B p) : SobolevSpace B p).value x -
          max ((w : SobolevSpace B p).value x - g x) 0| ≤
          |(s j).value x - (w : SobolevSpace B p).value x| := by
  have h0 : (w : SobolevSpace B p) ∈ closure ((Submodule.span ℝ {w : SobolevSpace B p |
      ∃ φ : (Fin n → ℝ) → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (B : Set (Fin n → ℝ)) ∧
      w.value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))] φ ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ φ x (Pi.single i 1)} : Submodule ℝ (SobolevSpace B p)) :
        Set (SobolevSpace B p)) := w.property
  obtain ⟨s, hsS, hslim⟩ := mem_closure_iff_seq_limit.1 h0
  choose φ hφ hφc hφB hsv hsg using fun j => span_smoothTests_dense_zeroTrace (hsS j)
  choose z hzv hzn using fun j =>
    exists_posPart_test (p := p) hg hg0 (hφ j) (hφc j) (hφB j)
  set Vmap : SobolevSpace B p →L[ℝ] Lp ℝ (ENNReal.ofReal p)
      (volume.restrict (B : Set (Fin n → ℝ))) :=
    (ContinuousLinearMap.fst ℝ _ _).comp
      ((WithLp.prodContinuousLinearEquiv (ENNReal.ofReal p) ℝ _ _).toContinuousLinearMap.comp
        (sobolevSubmodule B p).subtypeL) with hVmap
  set Gmap : SobolevSpace B p →L[ℝ] Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
      (volume.restrict (B : Set (Fin n → ℝ))) :=
    (ContinuousLinearMap.snd ℝ _ _).comp
      ((WithLp.prodContinuousLinearEquiv (ENNReal.ofReal p) ℝ _ _).toContinuousLinearMap.comp
        (sobolevSubmodule B p).subtypeL) with hGmap
  have hvt : Tendsto (fun j => (s j).value) atTop (𝓝 (w : SobolevSpace B p).value) :=
    (Vmap.continuous.tendsto _).comp hslim
  have hgt : Tendsto (fun j => (s j).grad) atTop (𝓝 (w : SobolevSpace B p).grad) :=
    (Gmap.continuous.tendsto _).comp hslim
  obtain ⟨Cv, hCv⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hvt)
  obtain ⟨Cg, hCg⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hgt)
  set Cd := (eLpNorm (fun x => len (fun i => lineDeriv ℝ g x (Pi.single i 1))) (ENNReal.ofReal p)
    (volume.restrict (B : Set (Fin n → ℝ)))).toReal
  have hbd : ∀ j, ‖z j‖ ≤ Cv + Cg + Cd := by
    intro j
    have e1 : (eLpNorm (φ j) (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ)))).toReal =
        ‖(s j).value‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae (hsv j)]
    have e2 : (eLpNorm (fun x => len (fun i => fderiv ℝ (φ j) x (Pi.single i 1)))
        (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ)))).toReal = ‖(s j).grad‖ := by
      rw [Lp.norm_def]
      congr 1
      refine eLpNorm_congr_norm_ae ?_ (Lp.aestronglyMeasurable _) ?_
      · exact (PLaplace.continuous_len.comp (continuous_pi fun i =>
          ((hφ j).continuous_fderiv (by simp)).clm_apply continuous_const)).aestronglyMeasurable
      · filter_upwards [hsg j] with x hx
        rw [Real.norm_of_nonneg (PLaplace.len_nonneg _), ← hx]
        exact (PLaplace.norm_symm_eq_len _).symm
    have := hzn j
    rw [e1, e2] at this
    linarith [hCv _ ⟨j, rfl⟩, hCg _ ⟨j, rfl⟩]
  refine ⟨z, s, Cv + Cg + Cd, hbd, hvt, fun j => ?_⟩
  filter_upwards [hzv j, hsv j] with x h3 h5
  rw [h3, h5]
  simp only [sub_zero]
  refine (abs_max_sub_max_le_abs _ _ 0).trans_eq ?_
  rw [show φ j x - g x - ((w : SobolevSpace B p).value x - g x) =
    φ j x - (w : SobolevSpace B p).value x by ring]

/-- The positive part of a zero-trace Sobolev element has zero trace. -/
theorem exists_posPart_zeroTrace {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp1 : 1 < p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {g : (Fin n → ℝ) → ℝ} {K : NNReal} (hg : LipschitzWith K g) (hg0 : ∀ x, 0 ≤ g x)
    (w : zeroTraceSubspace B p) :
    ∃ z : zeroTraceSubspace B p,
      ⇑(z : SobolevSpace B p).value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
        (fun x => max ((w : SobolevSpace B p).value x - g x) 0) := by
  obtain ⟨z, s, C, hbd, hvt, hle⟩ := posPart_approx hg hg0 w
  obtain ⟨zl, k, hk, hconv⟩ := @exists_weakly_convergent_subseq (zeroTraceSubspace B p) _
    (zeroTraceSubspace B p).normedSpace (reflexive_w1pZero B p hp1) z ⟨_, hbd⟩
  have hvm : MemLp (fun x => max ((w : SobolevSpace B p).value x - g x) 0) (ENNReal.ofReal p)
      (volume.restrict (B : Set (Fin n → ℝ))) := by
    have hgm : AEStronglyMeasurable g (volume.restrict (B : Set (Fin n → ℝ))) :=
      hg.continuous.aestronglyMeasurable
    refine (Lp.memLp (w : SobolevSpace B p).value).norm.mono'
      (((Lp.aestronglyMeasurable _).sub hgm).sup aestronglyMeasurable_const)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    refine max_le ?_ (abs_nonneg _)
    linarith [le_abs_self ((w : SobolevSpace B p).value x), hg0 x]
  refine ⟨zl, PLaplace.weakLimit_value_of_Lp hp1 hconv hvm ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs0 : Tendsto (fun j => ‖(s (k j)).value - (w : SobolevSpace B p).value‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hvt).comp hk.tendsto_atTop
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hs0
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Lp.coeFn_sub ((z (k j) : zeroTraceSubspace B p) : SobolevSpace B p).value
    (hvm.toLp _), Lp.coeFn_sub (s (k j)).value (w : SobolevSpace B p).value,
    hvm.coeFn_toLp, hle (k j)] with x h1 h2 h4 h5
  rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h4, Real.norm_eq_abs, Real.norm_eq_abs]
  exact h5

/-- The positive part of an obstacle truncation above the cutoff level belongs to the zero-trace
space. -/
theorem exists_cut_zeroTrace {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp1 : 1 < p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {g : (Fin n → ℝ) → ℝ} {K : NNReal} (hg : LipschitzWith K g) (hg0 : ∀ x, 0 ≤ g x)
    (w : zeroTraceSubspace B p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ : zeroTraceSubspace B p,
      ⇑(θ : SobolevSpace B p).value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
        (fun x => max ((w : SobolevSpace B p).value x - g x - 0) 0 -
          max ((w : SobolevSpace B p).value x - g x - δ) 0) ∧
      (fun x => (EuclideanSpace.equiv (Fin n) ℝ) ((θ : SobolevSpace B p).grad x)) =ᵐ[
        volume.restrict (B : Set (Fin n → ℝ))]
        (fun x => (if 0 < (w : SobolevSpace B p).value x - g x then
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x) -
              (fun i => lineDeriv ℝ g x (Pi.single i 1)) else 0) -
          (if δ < (w : SobolevSpace B p).value x - g x then
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x) -
              (fun i => lineDeriv ℝ g x (Pi.single i 1)) else 0)) := by
  have hp : 1 ≤ p := Fact.out
  have hp1' : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  have hgδ : LipschitzWith K (fun x => g x + δ) := LipschitzWith.of_dist_le_mul fun a c => by
    rw [Real.dist_eq, add_sub_add_right_eq_sub, ← Real.dist_eq]
    exact hg.dist_le_mul a c
  obtain ⟨z1, hz1⟩ := exists_posPart_zeroTrace hp1 hg hg0 w
  obtain ⟨z2, hz2⟩ := exists_posPart_zeroTrace hp1 hgδ (fun x => by linarith [hg0 x]) w
  set t : SobolevSpace B p := (w : SobolevSpace B p) with ht
  set Dg : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => lineDeriv ℝ g x (Pi.single i 1) with hDg
  have hval : ⇑((z1 - z2 : zeroTraceSubspace B p) : SobolevSpace B p).value =ᵐ[
      volume.restrict (B : Set (Fin n → ℝ))]
      (fun x => max (t.value x - g x - 0) 0 - max (t.value x - g x - δ) 0) := by
    have e : ((z1 - z2 : zeroTraceSubspace B p) : SobolevSpace B p).value =
        (z1 : SobolevSpace B p).value - (z2 : SobolevSpace B p).value := rfl
    rw [e]
    filter_upwards [Lp.coeFn_sub (z1 : SobolevSpace B p).value (z2 : SobolevSpace B p).value,
      hz1, hz2] with x h0 h1 h2
    rw [h0, Pi.sub_apply, h1, h2, sub_zero, sub_add_eq_sub_sub]
  refine ⟨z1 - z2, hval, ?_⟩
  have hDgL : MemLp Dg (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))) :=
    memLp_lipschitzGrad hg _
  have hjet : MemSobolevLoc B p hp (fun x => t.value x - g x)
      (fun x => (EuclideanSpace.equiv (Fin n) ℝ) (t.grad x) - Dg x) := by
    refine ⟨fun V hVc hVB => ((Lp.memLp t.value).mono_measure
        (Measure.restrict_mono (subset_closure.trans hVB) le_rfl)).sub
        (PLaplace.memLp_of_continuous hg.continuous hVc _),
      fun V _ hVB => ((PLaplace.memLp_gradField t).sub hDgL).mono_measure
        (Measure.restrict_mono (subset_closure.trans hVB) le_rfl), ?_⟩
    have h0 : HasWeakGradient B (⇑t.value) (fun x i => t.grad x i) := t.property
    exact PLaplace.hasWeakGradient_sub h0 (PLaplace.hasWeakGradient_of_lipschitz hg)
  have J1 := PLaplace.posPart_locJet hp hjet 0
  have J2 := PLaplace.posPart_locJet hp hjet δ
  have hΘ := PLaplace.hasWeakGradient_sub J1.2.2 J2.2.2
  have hθ : HasWeakGradient B (fun x => max (t.value x - g x - 0) 0 - max (t.value x - g x - δ) 0)
      (fun x i => ((z1 - z2 : zeroTraceSubspace B p) : SobolevSpace B p).grad x i) := by
    have h0 : HasWeakGradient B (⇑((z1 - z2 : zeroTraceSubspace B p) : SobolevSpace B p).value)
        (fun x i => ((z1 - z2 : zeroTraceSubspace B p) : SobolevSpace B p).grad x i) :=
      ((z1 - z2 : zeroTraceSubspace B p) : SobolevSpace B p).property
    exact PLaplace.hasWeakGradient_congr_ae_coord h0 hval (ae_of_all _ fun _ _ => rfl)
  have hl1 : LocallyIntegrableOn
      (fun x i => ((z1 - z2 : zeroTraceSubspace B p) : SobolevSpace B p).grad x i)
      (B : Set (Fin n → ℝ)) volume :=
    IntegrableOn.locallyIntegrableOn ((PLaplace.memLp_gradField _).integrable hp1')
  have hl2 := PLaplace.locallyIntegrableOn_of_memLpLoc (hr := hp)
    (fun V hVc hVB => (J1.2.1 V hVc hVB).sub (J2.2.1 V hVc hVB))
  have key := PLaplace.ae_eq_of_hasWeakGradient hθ hΘ hl1 hl2
  simp only [inf_idem] at key
  filter_upwards [key] with x hx
  exact hx

/-- A positive-part zero-trace element realizes the indicated truncated gradient. -/
theorem exists_posPart_grad {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp1 : 1 < p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {g : (Fin n → ℝ) → ℝ} {K : NNReal} (hg : LipschitzWith K g) (hg0 : ∀ x, 0 ≤ g x)
    (w : zeroTraceSubspace B p) :
    ∃ z : zeroTraceSubspace B p,
      ⇑(z : SobolevSpace B p).value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
        (fun x => max ((w : SobolevSpace B p).value x - g x - 0) 0) ∧
      (fun x => (EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x)) =ᵐ[
        volume.restrict (B : Set (Fin n → ℝ))]
        (fun x => if 0 < (w : SobolevSpace B p).value x - g x then
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x) -
              (fun i => lineDeriv ℝ g x (Pi.single i 1)) else 0) := by
  have hp : 1 ≤ p := Fact.out
  have hp1' : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  obtain ⟨z1, hz1⟩ := exists_posPart_zeroTrace hp1 hg hg0 w
  set t : SobolevSpace B p := (w : SobolevSpace B p) with ht
  have hval : ⇑(z1 : SobolevSpace B p).value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
      (fun x => max (t.value x - g x - 0) 0) := by
    filter_upwards [hz1] with x hx
    rw [hx, sub_zero]
  refine ⟨z1, hval, ?_⟩
  have hDgL : MemLp (fun x i => lineDeriv ℝ g x (Pi.single i 1)) (ENNReal.ofReal p)
      (volume.restrict (B : Set (Fin n → ℝ))) := memLp_lipschitzGrad hg _
  have hjet : MemSobolevLoc B p hp (fun x => t.value x - g x)
      (fun x => (EuclideanSpace.equiv (Fin n) ℝ) (t.grad x) -
        (fun i => lineDeriv ℝ g x (Pi.single i 1))) := by
    refine ⟨fun V hVc hVB => ((Lp.memLp t.value).mono_measure
        (Measure.restrict_mono (subset_closure.trans hVB) le_rfl)).sub
        (PLaplace.memLp_of_continuous hg.continuous hVc _),
      fun V _ hVB => ((PLaplace.memLp_gradField t).sub hDgL).mono_measure
        (Measure.restrict_mono (subset_closure.trans hVB) le_rfl), ?_⟩
    have h0 : HasWeakGradient B (⇑t.value) (fun x i => t.grad x i) := t.property
    exact PLaplace.hasWeakGradient_sub h0 (PLaplace.hasWeakGradient_of_lipschitz hg)
  have J1 := PLaplace.posPart_locJet hp hjet 0
  have hθ : HasWeakGradient B (fun x => max (t.value x - g x - 0) 0)
      (fun x i => (z1 : SobolevSpace B p).grad x i) := by
    have h0 : HasWeakGradient B (⇑(z1 : SobolevSpace B p).value)
        (fun x i => (z1 : SobolevSpace B p).grad x i) := (z1 : SobolevSpace B p).property
    exact PLaplace.hasWeakGradient_congr_ae_coord h0 hval (ae_of_all _ fun _ _ => rfl)
  have hl1 : LocallyIntegrableOn (fun x i => (z1 : SobolevSpace B p).grad x i)
      (B : Set (Fin n → ℝ)) volume :=
    IntegrableOn.locallyIntegrableOn ((PLaplace.memLp_gradField _).integrable hp1')
  have key := PLaplace.ae_eq_of_hasWeakGradient hθ J1.2.2 hl1
    (PLaplace.locallyIntegrableOn_of_memLpLoc J1.2.1)
  simp only [inf_idem] at key
  filter_upwards [key] with x hx
  exact hx

/-- The positive part of the difference of two obstacle solutions is a zero-trace competitor. -/
theorem exists_posPart_diff {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp1 : 1 < p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {ψ₁ ψ₂ : (Fin n → ℝ) → ℝ} {K₁ K₂ : NNReal} (hψ₁ : LipschitzWith K₁ ψ₁)
    (hψ₂ : LipschitzWith K₂ ψ₂) (hψ : ∀ x, ψ₁ x ≤ ψ₂ x) (w₁ w₂ : zeroTraceSubspace B p) :
    ∃ d : zeroTraceSubspace B p,
      ⇑(d : SobolevSpace B p).value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
        (fun x => max (((w₁ - w₂ : zeroTraceSubspace B p) : SobolevSpace B p).value x -
          (ψ₂ x - ψ₁ x) - 0) 0) ∧
      ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))),
        (EuclideanSpace.equiv (Fin n) ℝ) ((d : SobolevSpace B p).grad x) =
          if 0 < ((w₁ - w₂ : zeroTraceSubspace B p) : SobolevSpace B p).value x -
              (ψ₂ x - ψ₁ x) then
            ((fun i => lineDeriv ℝ ψ₁ x (Pi.single i 1)) +
                (EuclideanSpace.equiv (Fin n) ℝ) ((w₁ : SobolevSpace B p).grad x)) -
              ((fun i => lineDeriv ℝ ψ₂ x (Pi.single i 1)) +
                (EuclideanSpace.equiv (Fin n) ℝ) ((w₂ : SobolevSpace B p).grad x))
          else 0 := by
  have hp1' : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp1.le
  have hg : LipschitzWith (K₂ + K₁) (fun x => ψ₂ x - ψ₁ x) := hψ₂.sub hψ₁
  obtain ⟨d, hdv, hdg⟩ := exists_posPart_grad hp1 hg (fun x => sub_nonneg.2 (hψ x)) (w₁ - w₂)
  have hDg : ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))),
      (fun i => lineDeriv ℝ (fun x => ψ₂ x - ψ₁ x) x (Pi.single i 1)) =
        (fun i => lineDeriv ℝ ψ₂ x (Pi.single i 1)) -
          fun i => lineDeriv ℝ ψ₁ x (Pi.single i 1) := by
    have h1 := PLaplace.hasWeakGradient_of_lipschitz (Ω := B) hg
    have h2 := PLaplace.hasWeakGradient_sub (PLaplace.hasWeakGradient_of_lipschitz (Ω := B) hψ₂)
      (PLaplace.hasWeakGradient_of_lipschitz (Ω := B) hψ₁)
    have key := PLaplace.ae_eq_of_hasWeakGradient h1 h2
      (IntegrableOn.locallyIntegrableOn ((memLp_lipschitzGrad hg _).integrable hp1'))
      (IntegrableOn.locallyIntegrableOn (((memLp_lipschitzGrad hψ₂ _).sub
        (memLp_lipschitzGrad hψ₁ _)).integrable hp1'))
    simp only [inf_idem] at key
    filter_upwards [key] with x hx
    exact hx
  refine ⟨d, hdv, ?_⟩
  filter_upwards [hdg, PLaplace.gradField_sub w₁ w₂, hDg] with x h1 h2 h3
  rw [h1]
  by_cases hS : 0 < ((w₁ - w₂ : zeroTraceSubspace B p) : SobolevSpace B p).value x -
      (ψ₂ x - ψ₁ x)
  · rw [ite_eq_left hS, ite_eq_left hS, h2, h3]
    abel
  · rw [ite_eq_right hS, ite_eq_right hS]

end

end PLaplace
