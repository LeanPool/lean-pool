/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.TruncationData.GradientConvergence
public import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.TruncationData.FluxTails
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import LeanPool.SolaUnique.Frozen.Measure.ProblemIsSmoothTest
public import LeanPool.SolaUnique.Library.Classical.Vitali.Strong

/-!
# Good heights and convergence of truncated fluxes

Select heights avoiding atoms and estimate the shifted truncation tests.
Strong convergence of the capped fluxes identifies the limiting datum.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff ZeroAtInfty

namespace PLaplace.Testing

variable {n : ℕ}

/-! ### Good heights -/

/-- Good heights: for a finite measure `ν` on `ℝ`, every interval `[N + 1, N + 2]`
contains a height `k` with `ν [k - r, k + r] ≤ A r` for all small `r > 0`, where
`A = 2 (ν(ℝ) + 2)` does not depend on `N` (Lebesgue differentiation of `ν`, Besicovitch, and
`∫_{[N+1, N+2]} dν/dk ≤ ν(ℝ)`). -/
theorem RR4_good_heights (ν : Measure ℝ) [IsFiniteMeasure ν] (N : ℕ) :
    ∃ k ∈ Set.Icc ((N : ℝ) + 1) (N + 2), ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ν (Metric.closedBall k r) ≤ ENNReal.ofReal (2 * (ν.real Set.univ + 2) * r) := by
  set S := Set.Icc ((N : ℝ) + 1) (N + 2)
  set R : ENNReal := ν Set.univ + 1 with hR
  have hRt : R ≠ ⊤ := ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.one_ne_top⟩
  have hae := Besicovitch.ae_tendsto_rnDeriv ν volume
  have hgood : ∃ k ∈ S, ν.rnDeriv volume k ≤ R ∧ Tendsto (fun r =>
      ν (Metric.closedBall k r) / volume (Metric.closedBall k r)) (𝓝[>] 0)
        (𝓝 (ν.rnDeriv volume k)) := by
    by_contra hcon
    push Not at hcon
    have hlt : ∀ᵐ k ∂volume.restrict S, R < ν.rnDeriv volume k := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hae] with k hk hkS
      by_contra hle
      exact hcon k hkS (not_lt.1 hle) hk
    have h1 : ∫⁻ k in S, R ∂volume ≤ ∫⁻ k in S, ν.rnDeriv volume k ∂volume :=
      lintegral_mono_ae (hlt.mono fun k hk => hk.le)
    have h2 : ∫⁻ k in S, ν.rnDeriv volume k ∂volume ≤ ν S :=
      Measure.setLIntegral_rnDeriv_le S
    have hS1 : volume S = 1 := by
      rw [Real.volume_Icc]
      norm_num
    rw [setLIntegral_const, hS1, mul_one] at h1
    have h3 : ν S ≤ ν Set.univ := measure_mono (Set.subset_univ _)
    have h4 : R ≤ ν Set.univ := h1.trans (h2.trans h3)
    rw [hR] at h4
    exact absurd h4 (not_le.2 (ENNReal.lt_add_right (measure_ne_top _ _) one_ne_zero))
  obtain ⟨k, hkS, hkR, hk⟩ := hgood
  refine ⟨k, hkS, ?_⟩
  have hlt : ν.rnDeriv volume k < R + 1 :=
    lt_of_le_of_lt hkR (ENNReal.lt_add_right hRt one_ne_zero)
  filter_upwards [hk.eventually (gt_mem_nhds hlt), self_mem_nhdsWithin] with r hr hr0
  have hr0' : (0 : ℝ) < r := hr0
  rw [Real.volume_closedBall] at hr
  have hvol0 : ENNReal.ofReal (2 * r) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  rw [ENNReal.div_lt_iff (Or.inl hvol0) (Or.inl ENNReal.ofReal_ne_top)] at hr
  refine hr.le.trans (le_of_eq ?_)
  rw [hR, ← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add measureReal_nonneg zero_le_one,
    ← ENNReal.ofReal_add (by positivity) zero_le_one, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Bands of an a.e. convergent sequence: for `f j → F` a.e. and a finite weight `w`, eventually
`∫_{S j} w ≤ ∫_{||F| - k| ≤ 2τ} w + δ` when `S j ⊆ {k - τ ≤ |f j| ≤ k + τ}`. -/
theorem RR4_band_eventually {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (f : ℕ → α → ℝ) (F : α → ℝ) (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (F x)))
    (w : α → ENNReal) (hw : ∫⁻ x, w x ∂μ ≠ ⊤) (k τ : ℝ) (hτ : 0 < τ) (S : ℕ → Set α)
    (hS : ∀ j, S j ⊆ {x | k - τ ≤ |f j x| ∧ |f j x| ≤ k + τ}) :
    ∀ δ : ENNReal, 0 < δ → ∀ᶠ j in atTop, ∫⁻ x in S j, w x ∂μ ≤
      ∫⁻ x in {x | |F x| ∈ Metric.closedBall k (2 * τ)}, w x ∂μ + δ := by
  intro δ hδ
  obtain ⟨δ', hδ', hδw⟩ := exists_pos_setLIntegral_lt_of_measure_lt hw hδ.ne'
  have hFm : AEStronglyMeasurable F μ := aestronglyMeasurable_of_tendsto_ae atTop hf hlim
  have hTM := (tendstoInMeasure_iff_norm.1 (tendstoInMeasure_of_tendsto_ae hf hlim)) τ hτ
  filter_upwards [hTM.eventually (gt_mem_nhds hδ')] with j hj
  have hsub : S j ⊆ {x | |F x| ∈ Metric.closedBall k (2 * τ)} ∪
      {x | τ ≤ ‖f j x - F x‖} := by
    intro x hx
    obtain ⟨h1, h2⟩ := hS j hx
    by_cases hc : τ ≤ ‖f j x - F x‖
    · exact Or.inr hc
    · left
      rw [not_le, Real.norm_eq_abs] at hc
      change |F x| ∈ Metric.closedBall k (2 * τ)
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      have h3 := abs_sub_abs_le_abs_sub (f j x) (F x)
      have h4 := abs_sub_abs_le_abs_sub (F x) (f j x)
      rw [abs_sub_comm (F x)] at h4
      constructor <;> linarith
  calc ∫⁻ x in S j, w x ∂μ ≤ ∫⁻ x in {x | |F x| ∈ Metric.closedBall k (2 * τ)} ∪
        {x | τ ≤ ‖f j x - F x‖}, w x ∂μ := lintegral_mono_set hsub
    _ ≤ ∫⁻ x in {x | |F x| ∈ Metric.closedBall k (2 * τ)}, w x ∂μ +
        ∫⁻ x in {x | τ ≤ ‖f j x - F x‖}, w x ∂μ := lintegral_union_le _ _ _
    _ ≤ _ := by
        gcongr
        exact (hδw _ hj).le

/-! ### The measure bound at a height -/

theorem RR4_dot_neg_right (ξ η : Fin n → ℝ) : dot ξ (-η) = -dot ξ η := by
  simp only [dot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem RR4_ite_pos {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp [h]

theorem RR4_ite_neg {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  simp [h]

/-- Pointwise identity behind the level estimate: testing with
`T_k(w + t φ) - T_k(w)` produces `t a(D T_k w)·∇φ` plus a level term carried by the band
`{k - τ ≤ |w| < k + τ}`, `τ = t sup |φ|`. -/
theorem RR4_level_pointwise {A : (Fin n → ℝ) → (Fin n → ℝ)} (hA0 : A 0 = 0)
    {k t Lφ wv φv : ℝ} (ht : 0 < t) (hφv : |φv| ≤ Lφ) (dw dφ : Fin n → ℝ) :
    |dot (A dw) ((if |wv + t * φv| < k then dw + t • dφ else 0) - (if |wv| < k then dw else 0)) -
        t * dot (A (if |wv| < k then dw else 0)) dφ| ≤
      {s : ℝ | k - t * Lφ ≤ |s| ∧ |s| < k + t * Lφ}.indicator
        (fun _ => |dot (A dw) dw| + t * |dot (A dw) dφ|) wv := by
  have htφ : |t * φv| ≤ t * Lφ := by rw [abs_mul, abs_of_pos ht]; exact
      mul_le_mul_of_nonneg_left hφv ht.le
  have h1 := abs_add_le wv (t * φv)
  have h2 := abs_sub_abs_le_abs_sub wv (-(t * φv))
  rw [sub_neg_eq_add, abs_neg] at h2
  by_cases hband : k - t * Lφ ≤ |wv| ∧ |wv| < k + t * Lφ
  · rw [Set.indicator_of_mem (show wv ∈ {s : ℝ | k - t * Lφ ≤ |s| ∧ |s| < k + t * Lφ} from hband)]
    have hpos : 0 ≤ |dot (A dw) dw| + t * |dot (A dw) dφ| := by positivity
    have hsum : |dot (A dw) dw + t * dot (A dw) dφ| ≤ |dot (A dw) dw| + t * |dot (A dw) dφ| := by
      calc |dot (A dw) dw + t * dot (A dw) dφ| ≤ |dot (A dw) dw| + |t * dot (A dw) dφ| :=
            abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_of_pos ht]
    by_cases hP : |wv + t * φv| < k <;> by_cases hZ : |wv| < k
    · rw [RR4_ite_pos hP, RR4_ite_pos hZ, add_sub_cancel_left, dot_smul, sub_self,
        abs_zero]
      exact hpos
    · rw [RR4_ite_pos hP, RR4_ite_neg hZ, sub_zero, hA0, RR4_dot_zero_left, mul_zero, sub_zero,
        dot_add_right, dot_smul]
      exact hsum
    · rw [RR4_ite_neg hP, RR4_ite_pos hZ, zero_sub, RR4_dot_neg_right, ← neg_add', abs_neg]
      exact hsum
    · rw [RR4_ite_neg hP, RR4_ite_neg hZ, sub_zero, RR4_dot_zero_right, hA0, RR4_dot_zero_left,
        mul_zero, sub_zero, abs_zero]
      exact hpos
  · rw [Set.indicator_of_notMem (show wv ∉ {s : ℝ | k - t * Lφ ≤ |s| ∧ |s| < k + t * Lφ}
      from hband)]
    rw [not_and_or, not_le, not_lt] at hband
    rcases hband with hlow | hhigh
    · have hP : |wv + t * φv| < k := by linarith
      have hZ : |wv| < k := by linarith [abs_nonneg (t * φv)]
      rw [RR4_ite_pos hP, RR4_ite_pos hZ, add_sub_cancel_left, dot_smul, sub_self,
        abs_zero]
    · have hP : ¬ |wv + t * φv| < k := by
        rw [not_lt]
        linarith
      have hZ : ¬ |wv| < k := by
        rw [not_lt]
        have : 0 ≤ t * Lφ := (abs_nonneg _).trans htφ
        linarith
      rw [RR4_ite_neg hP, RR4_ite_neg hZ, sub_zero, RR4_dot_zero_right, hA0, RR4_dot_zero_left,
        mul_zero, sub_zero, abs_zero]

/-- The truncation `T_k(w + t z)` in `W^{1,p}_0(Ω)`, with its value and gradient. -/
theorem RR4_trunc_shift {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (k : ℝ) (hk : 0 < k) (t : ℝ) (w z : zeroTraceSubspace Ω p) :
    ∃ P : zeroTraceSubspace Ω p,
      (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), (P : SobolevSpace Ω p).value x =
        trunc k hk ((w : SobolevSpace Ω p).value x + t * (z : SobolevSpace Ω p).value x)) ∧
      (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), (P : SobolevSpace Ω p).grad x =
        if |(w : SobolevSpace Ω p).value x + t * (z : SobolevSpace Ω p).value x| < k then
          (w : SobolevSpace Ω p).grad x + t • (z : SobolevSpace Ω p).grad x else 0) := by
  obtain ⟨Pt, hPt⟩ :=
    (exists_truncation k hk ((w + t • z : zeroTraceSubspace Ω p) : SobolevSpace Ω p)).exists
  have e : ((w + t • z : zeroTraceSubspace Ω p) : SobolevSpace Ω p).value =
      (w : SobolevSpace Ω p).value + t • (z : SobolevSpace Ω p).value := rfl
  have e' : ((w + t • z : zeroTraceSubspace Ω p) : SobolevSpace Ω p).grad =
      (w : SobolevSpace Ω p).grad + t • (z : SobolevSpace Ω p).grad := rfl
  have hval : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ((w + t • z : zeroTraceSubspace Ω p) : SobolevSpace Ω p).value x =
        (w : SobolevSpace Ω p).value x + t * (z : SobolevSpace Ω p).value x := by
    rw [e]
    filter_upwards [Lp.coeFn_add (w : SobolevSpace Ω p).value (t • (z : SobolevSpace Ω p).value),
      Lp.coeFn_smul t (z : SobolevSpace Ω p).value] with x h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
  have hgr : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ((w + t • z : zeroTraceSubspace Ω p) : SobolevSpace Ω p).grad x =
        (w : SobolevSpace Ω p).grad x + t • (z : SobolevSpace Ω p).grad x := by
    rw [e']
    filter_upwards [Lp.coeFn_add (w : SobolevSpace Ω p).grad (t • (z : SobolevSpace Ω p).grad),
      Lp.coeFn_smul t (z : SobolevSpace Ω p).grad] with x h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply]
  refine ⟨⟨Pt, RR4_truncW_mem_zero k hk (w + t • z).2 hPt⟩, ?_, ?_⟩
  · filter_upwards [hPt.1, hval] with x h1 h2
    change Pt.value x = _
    rw [h1, h2]
  · filter_upwards [hPt.2, hval, hgr] with x h1 h2 h3
    change Pt.grad x = _
    rw [h1, h2, h3]

/-- The truncation is `1`-Lipschitz. -/
theorem RR4_trunc_lip (k : ℝ) (hk : 0 < k) (s s' : ℝ) :
    |trunc k hk s - trunc k hk s'| ≤ |s - s'| := by
  unfold trunc
  rw [abs_le]
  have h1 := le_abs_self (s - s')
  have h2 := neg_abs_le (s - s')
  simp only [max_def, min_def]
  constructor <;> split_ifs <;> linarith

/-- An `Lᵖ` norm bound from a pointwise bound `|f| ≤ |g| + c |h|`. -/
theorem RR4_Lp_norm_le_add {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {r : ℝ} [Fact (1 ≤ r)] (f g h : Lp E (ENNReal.ofReal r) μ) {c : ℝ}
    (hc : 0 ≤ c) (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖ + c * ‖h x‖) : ‖f‖ ≤ ‖g‖ + c * ‖h‖ := by
  have hr1 : 1 ≤ ENNReal.ofReal r := by
    rw [ENNReal.one_le_ofReal]
    exact Fact.out
  have h1 : eLpNorm (⇑f) (ENNReal.ofReal r) μ ≤
      eLpNorm ((fun x => ‖g x‖) + fun x => c * ‖h x‖) (ENNReal.ofReal r) μ := by
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable f) ?_
    filter_upwards [hb] with x hx
    rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hx
  have h2 := eLpNorm_add_le (f := fun x => ‖g x‖) (g := fun x => c * ‖h x‖)
    (μ := μ) hr1
  have h3 : eLpNorm (fun x => c * ‖h x‖) (ENNReal.ofReal r) μ =
      ENNReal.ofReal c * eLpNorm (⇑h) (ENNReal.ofReal r) μ := by
    have e : (fun x => c * ‖h x‖) = c • fun x => ‖h x‖ := rfl
    rw [e, eLpNorm_const_smul, eLpNorm_norm _ (Lp.aestronglyMeasurable h),
      Real.eNorm_eq_ofReal hc]
  rw [h3, eLpNorm_norm _ (Lp.aestronglyMeasurable g)] at h2
  have h4 := h1.trans h2
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def]
  have hfin : eLpNorm (⇑g) (ENNReal.ofReal r) μ + ENNReal.ofReal c *
      eLpNorm (⇑h) (ENNReal.ofReal r) μ ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨Lp.eLpNorm_ne_top _,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)⟩
  have h5 := ENNReal.toReal_mono hfin h4
  rwa [ENNReal.toReal_add (Lp.eLpNorm_ne_top _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (Lp.eLpNorm_ne_top _)), ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h5

/-- `|a(ξ)·ξ| ≤ a(ξ)·ξ + 2 a₀` under the coercivity bound `a(ξ)·ξ ≥ c₀|ξ|^p - a₀`. -/
theorem RR4_abs_dot_self_le {c₀ p α₀ s : ℝ} (hc₀ : 0 < c₀) {l : ℝ} (hl : 0 ≤ l)
    (hα : 0 ≤ α₀) (h : c₀ * l ^ p - α₀ ≤ s) : |s| ≤ s + 2 * α₀ := by
  have : 0 ≤ c₀ * l ^ p := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- An `L^{p'}` field against a bounded field is integrable (finite measure). -/
theorem RR4_integrable_dot_bdd {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} (hp : 1 < p)
    {A Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hA : MemLp (fun x => len (A x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hΦm : AEStronglyMeasurable Φ (volume.restrict (Ω : Set (Fin n → ℝ)))) {L : ℝ}
    (hΦ : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), len (Φ x) ≤ L) :
    Integrable (fun x => dot (A x) (Φ x)) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hp1 : 0 < p - 1 := by linarith
  have hAi := hA.integrable (by rw [ENNReal.one_le_ofReal, le_div_iff₀ hp1]; linarith)
  refine (hAi.const_mul L).mono' (continuous_dot.comp_aestronglyMeasurable
    (hAm.prodMk hΦm)) ?_
  filter_upwards [hΦ] with x hx
  rw [Real.norm_eq_abs]
  calc |dot (A x) (Φ x)| ≤ len (A x) * len (Φ x) := abs_dot_le _ _
    _ ≤ len (A x) * L := mul_le_mul_of_nonneg_left hx (len_nonneg _)
    _ = L * len (A x) := mul_comm _ _

/-- A smooth test, restricted to the Dirichlet carrier `Ω`, as an element of `C₀(Ω)`. -/
@[expose] noncomputable def RR4_testC0 {Ω : TopologicalSpace.Opens (Fin n → ℝ)} (φ : (Fin n → ℝ)
    → ℝ)
    (hφ : Problem.dirichlet.IsSmoothTest Ω φ) : C₀(↥(Problem.dirichlet.carrier Ω), ℝ) where
  toFun := fun x => φ x
  continuous_toFun := hφ.1.continuous.comp continuous_subtype_val
  zero_at_infty' := by
    have hψcs : HasCompactSupport (fun x : Problem.dirichlet.carrier Ω => φ x) := by
      have hT : IsCompact (Subtype.val ⁻¹' tsupport φ : Set (Problem.dirichlet.carrier Ω)) := by
        rw [Subtype.isCompact_iff, Subtype.image_preimage_coe]
        convert hφ.2.1.isCompact using 1
        exact Set.inter_eq_right.2 hφ.2.2
      exact hT.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_comp_subset_preimage φ continuous_subtype_val)
    exact hψcs.is_zero_at_infty

theorem RR4_testC0_apply {Ω : TopologicalSpace.Opens (Fin n → ℝ)} (φ : (Fin n → ℝ) → ℝ)
    (hφ : Problem.dirichlet.IsSmoothTest Ω φ) (x : Problem.dirichlet.carrier Ω) :
    RR4_testC0 φ hφ x = φ x := rfl

/-- The truncation energy bound `∫ |D T_m v j|^p ≤ E m` for `m ≥ 1`, from `RR4_energy`. -/
theorem RR4_energy_lin {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {c₀ : ℝ} (hc₀ : 0 < c₀)
    {a₀ : (Fin n → ℝ) → ℝ} (ha₀ : Integrable a₀ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₀ x ∧
      ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ)
    (v : ℕ → zeroTraceSubspace Ω p)
    (g : ℕ → (Fin n → ℝ) → ℝ) (F : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (hgi : ∀ j, Integrable (g j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {M : ℝ} (hM : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), |g j x| ≤ M)
    (hFm : ∀ j, MemLp (fun x => len (F j x)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1)) ≤ 1)
    (hv : ∀ j, ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => g j x * (z : SobolevSpace Ω p).value x)
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (F j x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), g j x * (z : SobolevSpace Ω p).value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (F j x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x))) :
    ∃ E : ℝ, ∀ j (m : ℝ) (hm : 0 < m) (Z : SobolevSpace Ω p),
      IsTruncationOf m hm (v j : SobolevSpace Ω p) Z → 1 ≤ m →
        ∫ x in (Ω : Set (Fin n → ℝ)), ‖Z.grad x‖ ^ p ≤ E * m := by
  obtain ⟨K, hK0, hE⟩ := RR4_energy (Ω := Ω) hp hc₀
  have hM0 : 0 ≤ M := (integral_nonneg fun x => abs_nonneg _).trans (hM 0)
  have hA₀ : 0 ≤ ∫ x in (Ω : Set (Fin n → ℝ)), a₀ x :=
    integral_nonneg_of_ae (hcoer.mono fun x hx => hx.1)
  refine ⟨2 / c₀ * (M + (∫ x in (Ω : Set (Fin n → ℝ)), a₀ x) + K),
    fun j m hm Z hZ hm1 => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hv j ⟨Z, RR4_truncW_mem_zero m hm (v j).2 hZ⟩
  have hen := hE a a₀ ha₀ hcoer m hm _ Z hZ (g j) (F j) (hgi j) (hFm j).1 h1 h2 h3 h4
  have e1 := mul_le_mul_of_nonneg_left (hM j) hm.le
  have e2 := mul_le_mul_of_nonneg_left (hFm j).2 hK0
  have e3 := le_mul_of_one_le_left hA₀ hm1
  have e4 := le_mul_of_one_le_left hK0 hm1
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₀]
  nlinarith

/-- The `L^{p'}` norm of the flux `a(x, G)` is at most `c₁ ‖G‖ₚ^{p-1} + ‖a₁‖_{p'}`. -/
theorem RR4_flux_eLpNorm_le {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {c₁ : ℝ} (hc₁ : 0 < c₁) {a₁ : (Fin n → ℝ) → ℝ}
    (ha₁ : MemLp a₁ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₁ x ∧
      ∀ ξ : Fin n → ℝ, len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x)
    (G : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {C : ℝ} (hG : ‖G‖ ≤ C) :
    eLpNorm (fun x => len (a x (WithLp.ofLp (G x)))) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
      ‖c₁‖ₑ * ENNReal.ofReal C ^ (p - 1) +
        eLpNorm a₁ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have hp1 : 0 < p - 1 := by linarith
  have hq1 : 1 ≤ ENNReal.ofReal (p / (p - 1)) := by
    rw [ENNReal.one_le_ofReal, le_div_iff₀ hp1]
    linarith
  have hlenm := (RR4_flux_memLp hp ha hc₁ ha₁ hgrow G).2.aestronglyMeasurable
  have h1 : eLpNorm (fun x => len (a x (WithLp.ofLp (G x)))) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
      eLpNorm ((fun x => c₁ * ‖G x‖ ^ (p - 1)) + a₁) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine eLpNorm_mono_ae hlenm ?_
    filter_upwards [hgrow] with x hx
    rw [norm_len, Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (by
      have := Real.rpow_nonneg (norm_nonneg (G x)) (p - 1)
      nlinarith [hx.1]), norm_ofLp_eq_len]
    exact hx.2 _
  have h2 := eLpNorm_add_le (f := fun x => c₁ * ‖G x‖ ^ (p - 1)) (g := a₁)
    (μ := volume.restrict (Ω : Set (Fin n → ℝ))) hq1
  have h3 : eLpNorm (fun x => c₁ * ‖G x‖ ^ (p - 1)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) ≤ ‖c₁‖ₑ * ENNReal.ofReal C ^ (p - 1) := by
    have e1 : (fun x => c₁ * ‖G x‖ ^ (p - 1)) = c₁ • fun x => ‖G x‖ ^ (p - 1) := rfl
    rw [e1, eLpNorm_const_smul, eLpNorm_norm_rpow _ (Lp.aestronglyMeasurable G) hp1,
      ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hp1.ne']
    gcongr
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top G), ← Lp.norm_def]
    exact ENNReal.ofReal_le_ofReal hG
  exact h1.trans (h2.trans (add_le_add h3 le_rfl))

/-- Flux convergence (DMM, Theorem 2.5 and Remark 3.2): for a bounded measurable field `Φ`,
`∫ a(x, D T_k v j)·Φ → ∫ a(x, D T_k u)·Φ`. The fluxes converge in measure (every subsequence has
an a.e. convergent subsequence, `RR4_grad_ae_subseq`), are bounded in `L^{p'}`, `p' > 1`, so
Vitali’s theorem gives convergence in `L¹`. -/
theorem RR4_flux_tendsto {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {c₀ c₁ : ℝ} {a₀ a₁ : (Fin n → ℝ) → ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (ha₀ : Integrable a₀ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (ha₁ : MemLp a₁ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hstr : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₀ x ∧ 0 ≤ a₁ x ∧ a x 0 = 0 ∧
        (∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (a x ξ - a x η) (ξ - η)) ∧
        ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ ∧
          len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x)
    (u : (Fin n → ℝ) → EReal) (v : ℕ → zeroTraceSubspace Ω p)
    (g : ℕ → (Fin n → ℝ) → ℝ) (F : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (hgi : ∀ j, Integrable (g j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {M : ℝ} (hM : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), |g j x| ≤ M)
    (hFc : ∀ j, Continuous (F j))
    (hFm : ∀ j, MemLp (fun x => len (F j x)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1)) ≤ 1)
    (hFN : Tendsto (fun j => (∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1))) ^
      (1 / (p / (p - 1)))) atTop (𝓝 0))
    (hv : ∀ j, ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => g j x * (z : SobolevSpace Ω p).value x)
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (F j x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), g j x * (z : SobolevSpace Ω p).value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (F j x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
    (hlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (((v j : SobolevSpace Ω p).value x : ℝ) : EReal)) atTop (𝓝 (u x)))
    (k : ℝ) (hk : 0 < k) (W : zeroTraceSubspace Ω p)
    (hW : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      (((W : SobolevSpace Ω p).value x : ℝ) : EReal) =
        max (-((k : ℝ) : EReal)) (min ((k : ℝ) : EReal) (u x)))
    (Z : ℕ → zeroTraceSubspace Ω p)
    (hZ : ∀ j, IsTruncationOf k hk (v j : SobolevSpace Ω p) (Z j : SobolevSpace Ω p))
    {C : ℝ} (hC : ∀ j, ‖(Z j : SobolevSpace Ω p).grad‖ ≤ C)
    (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (hΦm : AEStronglyMeasurable Φ (volume.restrict (Ω : Set (Fin n → ℝ))))
    {L : ℝ} (hΦ : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), len (Φ x) ≤ L) :
    Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (a x (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x))) (Φ x)) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)),
        dot (a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x))) (Φ x))) := by
  have hfinm : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hp1 : 0 < p - 1 := by linarith
  have hq : 1 < p / (p - 1) := by rw [lt_div_iff₀ hp1]; linarith
  have hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₁ x ∧
      ∀ ξ : Fin n → ℝ, len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x :=
    hstr.mono fun x hx => ⟨hx.2.1, fun ξ => (hx.2.2.2.2 ξ).2⟩
  have hFjm : ∀ j, AEStronglyMeasurable
      (fun x => a x (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
    (RR4_flux_memLp hp ha hc₁ ha₁ hgrow _).1
  -- convergence in measure of the fluxes
  have hTM : TendstoInMeasure (volume.restrict (Ω : Set (Fin n → ℝ)))
      (fun j x => a x (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x))) atTop
      (fun x => a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x))) := by
    rw [exists_seq_tendstoInMeasure_atTop_iff hFjm]
    intro ns hns
    obtain ⟨ψ, hψ, hae⟩ := RR4_grad_ae_subseq hΩ hp ha hc₀ hc₁ ha₀ ha₁ hstr u v g F hgi hM hFc
      hFm hFN hv hlim k hk W hW Z hZ ns hns
    refine ⟨ψ, hψ, ?_⟩
    filter_upwards [hae, ha.2] with x hx hcx
    exact (hcx.tendsto _).comp (((PiLp.continuous_ofLp 2 _).tendsto _).comp hx)
  -- the uniform `L^{p'}` bound and Vitali
  set B : ENNReal := ‖c₁‖ₑ * ENNReal.ofReal C ^ (p - 1) +
    eLpNorm a₁ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) with hB
  have hBt : B ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp1.le ENNReal.ofReal_ne_top), ha₁.eLpNorm_ne_top⟩
  have hb : ∀ j, eLpNorm (fun x => len (a x (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x))))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
      ((B.toNNReal : NNReal) : ENNReal) := fun j => by
    rw [ENNReal.coe_toNNReal hBt]
    exact RR4_flux_eLpNorm_le hp ha hc₁ ha₁ hgrow _ (hC j)
  have hV := (PLaplace.vec_vitali_below_exponent Ω.isOpen.measurableSet.nullMeasurableSet
    (by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top) _ _ hFjm hTM
    (p / (p - 1)) hq B.toNNReal hb 1 le_rfl hq).2.2
  rw [ENNReal.ofReal_one] at hV
  -- the integrals
  have hint : ∀ A : (Fin n → ℝ) → (Fin n → ℝ),
      AEStronglyMeasurable A (volume.restrict (Ω : Set (Fin n → ℝ))) →
      MemLp (fun x => len (A x)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) →
      Integrable (fun x => dot (A x) (Φ x)) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    intro A hAm hA
    have hAi := hA.integrable (by rw [ENNReal.one_le_ofReal]; exact hq.le)
    refine (hAi.const_mul L).mono' (continuous_dot.comp_aestronglyMeasurable
      (hAm.prodMk hΦm)) ?_
    filter_upwards [hΦ] with x hx
    rw [Real.norm_eq_abs]
    calc |dot (A x) (Φ x)| ≤ len (A x) * len (Φ x) := abs_dot_le _ _
      _ ≤ len (A x) * L := mul_le_mul_of_nonneg_left hx (len_nonneg _)
      _ = L * len (A x) := mul_comm _ _
  have hWm := RR4_flux_memLp hp ha hc₁ ha₁ hgrow (W : SobolevSpace Ω p).grad
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim0 : Tendsto (fun j => L * (eLpNorm (fun x =>
      len (a x (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x)) -
        a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))) 1
        (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal) atTop (𝓝 0) := by
    have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hV).const_mul L
    simpa using this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hlim0
  have hZm := RR4_flux_memLp hp ha hc₁ ha₁ hgrow (Z j : SobolevSpace Ω p).grad
  rw [← integral_sub (hint _ hZm.1 hZm.2) (hint _ hWm.1 hWm.2)]
  have hdiffm : AEStronglyMeasurable (fun x =>
      a x (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x)) -
        a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := hZm.1.sub hWm.1
  have hlenm : AEStronglyMeasurable (fun x =>
      len (a x (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x)) -
        a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x))))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    continuous_len.comp_aestronglyMeasurable hdiffm
  have e : (eLpNorm (fun x =>
      len (a x (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x)) -
        a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))) 1
        (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal =
      ∫ x in (Ω : Set (Fin n → ℝ)), len (a x (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x)) -
        a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x))) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hlenm, ← integral_norm_eq_lintegral_eNorm hlenm]
    simp only [norm_len]
  rw [e, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ?_ ?_
  · have hi1 := hZm.2.integrable (by rw [ENNReal.one_le_ofReal]; exact hq.le)
    have hi2 := hWm.2.integrable (by rw [ENNReal.one_le_ofReal]; exact hq.le)
    refine Integrable.const_mul ((hi1.add hi2).mono' hlenm (Eventually.of_forall fun x => ?_)) L
    rw [norm_len, ← norm_toLp_eq_len, Pi.add_apply, ← norm_toLp_eq_len,
      ← norm_toLp_eq_len, WithLp.toLp_sub]
    exact norm_sub_le _ _
  · filter_upwards [hΦ] with x hx
    rw [Real.norm_eq_abs, ← RR4_dot_sub_left]
    calc |dot (a x (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x)) -
          a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x))) (Φ x)|
        ≤ len (a x (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x)) -
          a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x))) * len (Φ x) :=
          abs_dot_le _ _
      _ ≤ _ * L := mul_le_mul_of_nonneg_left hx (len_nonneg _)
      _ = _ := mul_comm _ _

/-- The limit identity (route step 5; DMM, Theorem 3.1 with Remark 3.5): for a smooth test `φ`,
`∫ a(x, D T_k u)·∇φ → ∫ φ dμ` as `k → ∞`. For fixed `k` the left side is the limit of
`∫ a(x, D T_k v j)·∇φ` (`RR4_flux_tendsto`), which differs from `∫ a(x, D v j)·∇φ =
∫ g j φ + ∫ F j·∇φ → ∫ φ dμ` by at most `sup |∇φ| ∫_{|v j| ≥ k} |a(x, D v j)|`, small uniformly
in `j` for large `k` (`RR4_flux_tail`). -/
theorem RR4_limit_mu {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hn : 2 ≤ n) {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpn : p ≤ (n : ℝ))
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {c₀ c₁ : ℝ} {a₀ a₁ : (Fin n → ℝ) → ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (ha₀ : Integrable a₀ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (ha₁ : MemLp a₁ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hstr : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₀ x ∧ 0 ≤ a₁ x ∧ a x 0 = 0 ∧
        (∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (a x ξ - a x η) (ξ - η)) ∧
        ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ ∧
          len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x)
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (u : (Fin n → ℝ) → EReal) (v : ℕ → zeroTraceSubspace Ω p)
    (g : ℕ → (Fin n → ℝ) → ℝ) (F : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (hgi : ∀ j, Integrable (g j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {M : ℝ} (hM : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), |g j x| ≤ M)
    (hFc : ∀ j, Continuous (F j))
    (hFm : ∀ j, MemLp (fun x => len (F j x)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1)) ≤ 1)
    (hFN : Tendsto (fun j => (∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1))) ^
      (1 / (p / (p - 1)))) atTop (𝓝 0))
    (hv : ∀ j, ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => g j x * (z : SobolevSpace Ω p).value x)
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (F j x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), g j x * (z : SobolevSpace Ω p).value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (F j x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
    (hg : ∀ ψ : C₀(↥(Problem.dirichlet.carrier Ω), ℝ),
      Tendsto (fun j => ∫ y, g j y * ψ y ∂(Measure.comap Subtype.val volume)) atTop
        (𝓝 (∫ᵛ y, ψ y ∂<•μ)))
    (hlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (((v j : SobolevSpace Ω p).value x : ℝ) : EReal)) atTop (𝓝 (u x)))
    (φ : (Fin n → ℝ) → ℝ) (hφ : Problem.dirichlet.IsSmoothTest Ω φ) :
    ∀ ε > 0, ∃ K : ℝ, ∀ k : ℝ, 0 < k → K ≤ k → ∀ W : zeroTraceSubspace Ω p,
      (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        (((W : SobolevSpace Ω p).value x : ℝ) : EReal) =
          max (-((k : ℝ) : EReal)) (min ((k : ℝ) : EReal) (u x))) →
      |(∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) - ∫ᵛ y, φ y ∂<•μ| ≤ ε := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₁ x ∧
      ∀ ξ : Fin n → ℝ, len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x :=
    hstr.mono fun x hx => ⟨hx.2.1, fun ξ => (hx.2.2.2.2 ξ).2⟩
  have hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₀ x ∧
      ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ :=
    hstr.mono fun x hx => ⟨hx.1, fun ξ => (hx.2.2.2.2 ξ).1⟩
  obtain ⟨E, hen⟩ := RR4_energy_lin hp hc₀ ha₀ hcoer v g F hgi hM hFm hv
  -- the bound of the gradient of `φ`
  obtain ⟨L, hL⟩ := (continuous_smoothGradient hφ.1).norm.bddAbove_range_of_hasCompactSupport
    (hasCompactSupport_smoothGradient hφ.2.1).norm
  have hLφ : ∀ x, len (fun i => fderiv ℝ φ x (Pi.single i 1)) ≤ L := fun x => by
    rw [← ofLp_smoothGradient, ← norm_ofLp_eq_len]
    exact hL ⟨x, rfl⟩
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL ⟨0, rfl⟩)
  have hΦm : AEStronglyMeasurable (fun x i => fderiv ℝ φ x (Pi.single i 1))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (continuous_pi fun _ => (hφ.1.continuous_fderiv (by simp)).clm_apply
      continuous_const).aestronglyMeasurable
  -- the test element of `φ`
  obtain ⟨zt, hzv, hzg⟩ := exists_sobolev_of_smooth_compactSupport (Ω := Ω) (r := p) hφ.1 hφ.2.1
  let zφ : zeroTraceSubspace Ω p := ⟨zt, Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨φ, hφ.1, hφ.2.1, hφ.2.2, hzv, hzg⟩)⟩
  -- the equation tested with `φ`: `∫ a(x, D v j)·∇φ → ∫ φ dμ`
  have hdot : ∀ A : (Fin n → ℝ) → (Fin n → ℝ), (fun x => dot (A x)
      (WithLp.ofLp ((zφ : SobolevSpace Ω p).grad x))) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => dot (A x) (fun i => fderiv ℝ φ x (Pi.single i 1)) := fun A => by
    filter_upwards [hzg] with x hx
    rw [show (zφ : SobolevSpace Ω p) = zt from rfl, hx]
  have hgφ : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), g j x * φ x) atTop
      (𝓝 (∫ᵛ y, φ y ∂<•μ)) := by
    refine (hg (RR4_testC0 φ hφ)).congr fun j => ?_
    exact integral_subtype_comap (μ := volume) Ω.isOpen.measurableSet fun x => g j x * φ x
  have hFφ : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      dot (F j x) (fun i => fderiv ℝ φ x (Pi.single i 1))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ?_) ((hFN.mul_const ‖(zφ : SobolevSpace Ω p).grad‖).trans
      (by rw [zero_mul]))
    rw [← integral_congr_ae (hdot (F j)), Real.norm_eq_abs]
    exact (RR4_holder hp (hFc j).aestronglyMeasurable (hFm j).1 _).2
  have hvφ : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
        (fun i => fderiv ℝ φ x (Pi.single i 1))) atTop (𝓝 (∫ᵛ y, φ y ∂<•μ)) := by
    have h := hgφ.add hFφ
    rw [add_zero] at h
    refine h.congr fun j => ?_
    obtain ⟨-, -, -, heq⟩ := hv j zφ
    calc (∫ x in (Ω : Set (Fin n → ℝ)), g j x * φ x) + ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (F j x) (fun i => fderiv ℝ φ x (Pi.single i 1))
        = (∫ x in (Ω : Set (Fin n → ℝ)), g j x * (zφ : SobolevSpace Ω p).value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (F j x) (WithLp.ofLp ((zφ : SobolevSpace Ω p).grad x)) := by
          congr 1
          · refine integral_congr_ae ?_
            filter_upwards [hzv] with x hx
            rw [show (zφ : SobolevSpace Ω p) = zt from rfl, hx]
          · exact (integral_congr_ae (hdot (F j))).symm
      _ = ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((zφ : SobolevSpace Ω p).grad x)) := heq.symm
      _ = _ := integral_congr_ae (hdot fun x => a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
  -- the tail
  intro ε hε
  obtain ⟨K, hK1, hK⟩ := RR4_flux_tail hΩ hn hp hpn hc₁ ha₁ hgrow v hen (ε / (L + 1))
    (by positivity)
  refine ⟨K, fun k hk hKk W hW => ?_⟩
  choose z hz using fun j => (exists_truncation k hk (v j : SobolevSpace Ω p)).exists
  let Z : ℕ → zeroTraceSubspace Ω p := fun j => ⟨z j, RR4_truncW_mem_zero k hk (v j).2 (hz j)⟩
  obtain ⟨T', -, C, hC⟩ := RR4_trunc_limit hΩ hp a hc₀ ha₀ hcoer u v g F hgi hM hFm hv hlim k hk
  have hCg : ∀ j, ‖(Z j : SobolevSpace Ω p).grad‖ ≤ C := fun j =>
    (WithLp.norm_snd_le _ ((Z j : SobolevSpace Ω p) : WithLp (ENNReal.ofReal p)
      (Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
          (volume.restrict (Ω : Set (Fin n → ℝ)))))).trans ((hC Z hz).1 j)
  have hflux := RR4_flux_tendsto hΩ hp ha hc₀ hc₁ ha₀ ha₁ hstr u v g F hgi hM hFc hFm hFN hv hlim
    k hk W hW Z hz hCg _ hΦm (Eventually.of_forall hLφ)
  -- `|∫ a(D T_k v j)·∇φ - ∫ a(D v j)·∇φ| ≤ L ε / (L + 1)`
  have hdiff : ∀ j, |(∫ x in (Ω : Set (Fin n → ℝ)),
      dot (a x (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x)))
        (fun i => fderiv ℝ φ x (Pi.single i 1))) - ∫ x in (Ω : Set (Fin n → ℝ)),
      dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
        (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤ L * (ε / (L + 1)) := by
    intro j
    have hZm := RR4_flux_memLp hp ha hc₁ ha₁ hgrow (Z j : SobolevSpace Ω p).grad
    have hvm := RR4_flux_memLp hp ha hc₁ ha₁ hgrow (v j : SobolevSpace Ω p).grad
    have hS : NullMeasurableSet {x | k ≤ |(v j : SobolevSpace Ω p).value x|}
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      nullMeasurableSet_le aemeasurable_const (continuous_abs.measurable.comp_aemeasurable
        (Lp.aestronglyMeasurable _).aemeasurable)
    rw [← integral_sub (RR4_integrable_dot_bdd hΩ hp hZm.1 hZm.2 hΦm
      (Eventually.of_forall hLφ)) (RR4_integrable_dot_bdd hΩ hp hvm.1 hvm.2 hΦm
        (Eventually.of_forall hLφ)), ← Real.norm_eq_abs]
    refine (norm_integral_le_lintegral_norm _).trans ?_
    have hpt : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        ENNReal.ofReal ‖dot (a x (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1)) -
          dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1))‖ ≤
        {x | k ≤ |(v j : SobolevSpace Ω p).value x|}.indicator (fun x => ENNReal.ofReal L *
          ENNReal.ofReal (len (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x))))) x := by
      filter_upwards [(hz j).2, hstr] with x hx hsx
      by_cases hxk : |(v j : SobolevSpace Ω p).value x| < k
      · have hZx : (Z j : SobolevSpace Ω p).grad x = (v j : SobolevSpace Ω p).grad x := by
          rw [show (Z j : SobolevSpace Ω p) = z j from rfl, hx]
          simp [hxk]
        rw [hZx, sub_self, norm_zero, ENNReal.ofReal_zero]
        exact zero_le
      · have hZx : (Z j : SobolevSpace Ω p).grad x = 0 := by
          rw [show (Z j : SobolevSpace Ω p) = z j from rfl, hx]
          simp [hxk]
        rw [Set.indicator_of_mem (show x ∈ {x | k ≤ |(v j : SobolevSpace Ω p).value x|} from
          not_lt.1 hxk), hZx, WithLp.ofLp_zero, hsx.2.2.1, RR4_dot_zero_left, zero_sub,
          norm_neg, ← ENNReal.ofReal_mul hL0, Real.norm_eq_abs]
        refine ENNReal.ofReal_le_ofReal ((abs_dot_le _ _).trans ?_)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hLφ x) (len_nonneg _)
    have hbd := (lintegral_mono_ae hpt).trans (le_of_eq (lintegral_indicator₀ hS _))
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hbd
    have hbd2 := hbd.trans (mul_le_mul' le_rfl (hK k hKk j))
    rw [← ENNReal.ofReal_mul hL0] at hbd2
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbd2
  have hlimD := hflux.sub hvφ
  have hfin : L * (ε / (L + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  exact (le_of_tendsto ((continuous_abs.tendsto _).comp hlimD)
    (Eventually.of_forall fun j => hdiff j)).trans hfin

end PLaplace.Testing
