/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.Weak.ZeroExtension
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Continuity
public import LeanPool.SolaUnique.Frozen.Measure.ProblemIsSmoothTest
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import LeanPool.SolaUnique.Library.Common.Sobolev.Convergence
public import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation
public import LeanPool.SolaUnique.Library.Common.WeakGradient

/-!
# Bounded smooth approximation in the zero-trace space

`exists_bounded_smooth_approx`: on a bounded open `Ω ⊆ ℝⁿ`, every `v ∈ W^{1,p}_0(Ω)` with
`|v| ≤ A` a.e. on `Ω` is the graph-norm limit of the classes of smooth tests `φ_k ∈ C^∞_c(Ω)` with
`|φ_k| ≤ A` everywhere. The argument uses neither the boundedness of `Ω` nor `p > 1`.

The proof composes smooth tests with smooth clips. For `A = 0`,
`v = 0`: a graph element is determined by its value (`Y1_eq_of_value_eq`, uniqueness of weak
gradients `weakGradient_ae_eq`). For `A > 0`:

1. `v` is the limit of elements `u_k` of the span of the smooth generators, and each `u_k` is the
   class of one smooth test `ψ_k` (`Y1_exists_smooth_of_mem_span`).
2. With `T` the continuous truncation at height `A` (`continuous_truncW`), `T u_k → T v = v`;
   `T v = v` because `T v` and `v` have the same value (`Y1_eq_of_value_eq`).
3. Instead of mollifying the clipped functions, `ψ_k` is composed with smooth clips
   `S_j(t) = ∫₀ᵗ b_j` (`Y1_clip`), where `b_j` is a smooth bump on `ℝ` equal to `1` on
   `[-A + A/(j+2), A - A/(j+2)]` and supported in `(-A, A)` (`Y1_bump`). Then `S_j ∘ ψ_k` is a
   smooth test with `|S_j ∘ ψ_k| ≤ A` everywhere, `S_j → T_A` uniformly, and `S_j' = b_j` tends
   to `1_{(-A, A)}` at every point, including `±A`. Dominated convergence gives
   `[S_j ∘ ψ_k] → T u_k` in the graph as `j → ∞` (`Y1_tendsto_clip`).
4. A diagonal choice `j = J k` with graph error `< 1/(k+1)` concludes.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace PLaplace

section Y1Helpers

variable {n : ℕ}

/-! ### Truncation -/

/-- `T_k t = t` when `|t| ≤ k`. -/
theorem Y1_trunc_eq_self (k : ℝ) (hk : 0 < k) {t : ℝ} (h : |t| ≤ k) : trunc k hk t = t := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold trunc
  rw [min_eq_left h2, max_eq_right h1]

/-! ### The graph -/

/-- An `Lᵖ(Ω)` function, `p ≥ 1`, is locally integrable on `Ω`. -/
theorem Y1_locallyIntegrableOn {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {f : (Fin n → ℝ) → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    LocallyIntegrableOn f (Ω : Set (Fin n → ℝ)) volume := by
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal Fact.out
  exact locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable hp)

/-- A graph element is determined by its value: two weak gradients of the same function agree. -/
theorem Y1_eq_of_value_eq {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {z z' : SobolevSpace Ω p} (h : z.value = z'.value) : z = z' := by
  have hG : ∀ w : SobolevSpace Ω p, ∀ i : Fin n,
      LocallyIntegrableOn (fun x => w.grad x i) (Ω : Set (Fin n → ℝ)) volume := by
    intro w i
    have h := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp_memLp'
      (Lp.memLp w.grad)
    exact Y1_locallyIntegrableOn h
  have hae := weakGradient_ae_eq (G := fun x i => z.grad x i) (H := fun x i => z'.grad x i)
    (hG z) (hG z') (fun i φ hφ hc hs => by
      have h1 : ∫ x in (Ω : Set (Fin n → ℝ)), z'.value x * fderiv ℝ φ x (Pi.single i 1) =
          -∫ x in (Ω : Set (Fin n → ℝ)), z.grad x i * φ x := by
        rw [← h]
        exact (z.2 i φ hφ hc hs).2.2
      have h2 : ∫ x in (Ω : Set (Fin n → ℝ)), z'.value x * fderiv ℝ φ x (Pi.single i 1) =
          -∫ x in (Ω : Set (Fin n → ℝ)), z'.grad x i * φ x :=
        (z'.2 i φ hφ hc hs).2.2
      exact neg_inj.1 (h1.symm.trans h2))
  have hg : z.grad = z'.grad := by
    refine Lp.ext ?_
    filter_upwards [hae] with x hx
    ext i
    exact congrFun hx i
  apply Subtype.ext
  apply WithLp.ofLp_injective
  exact Prod.ext h hg

theorem Y1_value_zero {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)] :
    (0 : SobolevSpace Ω p).value = 0 := rfl

theorem Y1_grad_zero {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)] :
    (0 : SobolevSpace Ω p).grad = 0 := rfl

theorem Y1_value_add {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (w w' : SobolevSpace Ω p) : (w + w').value = w.value + w'.value := rfl

theorem Y1_grad_add {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (w w' : SobolevSpace Ω p) : (w + w').grad = w.grad + w'.grad := rfl

theorem Y1_value_smul {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (c : ℝ) (w : SobolevSpace Ω p) : (c • w).value = c • w.value := rfl

theorem Y1_grad_smul {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (c : ℝ) (w : SobolevSpace Ω p) : (c • w).grad = c • w.grad := rfl

/-! ### Classes of smooth tests -/

/-- The classical gradient of `φ` as a vector of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def Y1_grad (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => fderiv ℝ φ x (Pi.single i 1)

theorem Y1_continuous_grad {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (Y1_grad φ) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const)

theorem Y1_hasCompactSupport_grad {φ : (Fin n → ℝ) → ℝ} (hc : HasCompactSupport φ) :
    HasCompactSupport (Y1_grad φ) :=
  (hc.fderiv (𝕜 := ℝ)).comp_left
    (g := fun L : (Fin n → ℝ) →L[ℝ] ℝ =>
      (WithLp.toLp 2 fun i => L (Pi.single i 1) : EuclideanSpace ℝ (Fin n)))
    (by ext i; simp)

/-- The class in `W^{1,p}_0(Ω)` of a smooth test `φ ∈ C^∞_c(Ω)`. -/
theorem Y1_exists_class {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (Ω : Set (Fin n → ℝ))) :
    ∃ w : zeroTraceSubspace Ω p,
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ ∧
      (fun x => WithLp.ofLp ((w : SobolevSpace Ω p).grad x))
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x i => fderiv ℝ φ x (Pi.single i 1) := by
  have hv : MemLp φ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hφ.continuous.memLp_of_hasCompactSupport hc
  have hg : MemLp (Y1_grad φ) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (Y1_continuous_grad hφ).memLp_of_hasCompactSupport (Y1_hasCompactSupport_grad hc)
  have hmem : HasWeakGradient Ω (⇑(hv.toLp φ)) (fun x i => (hg.toLp (Y1_grad φ)) x i) := by
    refine PLaplace.hasWeakGradient_congr_ae (PLaplace.hasWeakGradient_of_contDiff hφ)
        hv.coeFn_toLp.symm ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    funext i
    rw [hx]
    rfl
  let z : SobolevSpace Ω p := ⟨WithLp.toLp _ (hv.toLp φ, hg.toLp (Y1_grad φ)), hmem⟩
  have hzv : z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ := hv.coeFn_toLp
  have hzg : (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x i => fderiv ℝ φ x (Pi.single i 1) := by
    filter_upwards [hg.coeFn_toLp] with x hx
    change WithLp.ofLp ((hg.toLp (Y1_grad φ)) x) = _
    rw [hx]
    rfl
  have hz : z ∈ zeroTraceSubspace Ω p :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, hφ, hc, hs, hzv, hzg⟩)
  exact ⟨⟨z, hz⟩, hzv, hzg⟩

/-- Every element of the span of the smooth generators is the class of one smooth test. -/
theorem Y1_exists_smooth_of_mem_span {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {w : SobolevSpace Ω p}
    (hw : w ∈ Submodule.span ℝ {w : SobolevSpace Ω p | ∃ φ : (Fin n → ℝ) → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) ∧
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ φ x (Pi.single i 1)}) :
    ∃ φ : (Fin n → ℝ) → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) ∧
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ φ x (Pi.single i 1) := by
  induction hw using Submodule.span_induction with
  | mem w h => exact h
  | zero =>
    refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, ?_, ?_⟩
    · rw [Y1_value_zero]
      exact Lp.coeFn_zero ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ)))
    · filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ)))] with x hx
      rw [Y1_grad_zero, hx]
      funext i
      simp
  | add w w' _ _ hw hw' =>
    obtain ⟨φ, hφ, hc, hs, hv, hg⟩ := hw
    obtain ⟨φ', hφ', hc', hs', hv', hg'⟩ := hw'
    refine ⟨φ + φ', hφ.add hφ', hc.add hc', (tsupport_add φ φ').trans (Set.union_subset hs hs'),
      ?_, ?_⟩
    · filter_upwards [hv, hv', Lp.coeFn_add w.value w'.value] with x h1 h2 h3
      rw [Y1_value_add, h3, Pi.add_apply, h1, h2, Pi.add_apply]
    · filter_upwards [hg, hg', Lp.coeFn_add w.grad w'.grad] with x h1 h2 h3
      rw [Y1_grad_add, h3, Pi.add_apply, WithLp.ofLp_add, h1, h2]
      funext i
      rw [fderiv_add (hφ.differentiable (by simp) x) (hφ'.differentiable (by simp) x)]
      rfl
  | smul c w _ hw =>
    obtain ⟨φ, hφ, hc, hs, hv, hg⟩ := hw
    refine ⟨fun y => c * φ y, contDiff_const.mul hφ, hc.mul_left (f := fun _ => c),
      tsupport_mul_subset_right.trans hs, ?_, ?_⟩
    · filter_upwards [hv, Lp.coeFn_smul c w.value] with x h1 h2
      rw [Y1_value_smul, h2, Pi.smul_apply, h1, smul_eq_mul]
    · filter_upwards [hg, Lp.coeFn_smul c w.grad] with x h1 h2
      rw [Y1_grad_smul, h2, Pi.smul_apply, WithLp.ofLp_smul, h1]
      funext i
      rw [fderiv_const_mul (hφ.differentiable (by simp) x)]
      rfl

/-! ### Smooth clips -/

/-- A smooth bump on `ℝ`, equal to `1` on `[-(A - A/(j+2)), A - A/(j+2)]`, supported in
`(-A, A)`, with values in `[0, 1]`. -/
noncomputable def Y1_bump (A : ℝ) (hA : 0 < A) (j : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := A - A / ((j : ℝ) + 2)
  rOut := A
  rIn_pos := by
    have : A / ((j : ℝ) + 2) < A := div_lt_self hA (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
    linarith
  rIn_lt_rOut := sub_lt_self A (by positivity)

/-- The smooth clip `S_j(t) = ∫₀ᵗ b_j`. -/
noncomputable def Y1_clip (A : ℝ) (hA : 0 < A) (j : ℕ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Y1_bump A hA j s

theorem Y1_hasDerivAt_clip (A : ℝ) (hA : 0 < A) (j : ℕ) (t : ℝ) :
    HasDerivAt (Y1_clip A hA j) (Y1_bump A hA j t) t :=
  ((Y1_bump A hA j).continuous.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem Y1_contDiff_clip (A : ℝ) (hA : 0 < A) (j : ℕ) : ContDiff ℝ ∞ (Y1_clip A hA j) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (Y1_hasDerivAt_clip A hA j t).differentiableAt, ?_⟩
  have : deriv (Y1_clip A hA j) = Y1_bump A hA j :=
    funext fun t => (Y1_hasDerivAt_clip A hA j t).deriv
  rw [this]
  exact (Y1_bump A hA j).contDiff

theorem Y1_clip_zero (A : ℝ) (hA : 0 < A) (j : ℕ) : Y1_clip A hA j 0 = 0 :=
  intervalIntegral.integral_same

/-- The clip is `1`-Lipschitz. -/
theorem Y1_abs_clip_sub_le (A : ℝ) (hA : 0 < A) (j : ℕ) (s t : ℝ) :
    |Y1_clip A hA j t - Y1_clip A hA j s| ≤ |t - s| := by
  have hI : ∀ a b : ℝ, IntervalIntegrable (Y1_bump A hA j) volume a b := fun a b =>
    (Y1_bump A hA j).continuous.intervalIntegrable a b
  have h := intervalIntegral.integral_interval_sub_left (hI 0 t) (hI 0 s)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := 1)
    (f := Y1_bump A hA j) (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Y1_bump A hA j).nonneg]
      exact (Y1_bump A hA j).le_one)
  rw [Real.norm_eq_abs, one_mul] at hb
  unfold Y1_clip
  rw [h]
  exact hb

theorem Y1_abs_clip_le_abs (A : ℝ) (hA : 0 < A) (j : ℕ) (t : ℝ) :
    |Y1_clip A hA j t| ≤ |t| := by
  simpa [Y1_clip_zero] using Y1_abs_clip_sub_le A hA j 0 t

/-- The clip is the identity on `[-(A - A/(j+2)), A - A/(j+2)]`. -/
theorem Y1_clip_eq_self (A : ℝ) (hA : 0 < A) (j : ℕ) {t : ℝ}
    (ht : |t| ≤ A - A / ((j : ℝ) + 2)) : Y1_clip A hA j t = t := by
  have h1 : Set.EqOn (Y1_bump A hA j) (fun _ => (1 : ℝ)) (Set.uIcc 0 t) := by
    intro s hs
    refine (Y1_bump A hA j).one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    refine le_trans ?_ ht
    rcases Set.mem_uIcc.1 hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
    · exact abs_le.2 ⟨by linarith [abs_nonneg t], by linarith [le_abs_self t]⟩
    · exact abs_le.2 ⟨by linarith [neg_abs_le t], by linarith [abs_nonneg t]⟩
  unfold Y1_clip
  rw [intervalIntegral.integral_congr h1]
  simp

/-- The clip is constant across any interval avoiding `(-A, A)`. -/
theorem Y1_clip_eq_of_le_abs (A : ℝ) (hA : 0 < A) (j : ℕ) {c t : ℝ}
    (h : ∀ s ∈ Set.uIcc c t, A ≤ |s|) : Y1_clip A hA j t = Y1_clip A hA j c := by
  have hI : ∀ a b : ℝ, IntervalIntegrable (Y1_bump A hA j) volume a b := fun a b =>
    (Y1_bump A hA j).continuous.intervalIntegrable a b
  have h1 := intervalIntegral.integral_interval_sub_left (hI 0 t) (hI 0 c)
  have h2 : ∫ s in c..t, Y1_bump A hA j s = 0 := by
    have h0 : Set.EqOn (Y1_bump A hA j) (fun _ => (0 : ℝ)) (Set.uIcc c t) := by
      intro s hs
      refine (Y1_bump A hA j).zero_of_le_dist ?_
      rw [Real.dist_eq, sub_zero]
      exact h s hs
    rw [intervalIntegral.integral_congr h0]
    simp
  unfold Y1_clip
  linarith

/-- The clip factors through the truncation: `S_j = S_j ∘ T_A`. -/
theorem Y1_clip_trunc (A : ℝ) (hA : 0 < A) (j : ℕ) (t : ℝ) :
    Y1_clip A hA j t = Y1_clip A hA j (trunc A hA t) := by
  rcases le_or_gt t (-A) with h | h
  · have hT : trunc A hA t = -A := by
      unfold trunc
      rw [min_eq_left (by linarith), max_eq_left h]
    rw [hT]
    refine Y1_clip_eq_of_le_abs A hA j fun s hs => ?_
    rcases Set.mem_uIcc.1 hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
    · linarith [neg_le_abs s]
    · linarith [neg_le_abs s]
  · rcases le_or_gt A t with h' | h'
    · have hT : trunc A hA t = A := by
        unfold trunc
        rw [min_eq_right h', max_eq_right (by linarith)]
      rw [hT]
      refine Y1_clip_eq_of_le_abs A hA j fun s hs => ?_
      rcases Set.mem_uIcc.1 hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
      · linarith [le_abs_self s]
      · linarith [le_abs_self s]
    · rw [Y1_trunc_eq_self A hA (abs_le.2 ⟨h.le, h'.le⟩)]

theorem Y1_abs_clip_le (A : ℝ) (hA : 0 < A) (j : ℕ) (t : ℝ) : |Y1_clip A hA j t| ≤ A := by
  rw [Y1_clip_trunc]
  exact (Y1_abs_clip_le_abs A hA j _).trans (abs_trunc_le_height A hA t)

/-- On `[-A, A]` the clip is within `2A/(j+2)` of the identity. -/
theorem Y1_abs_clip_sub_self (A : ℝ) (hA : 0 < A) (j : ℕ) {c : ℝ} (hc : |c| ≤ A) :
    |Y1_clip A hA j c - c| ≤ 2 * (A / ((j : ℝ) + 2)) := by
  have hε : 0 ≤ A / ((j : ℝ) + 2) := by positivity
  have hr : 0 < A - A / ((j : ℝ) + 2) := (Y1_bump A hA j).rIn_pos
  obtain ⟨hc1, hc2⟩ := abs_le.1 hc
  rcases le_or_gt |c| (A - A / ((j : ℝ) + 2)) with h | h
  · rw [Y1_clip_eq_self A hA j h, sub_self, abs_zero]
    positivity
  · rcases le_or_gt 0 c with hc0 | hc0
    · have hcr : A - A / ((j : ℝ) + 2) < c := by rwa [abs_of_nonneg hc0] at h
      have hd : Y1_clip A hA j (A - A / ((j : ℝ) + 2)) = A - A / ((j : ℝ) + 2) :=
        Y1_clip_eq_self A hA j (by rw [abs_of_pos hr])
      have h1 := Y1_abs_clip_sub_le A hA j (A - A / ((j : ℝ) + 2)) c
      rw [hd, abs_of_pos (by linarith : 0 < c - (A - A / ((j : ℝ) + 2)))] at h1
      obtain ⟨h2, h3⟩ := abs_le.1 h1
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have hcr : c < -(A - A / ((j : ℝ) + 2)) := by
        rw [abs_of_neg hc0] at h
        linarith
      have hd : Y1_clip A hA j (-(A - A / ((j : ℝ) + 2))) = -(A - A / ((j : ℝ) + 2)) :=
        Y1_clip_eq_self A hA j (by rw [abs_neg, abs_of_pos hr])
      have h1 := Y1_abs_clip_sub_le A hA j (-(A - A / ((j : ℝ) + 2))) c
      rw [hd, abs_of_neg (by linarith : c - -(A - A / ((j : ℝ) + 2)) < 0)] at h1
      obtain ⟨h2, h3⟩ := abs_le.1 h1
      exact abs_le.2 ⟨by linarith, by linarith⟩

theorem Y1_tendsto_eps (A : ℝ) : Tendsto (fun j : ℕ => A / ((j : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- `S_j(t) → T_A(t)` for every `t`. -/
theorem Y1_tendsto_clip_apply (A : ℝ) (hA : 0 < A) (t : ℝ) :
    Tendsto (fun j => Y1_clip A hA j t) atTop (𝓝 (trunc A hA t)) := by
  have hc : |trunc A hA t| ≤ A := abs_trunc_le_height A hA t
  have h0 : Tendsto (fun j : ℕ => 2 * (A / ((j : ℝ) + 2))) atTop (𝓝 0) := by
    simpa using (Y1_tendsto_eps A).const_mul 2
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j =>
      ?_) h0)
  rw [Real.norm_eq_abs, Y1_clip_trunc]
  exact Y1_abs_clip_sub_self A hA j hc

/-- `S_j'(t) = b_j(t) → 1_{(-A, A)}(t)` for every `t`, including `t = ±A`. -/
theorem Y1_tendsto_bump (A : ℝ) (hA : 0 < A) (t : ℝ) :
    Tendsto (fun j => Y1_bump A hA j t) atTop (𝓝 (if |t| < A then 1 else 0)) := by
  split_ifs with h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(Y1_tendsto_eps A).eventually (gt_mem_nhds (sub_pos.2 h))] with j hj
    refine ((Y1_bump A hA j).one_of_mem_closedBall ?_).symm
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    change |t| ≤ A - A / ((j : ℝ) + 2)
    linarith
  · refine tendsto_const_nhds.congr fun j => ?_
    refine ((Y1_bump A hA j).zero_of_le_dist ?_).symm
    rw [Real.dist_eq, sub_zero]
    exact not_lt.1 h

theorem Y1_grad_clip (A : ℝ) (hA : 0 < A) (j : ℕ) {ψ : (Fin n → ℝ) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (x : Fin n → ℝ) :
    Y1_grad (fun y => Y1_clip A hA j (ψ y)) x = Y1_bump A hA j (ψ x) • Y1_grad ψ x := by
  have h := ((Y1_hasDerivAt_clip A hA j (ψ x)).comp_hasFDerivAt x
    ((hψ.differentiable (by simp) x).hasFDerivAt)).fderiv
  have h' : fderiv ℝ (fun y => Y1_clip A hA j (ψ y)) x =
      Y1_bump A hA j (ψ x) • fderiv ℝ ψ x := h
  ext i
  simp [Y1_grad, h']

/-! ### Convergence of the clipped classes -/

/-- For the class `u` of a smooth test `ψ`, the classes of the clipped tests `S_j ∘ ψ` converge
in the graph to the truncation `T_A u`. -/
theorem Y1_tendsto_clip {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (A : ℝ) (hA : 0 < A) {T : SobolevSpace Ω p → SobolevSpace Ω p}
    (hT : ∀ w, IsTruncationOf A hA w (T w)) {u : SobolevSpace Ω p} {ψ : (Fin n → ℝ) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hv : u.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] ψ)
    (hg : (fun x => WithLp.ofLp (u.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x i => fderiv ℝ ψ x (Pi.single i 1))
    {z : ℕ → SobolevSpace Ω p}
    (hzv : ∀ j, (z j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => Y1_clip A hA j (ψ x))
    (hzg : ∀ j, (fun x => WithLp.ofLp ((z j).grad x))
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ (fun y => Y1_clip A hA j (ψ y)) x (Pi.single i 1)) :
    Tendsto z atTop (𝓝 (T u)) := by
  refine tendsto_of_sobolev_components ?_ ?_
  · have hH : MemLp (fun x => |ψ x|) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (continuous_abs.comp hψ.continuous).memLp_of_hasCompactSupport
        (hψc.comp_left (g := fun t : ℝ => |t|) abs_zero)
    refine tendsto_Lp_of_dominated _ _ (hH.toLp _) ?_ ?_
    · filter_upwards [ae_all_iff.2 hzv, hH.coeFn_toLp, (hT u).1, hv] with x hz hHx hTx hvx
      refine ⟨fun j => ?_, ?_⟩
      · rw [hz j, hHx, Real.norm_eq_abs]
        exact Y1_abs_clip_le_abs A hA j _
      · rw [hTx, hHx, Real.norm_eq_abs, hvx]
        exact abs_trunc_le A hA _
    · filter_upwards [ae_all_iff.2 hzv, (hT u).1, hv] with x hz hTx hvx
      rw [hTx, hvx]
      exact (Y1_tendsto_clip_apply A hA (ψ x)).congr fun j => (hz j).symm
  · have hH : MemLp (fun x => ‖Y1_grad ψ x‖) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (Y1_continuous_grad hψ).norm.memLp_of_hasCompactSupport
        (Y1_hasCompactSupport_grad hψc).norm
    have hgx : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), u.grad x = Y1_grad ψ x := by
      filter_upwards [hg] with x hx
      have e : u.grad x = WithLp.toLp 2 (WithLp.ofLp (u.grad x)) := rfl
      rw [e, hx]
      rfl
    have hzx : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ j,
        (z j).grad x = Y1_bump A hA j (ψ x) • Y1_grad ψ x := by
      filter_upwards [ae_all_iff.2 hzg] with x hx j
      have e : (z j).grad x = WithLp.toLp 2 (WithLp.ofLp ((z j).grad x)) := rfl
      rw [e, hx j, ← Y1_grad_clip A hA j hψ x]
      rfl
    refine tendsto_Lp_of_dominated _ _ (hH.toLp _) ?_ ?_
    · filter_upwards [hzx, hH.coeFn_toLp, (hT u).2, hv, hgx] with x hz hHx hTx hvx hgx
      refine ⟨fun j => ?_, ?_⟩
      · rw [hz j, hHx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Y1_bump A hA j).nonneg]
        exact mul_le_of_le_one_left (norm_nonneg _) (Y1_bump A hA j).le_one
      · rw [hTx, hHx, hvx, hgx]
        split_ifs <;> simp
    · filter_upwards [hzx, (hT u).2, hv, hgx] with x hz hTx hvx hgx
      rw [hTx, hvx, hgx]
      have h := (Y1_tendsto_bump A hA (ψ x)).smul_const (Y1_grad ψ x)
      have he : (if |ψ x| < A then (1 : ℝ) else 0) • Y1_grad ψ x =
          if |ψ x| < A then Y1_grad ψ x else 0 := by
        split_ifs <;> simp
      rw [he] at h
      exact h.congr fun j => (hz j).symm

end Y1Helpers

/-- Every `v ∈ W^{1,p}_0(Ω)` with `|v| ≤ A` a.e. on `Ω` is the graph-norm limit of smooth tests
compactly supported in `Ω` with `|φ_k| ≤ A` everywhere. -/
theorem exists_bounded_smooth_approx {n : ℕ} [NeZero n]
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ p)] (v : zeroTraceSubspace Ω p) (A : NNReal)
    (hA : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      |(v : SobolevSpace Ω p).value x| ≤ (A : ℝ)) :
    ∃ (φ : ℕ → (Fin n → ℝ) → ℝ) (w : ℕ → zeroTraceSubspace Ω p),
      (∀ k, Problem.dirichlet.IsSmoothTest Ω (φ k) ∧
        (w k : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ k ∧
        (fun x => WithLp.ofLp ((w k : SobolevSpace Ω p).grad x))
          =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            fun x i => fderiv ℝ (φ k) x (Pi.single i 1)) ∧
      Tendsto w atTop (𝓝 v) ∧ ∀ k x, |φ k x| ≤ (A : ℝ) := by
  -- Neither the boundedness of `Ω` nor `p > 1` is needed by this argument.
  have _hΩb := hΩb
  have _hp := hp
  rcases (NNReal.coe_nonneg A).eq_or_lt with hA0 | hApos
  · -- `A = 0`: then `v = 0`.
    obtain ⟨w0, hw0v, hw0g⟩ := Y1_exists_class (Ω := Ω) (p := p)
      (φ := (0 : (Fin n → ℝ) → ℝ)) contDiff_const HasCompactSupport.zero (by simp)
    have hw0 : w0 = v := by
      apply Subtype.ext
      refine Y1_eq_of_value_eq (Lp.ext ?_)
      filter_upwards [hw0v, hA] with x h1 h2
      rw [h1, ← hA0] at *
      exact (abs_nonpos_iff.1 h2).symm
    refine ⟨fun _ => 0, fun _ => w0, fun _ => ⟨⟨contDiff_const, HasCompactSupport.zero, by simp⟩,
      hw0v, hw0g⟩, ?_, fun _ _ => by simp⟩
    rw [hw0]
    exact tendsto_const_nhds
  · -- `A > 0`.
    obtain ⟨T, hTc, hT⟩ := continuous_truncW (Ω := Ω) (r := p) (A : ℝ) hApos
    have hTv : T (v : SobolevSpace Ω p) = v := by
      refine Y1_eq_of_value_eq (Lp.ext ?_)
      filter_upwards [(hT v).1, hA] with x h1 h2
      rw [h1, Y1_trunc_eq_self (A : ℝ) hApos h2]
    have hcl := v.2
    change (v : SobolevSpace Ω p) ∈ Submodule.topologicalClosure (Submodule.span ℝ _) at hcl
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hcl
    obtain ⟨u, hu, hulim⟩ := mem_closure_iff_seq_limit.1 hcl
    choose ψ hψ using fun k => Y1_exists_smooth_of_mem_span (hu k)
    have hcls : ∀ k j, ∃ w : zeroTraceSubspace Ω p,
        (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => Y1_clip (A : ℝ) hApos j (ψ k x)) ∧
        (fun x => WithLp.ofLp ((w : SobolevSpace Ω p).grad x))
          =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            fun x i => fderiv ℝ (fun y => Y1_clip (A : ℝ) hApos j (ψ k y)) x (Pi.single i 1) :=
      fun k j => Y1_exists_class ((Y1_contDiff_clip _ hApos j).comp (hψ k).1)
        ((hψ k).2.1.comp_left (Y1_clip_zero _ hApos j))
        ((tsupport_comp_subset (Y1_clip_zero _ hApos j) _).trans (hψ k).2.2.1)
    choose c hcv hcg using hcls
    have htend : ∀ k, Tendsto (fun j => (c k j : SobolevSpace Ω p)) atTop (𝓝 (T (u k))) :=
      fun k => Y1_tendsto_clip (A : ℝ) hApos hT (hψ k).1 (hψ k).2.1 (hψ k).2.2.2.1
        (hψ k).2.2.2.2 (hcv k) (hcg k)
    have hJ : ∀ k, ∃ j, dist (c k j : SobolevSpace Ω p) (T (u k)) < 1 / ((k : ℝ) + 1) := by
      intro k
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (htend k) (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨N, hN N le_rfl⟩
    choose J hJ using hJ
    refine ⟨fun k x => Y1_clip (A : ℝ) hApos (J k) (ψ k x), fun k => c k (J k),
      fun k => ⟨⟨(Y1_contDiff_clip _ hApos (J k)).comp (hψ k).1,
        (hψ k).2.1.comp_left (Y1_clip_zero _ hApos (J k)),
        (tsupport_comp_subset (Y1_clip_zero _ hApos (J k)) _).trans (hψ k).2.2.1⟩,
        hcv k (J k), hcg k (J k)⟩, ?_, fun k x => Y1_abs_clip_le _ hApos _ _⟩
    rw [tendsto_subtype_rng, tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun k => dist (T (u k)) (v : SobolevSpace Ω p)) atTop (𝓝 0) := by
      have := (hTc.tendsto _).comp hulim
      rw [hTv] at this
      exact tendsto_iff_dist_tendsto_zero.1 this
    have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add h1
    rw [add_zero] at h2
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h2
    exact (dist_triangle _ (T (u k)) _).trans (add_le_add (hJ k).le le_rfl)

end PLaplace

end
