/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Predicates.Defs
public import LeanPool.SolaUnique.Library.DMOP.Products.Defs
public import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.QE
public import LeanPool.SolaUnique.Library.Capacity.Representative.Unique
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.ZeroTrace
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.Product.BoundedZero
public import LeanPool.SolaUnique.Library.Sobolev.Product.Global
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.BoundedPoincare
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Vague
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
public import LeanPool.SolaUnique.Library.Common.Sobolev.CarrierMeasures
public import LeanPool.SolaUnique.Library.Common.ScalarComposition
public import LeanPool.SolaUnique.Library.Common.Sobolev.SmoothTests
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests

/-!
# Tail solutions satisfy the product formulation

`isProduct_of_isTail`: a tail solution `(u, G, U)` (`IsTail`, DMOP Definition 2.13) for the
capacitary decomposition `(μd, μp, μm)` of `μ` satisfies the product formulation (`IsProduct`,
DMOP Definition 2.25) with the same `u, G, U`. The first two clauses of `IsProduct` are those of
`IsTail`. For an admissible product test `(r, φ, Gφ, h, M, w)` with `w = h(u) φ`:

1. `TruncationRep` gives `v ∈ W^{1,p}_0(Ω)` with value `T_M u` and gradient `1_{|u|<M} G`.
   `v` has a quasi continuous version `vt` on `Ω` (`DF1_exists_quasiContinuous`), and
   `vt = T_M U` quasi everywhere on `Ω` by `TruncationRep`.
2. The tail identity for `v` (tail partners the constants `±M`) gives
   `1_{|u|<M} a(x,G)·G ∈ L¹(Ω)`. The tail identity for `w` (tail partners `h(±M) φ`, quasi
   continuous version `h(vt) φ`, which equals `w` a.e. because `h ∘ T_M = h`) gives the
   integrability of `a(x,G)·Dw` and the identity
   `∫ a(x,G)·Dw = ∫ h(vt) φ dμd + ∫ h(M) φ dμp - ∫ h(-M) φ dμm`.
3. `Dw = h'(u) φ G + h(u) Dφ` a.e.: the chain rule (`lipschitz_comp_jet`) on `v`, the product
   rule (`bounded_mul_jet`) with `φ ∈ W^{1,p}(Ω)` and uniqueness of weak gradients
   (`weakGradient_ae_eq`); `h'(t) = 0` for `|t| ≥ M` (`deriv_eq_zero_of_constOutside`).
4. `h'(u) φ a(x,G)·G = h'(u) φ 1_{|u|<M} a(x,G)·G` is integrable (bounded times integrable), so
   `h(u) a(x,G)·Dφ` is integrable as a difference. The field hypotheses are not needed.
5. `h(vt) φ = h(T_M U) φ` q.e. on `Ω`, hence `|μd|`-a.e. because `μd` is diffuse
   (`ae_of_qe_of_diffuse`); the polar terms are `h(±M) ∫ φ dμ_{p,m}`, and `φ` is bounded and
   continuous on `Ω`, hence integrable against the finite measures `μp, μm`.

Quasi continuous versions (`DF1_exists_quasiContinuous`). No allowed input provides them, so they
are constructed here. `v ∈ W^{1,p}_0(Ω)` is a limit of classes `w_j` of smooth tests `ψ_j ∈
C^∞_c(Ω)`
with `‖w_j - v‖ < 8^{-j}/2`. The differences give `A_j = |ψ_{j+1} - ψ_j| ∈ W^{1,p}(ℝⁿ)` with
`‖A_j‖ ≤ ‖w_{j+1} - w_j‖ ≤ 8^{-j}` (`DF1_abs_elem`). The single test function
`T_m = ∑_{j ≥ m} 2^j A_j` (a convergent series in the complete space `W^{1,p}(ℝⁿ)`) has
`‖T_m‖ ≤ 2^{1-m}` and dominates each `2^j A_j` a.e. `DF1_tsum_dom`, so it is `≥ 1` a.e. on the
open set `G_m = ⋃_{j ≥ m} {|ψ_{j+1} - ψ_j| > 2^{-j}}` and `cap_p(G_m) ≤ 2^{(1-m)p}`. Off `G_m` the
`ψ_j` converge uniformly, so `vt = lim ψ_j` is continuous on `Ω ∖ G_m`; a.e. the increments are
bounded by `T_0 2^{-j}`, so `ψ_j → vt` a.e., while a subsequence of `ψ_j` tends to `v` a.e.
-/

public section

section DF1Helpers

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.DMOP

/-- The truncation `T_M` is the identity on `(-M, M)`. -/
theorem DF1_trunc_of_abs_lt {M : ℝ} (hM : 0 < M) {t : ℝ} (ht : |t| < M) : trunc M hM t = t := by
  unfold trunc
  rw [abs_lt] at ht
  rw [min_eq_left ht.2.le, max_eq_right ht.1.le]

/-- The truncation `T_M` takes values in `[-M, M]`. -/
theorem DF1_abs_trunc_le {M : ℝ} (hM : 0 < M) (t : ℝ) : |trunc M hM t| ≤ M := by
  unfold trunc
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

/-- `x ↦ h (f x) * φ x` is quasi continuous on `S` when `f` is, `h` is continuous and `φ` is
continuous on `S`. -/
theorem DF1_isQuasiContinuousOn_comp_mul {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] {S : Set (Fin n → ℝ)}
    {f φ : (Fin n → ℝ) → ℝ} {h : ℝ → ℝ} (hf : IsQuasiContinuousOn p S f) (hh : Continuous h)
    (hφ : ContinuousOn φ S) : IsQuasiContinuousOn p S (fun x => h (f x) * φ x) := by
  intro ε hε
  obtain ⟨O, hO, hc, hfc⟩ := hf ε hε
  exact ⟨O, hO, hc, (hh.comp_continuousOn hfc).mul (hφ.mono Set.sdiff_subset)⟩

/-- Coordinates of an `Lᵖ(Ω)` field, `p ≥ 1`, on a bounded `Ω` are locally integrable on `Ω`. -/
theorem DF1_locallyIntegrableOn_coord {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} (hp : 1 ≤ p)
    {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : MemLp F (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ)))) (i : Fin n) :
    LocallyIntegrableOn (fun x => F x i) (Ω : Set (Fin n → ℝ)) volume := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hFi : MemLp (fun x => F x i) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hF.of_le ((continuous_apply i).comp_aestronglyMeasurable hF.aestronglyMeasurable)
      (Eventually.of_forall fun x => norm_le_pi_norm (F x) i)
  have hI : Integrable (fun x => F x i) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hFi.integrable (by simpa using ENNReal.ofReal_le_ofReal hp)
  exact IntegrableOn.locallyIntegrableOn hI

/-- Two weak gradients of a.e. equal functions coincide a.e. -/
theorem DF1_grad_ae_eq {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} (hp : 1 ≤ p)
    {f g : (Fin n → ℝ) → ℝ} {F H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : MemSobolev Ω p hp f F) (hH : MemSobolev Ω p hp g H)
    (hfg : f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] g) :
    F =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] H := by
  refine weakGradient_ae_eq (DF1_locallyIntegrableOn_coord hΩ hp hF.2.1)
    (DF1_locallyIntegrableOn_coord hΩ hp hH.2.1) fun i ψ hψ hc hs => ?_
  obtain ⟨-, -, h1⟩ := hF.2.2 i ψ hψ hc hs
  obtain ⟨-, -, h2⟩ := hH.2.2 i ψ hψ hc hs
  have h3 : ∫ x in (Ω : Set (Fin n → ℝ)), f x * fderiv ℝ ψ x (Pi.single i 1) =
      ∫ x in (Ω : Set (Fin n → ℝ)), g x * fderiv ℝ ψ x (Pi.single i 1) :=
    integral_congr_ae (hfg.mono fun x hx => by simp only [hx])
  linarith

/-! ### Classes of smooth tests -/

theorem DF1_value_sub {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (w w' : SobolevSpace Ω p) : (w - w').value = w.value - w'.value := rfl

theorem DF1_grad_sub {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (w w' : SobolevSpace Ω p) : (w - w').grad = w.grad - w'.grad := rfl

/-- The difference of two classes of smooth tests is the class of the difference. -/
theorem DF1_smooth_sub {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {w w' : SobolevSpace Ω p} {φ φ' : (Fin n → ℝ) → ℝ}
    (hw : ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) ∧
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ φ x (Pi.single i 1))
    (hw' : ContDiff ℝ ∞ φ' ∧ HasCompactSupport φ' ∧ tsupport φ' ⊆ (Ω : Set (Fin n → ℝ)) ∧
      w'.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ' ∧
      (fun x => WithLp.ofLp (w'.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ φ' x (Pi.single i 1)) :
    ContDiff ℝ ∞ (fun x => φ x - φ' x) ∧ HasCompactSupport (fun x => φ x - φ' x) ∧
      tsupport (fun x => φ x - φ' x) ⊆ (Ω : Set (Fin n → ℝ)) ∧
      (w - w').value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => φ x - φ' x) ∧
      (fun x => WithLp.ofLp ((w - w').grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ (fun x => φ x - φ' x) x (Pi.single i 1) := by
  obtain ⟨hφ, hc, hs, hv, hg⟩ := hw
  obtain ⟨hφ', hc', hs', hv', hg'⟩ := hw'
  have hsupp : tsupport (fun x => φ x - φ' x) ⊆ tsupport φ ∪ tsupport φ' :=
    closure_minimal ((Function.support_sub φ φ').trans
      (Set.union_subset_union (subset_tsupport φ) (subset_tsupport φ')))
      ((isClosed_tsupport φ).union (isClosed_tsupport φ'))
  refine ⟨hφ.sub hφ', hc.sub hc', hsupp.trans (Set.union_subset hs hs'), ?_, ?_⟩
  · filter_upwards [hv, hv', Lp.coeFn_sub w.value w'.value] with x h1 h2 h3
    rw [DF1_value_sub, h3, Pi.sub_apply, h1, h2]
  · filter_upwards [hg, hg', Lp.coeFn_sub w.grad w'.grad] with x h1 h2 h3
    rw [DF1_grad_sub, h3, Pi.sub_apply, WithLp.ofLp_sub, h1, h2]
    funext i
    rw [fderiv_fun_sub (hφ.differentiable (by simp) x) (hφ'.differentiable (by simp) x)]
    rfl

/-! ### Graph elements, norms and sums -/

/-- The graph norm: `‖w‖ = (‖w.value‖ᵖ + ‖w.grad‖ᵖ)^{1/p}`. -/
theorem DF1_norm_eq {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (w : SobolevSpace D p) : ‖w‖ = (‖w.value‖ ^ p + ‖w.grad‖ ^ p) ^ (1 / p) := by
  have hp : 0 < p := lt_of_lt_of_le one_pos Fact.out
  have h := WithLp.prod_norm_eq_add (p := ENNReal.ofReal p)
    (by rw [ENNReal.toReal_ofReal hp.le]; exact hp) w.1
  rw [ENNReal.toReal_ofReal hp.le] at h
  exact h

/-- The graph norm is monotone in the norms of the two components. -/
theorem DF1_norm_le_of_le {n : ℕ} {D D' : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {w : SobolevSpace D p} {w' : SobolevSpace D' p}
    (hv : ‖w.value‖ ≤ ‖w'.value‖) (hg : ‖w.grad‖ ≤ ‖w'.grad‖) : ‖w‖ ≤ ‖w'‖ := by
  have hp : 0 < p := lt_of_lt_of_le one_pos Fact.out
  rw [DF1_norm_eq, DF1_norm_eq]
  refine Real.rpow_le_rpow (by positivity) (add_le_add ?_ ?_) (by positivity)
  · exact Real.rpow_le_rpow (norm_nonneg _) hv hp.le
  · exact Real.rpow_le_rpow (norm_nonneg _) hg hp.le

/-- The value is bounded by the graph norm. -/
theorem DF1_norm_value_le {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (w : SobolevSpace D p) : ‖w.value‖ ≤ ‖w‖ :=
  WithLp.norm_fst_le _ w.1

/-- Graph convergence gives convergence of the values. -/
theorem DF1_tendsto_value {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {w : ℕ → SobolevSpace D p} {v : SobolevSpace D p}
    (h : Tendsto w atTop (𝓝 v)) : Tendsto (fun j => (w j).value) atTop (𝓝 v.value) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) h
  rw [← DF1_value_sub]
  exact DF1_norm_value_le _

/-- `t ↦ |t|` is `1`-Lipschitz. -/
theorem DF1_lipschitzWith_abs : LipschitzWith 1 (fun t : ℝ => |t|) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_abs_sub_abs_le_abs_sub x y

/-- The absolute value of a class of a smooth test, as an element of `W^{1,p}(ℝⁿ)` with norm at
most that of the class. -/
theorem DF1_abs_elem {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (w : SobolevSpace Ω p) {ψ : (Fin n → ℝ) → ℝ}
    (hw : ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ (Ω : Set (Fin n → ℝ)) ∧
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] ψ ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ ψ x (Pi.single i 1)) :
    ∃ A : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p,
      A.value =ᵐ[volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))]
        (fun x => |ψ x|) ∧ ‖A‖ ≤ ‖w‖ := by
  obtain ⟨hψ, hc, hs, hv, hg⟩ := hw
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  have hμT : volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) =
      volume := by simp
  set Dψ : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => fderiv ℝ ψ x (Pi.single i 1) with hDψ
  have hDc : Continuous Dψ :=
    continuous_pi fun i => (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDs : HasCompactSupport Dψ :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : (Fin n → ℝ) →L[ℝ] ℝ => fun i => L (Pi.single i 1))
      (by ext i; simp)
  have hDsupp : Function.support Dψ ⊆ (Ω : Set (Fin n → ℝ)) := by
    intro x hx
    by_contra hxΩ
    have hx' : x ∉ tsupport (fderiv ℝ ψ) := fun h => hxΩ (hs (tsupport_fderiv_subset ℝ h))
    apply hx
    funext i
    simp [hDψ, image_eq_zero_of_notMem_tsupport hx']
  have hS : MemSobolev ⊤ p hp1 ψ Dψ :=
    ⟨hψ.continuous.memLp_of_hasCompactSupport hc, hDc.memLp_of_hasCompactSupport hDs,
      hasWeakGradient_smooth_compactSupport hψ hc⟩
  have hS2 := lipschitz_comp_jet hp1 hS DF1_lipschitzWith_abs hS.1.abs
  obtain ⟨A, hAv, hAg⟩ := exists_sobolev_of_memSobolev_fact hS2
  refine ⟨A, hAv, DF1_norm_le_of_le (le_of_eq ?_) ?_⟩
  · -- the values have the same norm
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hAv, eLpNorm_congr_ae hv]
    congr 1
    have h1 : eLpNorm ((fun t : ℝ => |t|) ∘ ψ) (ENNReal.ofReal p)
        (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))) =
        eLpNorm ψ (ENNReal.ofReal p) volume := by
      rw [hμT]
      simpa only [Real.norm_eq_abs, Function.comp_def] using
        eLpNorm_norm ψ hψ.continuous.aestronglyMeasurable
    rw [h1, eLpNorm_restrict_eq_of_support_subset hψ.continuous.aestronglyMeasurable
      ((subset_tsupport ψ).trans hs)]
  · -- the gradient of `|ψ|` is pointwise at most that of `ψ`
    set e := EuclideanSpace.equiv (Fin n) ℝ
    have hwg : (fun x => (w.grad x : EuclideanSpace ℝ (Fin n)))
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => e.symm (Dψ x) := by
      filter_upwards [hg] with x hx
      rw [← hx]
      rfl
    have hAg' : (fun x => (A.grad x : EuclideanSpace ℝ (Fin n)))
        =ᵐ[volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))]
          fun x => e.symm (deriv (fun t : ℝ => |t|) (ψ x) • Dψ x) := by
      filter_upwards [hAg] with x hx
      rw [← hx]
      rfl
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hAg', eLpNorm_congr_ae hwg]
    have hfin : eLpNorm (fun x => e.symm (Dψ x)) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ))) ≠ ⊤ := by
      rw [← eLpNorm_congr_ae hwg]
      exact Lp.eLpNorm_ne_top _
    refine ENNReal.toReal_mono hfin ?_
    have hm : AEStronglyMeasurable (fun x => e.symm (Dψ x)) volume :=
      (e.symm.continuous.comp hDc).aestronglyMeasurable
    calc eLpNorm (fun x => e.symm (deriv (fun t : ℝ => |t|) (ψ x) • Dψ x)) (ENNReal.ofReal p)
          (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)))
        ≤ eLpNorm (fun x => e.symm (Dψ x)) (ENNReal.ofReal p)
          (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))) := by
          have hmeas : AEStronglyMeasurable
              (fun x => deriv (fun t : ℝ => |t|) (ψ x) • Dψ x)
              (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) :
                Set (Fin n → ℝ))) :=
            ((measurable_deriv (fun t : ℝ => |t|)).comp
              hψ.continuous.measurable).aestronglyMeasurable.smul hDc.aestronglyMeasurable
          refine eLpNorm_mono (e.symm.continuous.comp_aestronglyMeasurable hmeas) fun x => ?_
          rw [map_smul, norm_smul]
          have hd : ‖deriv (fun t : ℝ => |t|) (ψ x)‖ ≤ 1 := by
            have := norm_deriv_le_of_lipschitz (x₀ := ψ x) DF1_lipschitzWith_abs
            simpa using this
          calc ‖deriv (fun t : ℝ => |t|) (ψ x)‖ * ‖e.symm (Dψ x)‖ ≤ 1 * ‖e.symm (Dψ x)‖ :=
                mul_le_mul_of_nonneg_right hd (norm_nonneg _)
            _ = ‖e.symm (Dψ x)‖ := one_mul _
      _ = eLpNorm (fun x => e.symm (Dψ x)) (ENNReal.ofReal p)
          (volume.restrict (Ω : Set (Fin n → ℝ))) := by
          rw [hμT, eLpNorm_restrict_eq_of_support_subset hm]
          intro x hx
          by_contra hxΩ
          apply hx
          have : Dψ x = 0 := Function.notMem_support.1 fun h => hxΩ (hDsupp h)
          change e.symm (Dψ x) = 0
          rw [this, map_zero]

/-- Domination by a series: for nonnegative weights `c` and a.e. nonnegative values, the sum
`T = ∑ c_j A_j` has `‖T‖ ≤ ∑ c_j ‖A_j‖` and dominates every term a.e. -/
theorem DF1_tsum_dom {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (A : ℕ → SobolevSpace D p) (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hA : ∀ j, ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), 0 ≤ (A j).value x)
    (hs : Summable fun j => c j * ‖A j‖) :
    ‖∑' j, c j • A j‖ ≤ ∑' j, c j * ‖A j‖ ∧
      ∀ j, ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))),
        c j * (A j).value x ≤ (∑' j, c j • A j).value x := by
  have hnorm : ∀ j, ‖c j • A j‖ = c j * ‖A j‖ := fun j => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc j)]
  have hs' : Summable fun j => ‖c j • A j‖ := by
    simpa only [hnorm] using hs
  refine ⟨(norm_tsum_le_tsum_norm hs').trans_eq (tsum_congr hnorm), fun j => ?_⟩
  have hsum : Summable fun j => c j • A j := hs'.of_norm
  have hlim := DF1_tendsto_value hsum.hasSum.tendsto_sum_nat
  have hval : ∀ N, (∑ i ∈ Finset.range N, c i • A i).value =
      ∑ i ∈ Finset.range N, c i • (A i).value := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, sobolev_value_add, ih, sobolev_value_smul]
  have hpos : ∀ i, 0 ≤ c i • (A i).value := fun i => by
    rw [← Lp.coeFn_le]
    filter_upwards [Lp.coeFn_zero ℝ (ENNReal.ofReal p) (volume.restrict (D : Set (Fin n → ℝ))),
      Lp.coeFn_smul (c i) (A i).value, hA i] with x h0 h1 h2
    rw [h0, h1]
    exact mul_nonneg (hc i) h2
  have hle : c j • (A j).value ≤ (∑' j, c j • A j).value := by
    refine ge_of_tendsto hlim (eventually_atTop.2 ⟨j + 1, fun N hN => ?_⟩)
    rw [hval N]
    exact Finset.single_le_sum (f := fun i => c i • (A i).value) (fun i _ => hpos i)
      (Finset.mem_range.2 (by omega))
  filter_upwards [(Lp.coeFn_le _ _).2 hle, Lp.coeFn_smul (c j) (A j).value] with x h1 h2
  rw [h2] at h1
  exact h1

/-- A real sequence whose increments from index `m` on are at most `C (1/2)^j` converges, and its
`j`-th term is within `2 C (1/2)^j` of the limit for `j ≥ m`. -/
theorem DF1_geom (u : ℕ → ℝ) (m : ℕ) (C : ℝ)
    (h : ∀ j, m ≤ j → |u (j + 1) - u j| ≤ C * (1 / 2) ^ j) :
    Tendsto u atTop (𝓝 (limUnder atTop u)) ∧
      ∀ j, m ≤ j → |u j - limUnder atTop u| ≤ 2 * C * (1 / 2) ^ j := by
  have hcs : ∀ j, m ≤ j → CauchySeq (fun k => u (k + j)) ∧
      ∀ a, Tendsto (fun k => u (k + j)) atTop (𝓝 a) → |u j - a| ≤ 2 * C * (1 / 2) ^ j := by
    intro j hj
    have hb : ∀ k, dist (u (k + j)) (u (k + 1 + j)) ≤ 2 * C * (1 / 2) ^ j / 2 / 2 ^ k := by
      intro k
      rw [Real.dist_eq, abs_sub_comm, show k + 1 + j = (k + j) + 1 by omega]
      refine (h (k + j) (by omega)).trans (le_of_eq ?_)
      have hpow : (1 / 2 : ℝ) ^ (k + j) = (1 / 2) ^ j / 2 ^ k := by
        rw [pow_add, one_div_pow (n := k)]
        ring
      rw [hpow]
      ring
    refine ⟨cauchySeq_of_le_geometric_two hb, fun a ha => ?_⟩
    have := dist_le_of_le_geometric_two_of_tendsto₀ hb ha
    simpa [Real.dist_eq] using this
  have hc : CauchySeq u := (cauchySeq_shift m).1 (hcs m le_rfl).1
  have ht := hc.tendsto_limUnder
  refine ⟨ht, fun j hj => (hcs j hj).2 _ ((tendsto_add_atTop_iff_nat j).2 ht)⟩

/-- Every element of `W^{1,p}_0(Ω)` has a quasi continuous version on `Ω`. -/
theorem DF1_exists_quasiContinuous {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp : 1 < p) (v : SobolevSpace Ω p) (hv : v ∈ zeroTraceSubspace Ω p) :
    ∃ vt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) vt ∧
      vt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v.value := by
  have hp0 : 0 < p := by linarith
  set S : Set (SobolevSpace Ω p) := {w | ∃ φ : (Fin n → ℝ) → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) ∧
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ φ x (Pi.single i 1)} with hSdef
  have hcl : v ∈ closure S := by
    rw [← SetLike.mem_coe, zeroTraceSubspace, Submodule.topologicalClosure_coe] at hv
    exact closure_mono (fun w hw => exists_smooth_of_mem_span_tests hw) hv
  -- smooth approximants with `dist v w_j < (1/8)^j / 2`
  have hδ : ∀ j : ℕ, ∃ w ∈ S, dist v w < (1 / 8 : ℝ) ^ j / 2 := fun j =>
    Metric.mem_closure_iff.1 hcl _ (by positivity)
  choose w hwS hwd using hδ
  choose ψ hψ using hwS
  have hψc : ∀ j, Continuous (ψ j) := fun j => (hψ j).1.continuous
  -- the differences, as nonnegative elements of `W^{1,p}(ℝⁿ)`
  have hAex : ∀ j, ∃ A : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p,
      A.value =ᵐ[volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) :
        Set (Fin n → ℝ))] (fun x => |ψ (j + 1) x - ψ j x|) ∧ ‖A‖ ≤ ‖w (j + 1) - w j‖ :=
    fun j => DF1_abs_elem _ (DF1_smooth_sub (hψ (j + 1)) (hψ j))
  choose A hAv hAn using hAex
  have hAn' : ∀ j, ‖A j‖ ≤ (1 / 8 : ℝ) ^ j := by
    intro j
    refine (hAn j).trans ?_
    have h1 := hwd (j + 1)
    have h2 := hwd j
    rw [dist_comm] at h1
    have h3 : ‖w (j + 1) - w j‖ ≤ dist (w (j + 1)) v + dist v (w j) := by
      rw [← dist_eq_norm]
      exact dist_triangle _ _ _
    have h4 : (1 / 8 : ℝ) ^ (j + 1) ≤ (1 / 8 : ℝ) ^ j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j)
    linarith
  have hA0 : ∀ j, ∀ᵐ x ∂(volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) :
      Set (Fin n → ℝ))), 0 ≤ (A j).value x := fun j =>
    (hAv j).mono fun x hx => by rw [hx]; exact abs_nonneg _
  -- weights `c m j = 2^j` for `j ≥ m`
  set c : ℕ → ℕ → ℝ := fun m j => if m ≤ j then 2 ^ j else 0 with hcdef
  have hc0 : ∀ m j, 0 ≤ c m j := fun m j => by
    simp only [hcdef]
    split_ifs <;> positivity
  have hcb : ∀ m j, c m j * ‖A j‖ ≤ (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ j := by
    intro m j
    simp only [hcdef]
    split_ifs with hmj
    · calc (2 : ℝ) ^ j * ‖A j‖ ≤ 2 ^ j * (1 / 8) ^ j :=
            mul_le_mul_of_nonneg_left (hAn' j) (by positivity)
        _ = (1 / 2) ^ j * (1 / 2) ^ j := by
            rw [← mul_pow, ← mul_pow]
            norm_num
        _ ≤ (1 / 2) ^ m * (1 / 2) ^ j :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmj)
              (by positivity)
    · rw [zero_mul]
      positivity
  have hcs : ∀ m, Summable fun j => c m j * ‖A j‖ := fun m =>
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hc0 m j) (norm_nonneg _)) (hcb m)
      (summable_geometric_two.mul_left _)
  set T : ℕ → SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p :=
    fun m => ∑' j, c m j • A j with hTdef
  have hT : ∀ m, ‖T m‖ ≤ 2 * (1 / 2 : ℝ) ^ m ∧ ∀ᵐ x ∂(volume.restrict
      ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))),
        ∀ j, c m j * |ψ (j + 1) x - ψ j x| ≤ (T m).value x := by
    intro m
    obtain ⟨h1, h2⟩ := DF1_tsum_dom A (c m) (hc0 m) hA0 (hcs m)
    refine ⟨h1.trans ?_, ?_⟩
    · calc ∑' j, c m j * ‖A j‖ ≤ ∑' j, (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ j :=
            Summable.tsum_le_tsum (hcb m) (hcs m) (summable_geometric_two.mul_left _)
        _ = 2 * (1 / 2 : ℝ) ^ m := by
            rw [tsum_mul_left, tsum_geometric_two, mul_comm]
    · rw [ae_all_iff]
      intro j
      filter_upwards [h2 j, hAv j] with x hx1 hx2
      rw [hx2] at hx1
      exact hx1
  -- the exceptional open sets
  set Gs : ℕ → Set (Fin n → ℝ) := fun m =>
    ⋃ j, ⋃ (_ : m ≤ j), {x | (1 / 2 : ℝ) ^ j < |ψ (j + 1) x - ψ j x|} with hGsdef
  have hGo : ∀ m, IsOpen (Gs m) := fun m =>
    isOpen_iUnion fun j => isOpen_iUnion fun _ =>
      isOpen_lt continuous_const (((hψc (j + 1)).sub (hψc j)).abs)
  have hcap : ∀ m, capacity p (Gs m) ≤ ENNReal.ofReal (‖T m‖ ^ p) := by
    intro m
    refine iInf₂_le (T m) ⟨Gs m, hGo m, subset_rfl, ?_⟩
    have hle : volume.restrict (Gs m) ≤ volume.restrict
        ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
      Measure.restrict_mono (by simp) le_rfl
    filter_upwards [ae_mono hle (hT m).2, ae_restrict_mem (hGo m).measurableSet] with x hx hxG
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 hxG
    have h1 := hx j
    simp only [hcdef, hj, ↓reduceIte] at h1
    have h2 : (1 : ℝ) < 2 ^ j * |ψ (j + 1) x - ψ j x| := by
      have h3 : (2 : ℝ) ^ j * (1 / 2) ^ j = 1 := by
        rw [← mul_pow]
        norm_num
      have h4 : (2 : ℝ) ^ j * (1 / 2) ^ j < 2 ^ j * |ψ (j + 1) x - ψ j x| :=
        mul_lt_mul_of_pos_left hxj (by positivity)
      linarith
    linarith
  -- the quasi continuous version
  refine ⟨fun x => limUnder atTop (fun j => ψ j x), ?_, ?_⟩
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < min ε 1 / 2 by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have hm1 : 2 * (1 / 2 : ℝ) ^ m < min ε 1 := by linarith
    have hm2 : 0 < 2 * (1 / 2 : ℝ) ^ m := by positivity
    refine ⟨Gs m, hGo m, (hcap m).trans_lt ?_, ?_⟩
    · rw [ENNReal.ofReal_lt_ofReal_iff hε]
      calc ‖T m‖ ^ p ≤ (2 * (1 / 2 : ℝ) ^ m) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) (hT m).1 hp0.le
        _ ≤ (2 * (1 / 2 : ℝ) ^ m) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hm2 (by linarith [min_le_right ε 1]) hp.le
        _ < ε := by
            rw [Real.rpow_one]
            linarith [min_le_left ε 1]
    · -- uniform convergence off `Gs m`
      have hgood : ∀ x ∉ Gs m, ∀ j, m ≤ j → |ψ (j + 1) x - ψ j x| ≤ 1 * (1 / 2 : ℝ) ^ j := by
        intro x hx j hj
        rw [one_mul]
        by_contra hlt
        exact hx (Set.mem_iUnion₂.2 ⟨j, hj, not_le.1 hlt⟩)
      have hunif : TendstoUniformlyOn (fun j x => ψ j x)
          (fun x => limUnder atTop (fun j => ψ j x)) atTop
          ((Ω : Set (Fin n → ℝ)) \ Gs m) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro δ hδ
        obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < δ / 2 by positivity)
          (show (1 / 2 : ℝ) < 1 by norm_num)
        refine eventually_atTop.2 ⟨max m K, fun j hj x hx => ?_⟩
        have hb := (DF1_geom (fun j => ψ j x) m 1 (hgood x hx.2)).2 j (le_of_max_le_left hj)
        have hKj : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ K :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_max_le_right hj)
        rw [dist_comm, Real.dist_eq]
        linarith
      exact hunif.continuousOn (Frequently.of_forall fun j => (hψc j).continuousOn)
  · -- the version agrees a.e. with `v`
    have hle : volume.restrict (Ω : Set (Fin n → ℝ)) ≤ volume.restrict
        ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
      Measure.restrict_mono (by simp) le_rfl
    have hconv : Tendsto w atTop (𝓝 v) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hlim0 : Tendsto (fun j : ℕ => (1 / 8 : ℝ) ^ j / 2) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
          (by norm_num)).div_const (2 : ℝ)
      refine squeeze_zero (fun j => dist_nonneg) (fun j => ?_) hlim0
      rw [dist_comm]
      exact (hwd j).le
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp (DF1_tendsto_value hconv)
      ).exists_seq_tendsto_ae
    have hval : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ j, (w j).value x = ψ j x :=
      ae_all_iff.2 fun j => (hψ j).2.2.2.1
    filter_upwards [ae_mono hle (hT 0).2, hae, hval] with x h1 h2 h3
    have hgood : ∀ j, 0 ≤ j → |ψ (j + 1) x - ψ j x| ≤ (T 0).value x * (1 / 2 : ℝ) ^ j := by
      intro j _
      have h4 := h1 j
      simp only [hcdef, Nat.zero_le, ↓reduceIte] at h4
      have h5 : (0 : ℝ) < 2 ^ j := by positivity
      rw [one_div_pow, mul_one_div, le_div_iff₀ h5, mul_comm]
      exact h4
    have t1 := (DF1_geom (fun j => ψ j x) 0 _ hgood).1
    have t2 : Tendsto (fun i => ψ (ns i) x) atTop (𝓝 (v.value x)) := by
      simpa only [h3] using h2
    exact tendsto_nhds_unique (t1.comp hns.tendsto_atTop) t2

end PLaplace.DMOP

end DF1Helpers

open MeasureTheory Filter Topology
open scoped ContDiff BoundedContinuousFunction NNReal

namespace PLaplace.DMOP

/-- Under the DMOP field hypotheses, a tail solution for the capacitary decomposition of `μ`
satisfies the product formulation (DMOP Definition 2.25) with the same `u, G, U`. -/
theorem isProduct_of_isTail {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν Λ : ℝ) (k₀ : (Fin n → ℝ) → ℝ)
    (ha : IsCaratheodory Ω a) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfield : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z ∧
        len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a x z - a x y) (z - y))
    (μ μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ μ μd μp μm)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hT : IsTail hn Ω hΩ p hp a μd μp μm u G U) :
    IsProduct hn Ω hΩ p hp a μd μp μm u G U := by
  -- the field hypotheses are not needed: integrability comes from the tail identity itself
  have _ := ha
  have _ := hν
  have _ := hΛ
  have _ := hk₀
  have _ := hfield
  obtain ⟨hrep, hmom, htail⟩ := hT
  refine ⟨hrep, hmom, ?_⟩
  intro r hr φ Gφ h M hM hφ hφb hφc hLip hhM hhm hw
  obtain ⟨L, hL⟩ := hLip
  obtain ⟨w, hw0, hwv⟩ := hw
  have hp1 : (1 : ℝ) ≤ p := hp.le
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have hpr : p ≤ r := by linarith
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨hu, -, -, -, htr⟩ := hrep
  obtain ⟨v, hv0, hvv, hvg, hvqe⟩ := htr M hM
  obtain ⟨vt, hvtqc, hvtae⟩ := DF1_exists_quasiContinuous hp v hv0
  set Cφ := lpNorm φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))
  have hCφ := ae_le_lpNorm_exponent_top hφb
  have hCφ0 : 0 ≤ Cφ := lpNorm_nonneg
  set Ch := |h 0| + L * M
  have hCh : ∀ t, |h t| ≤ Ch := abs_le_of_lipschitz_constOutside hL hM hhM hhm
  -- Step A: the tail identity for the truncation `T_M u` gives `1_{|u|<M} a(x,G)·G ∈ L¹(Ω)`.
  have hvb : MemLp v.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) M (hvv.mono fun x hx => by
      rw [hx, Real.norm_eq_abs]
      exact DF1_abs_trunc_le hM _)
  obtain ⟨hA1, -, -, -, -⟩ := htail v hv0 hvb M r (fun _ => M) (fun _ => -M) hM hr
    ⟨_, lipschitz_comp_jet hr1 hφ (LipschitzWith.const M) (memLp_const M)⟩
    ⟨_, lipschitz_comp_jet hr1 hφ (LipschitzWith.const (-M)) (memLp_const (-M))⟩
    (memLp_top_const M) (memLp_top_const (-M)) continuousOn_const continuousOn_const
    (hvv.mono fun x hx hux => by
      rw [hx]
      change max (-M) (min (u x) M) = M
      rw [min_eq_right hux.le, max_eq_right (by linarith)])
    (hvv.mono fun x hx hux => by
      rw [hx]
      change max (-M) (min (u x) M) = -M
      rw [min_eq_left (by linarith), max_eq_left hux.le])
    vt hvtqc hvtae
  have hA : Integrable (fun x => {x | |u x| < M}.indicator
      (fun x => dot (a x (G x)) (G x)) x) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine hA1.congr (hvg.mono fun x hx => ?_)
    simp only [hx]
    by_cases hux : |u x| < M
    · simp [Set.indicator_of_mem (show x ∈ {x | |u x| < M} from hux)]
    · simp [Set.indicator_of_notMem (show x ∉ {x | |u x| < M} from hux), dot]
  -- Step B: the tail identity for `w`.
  have hwb : MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) (Ch * Cφ)
      (by
        filter_upwards [hwv, hCφ] with x hx hxφ
        rw [hx, Real.norm_eq_abs, abs_mul]
        rw [Real.norm_eq_abs] at hxφ
        exact mul_le_mul (hCh _) hxφ (abs_nonneg _) ((abs_nonneg _).trans (hCh 0)))
  have hwtqc : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) (fun x => h (vt x) * φ x) :=
    DF1_isQuasiContinuousOn_comp_mul hvtqc hL.continuous hφc
  have hwtae : (fun x => h (vt x) * φ x) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value := by
    filter_upwards [hvtae, hvv, hwv] with x h1 h2 h3
    rw [h3, h1, h2, comp_trunc_eq_of_constOutside hM hhM hhm]
  obtain ⟨hB1, hB2, -, -, hB5⟩ := htail w hw0 hwb M r (fun x => h M * φ x)
    (fun x => h (-M) * φ x) hM hr
    ⟨_, lipschitz_comp_jet hr1 hφ (lipschitzWith_smul (h M)) (hφ.1.const_mul (h M))⟩
    ⟨_, lipschitz_comp_jet hr1 hφ (lipschitzWith_smul (h (-M))) (hφ.1.const_mul (h (-M)))⟩
    (hφb.const_mul (h M)) (hφb.const_mul (h (-M))) (continuousOn_const.mul hφc)
    (continuousOn_const.mul hφc)
    (hwv.mono fun x hx hux => by simp only [hx, hhM _ hux.le])
    (hwv.mono fun x hx hux => by simp only [hx, hhm _ hux.le])
    (fun x => h (vt x) * φ x) hwtqc hwtae
  -- Step C: the weak gradient of `w` is `h'(u) φ G + h(u) Dφ`.
  have hvS := memSobolev_of_sobolevSpace v
  have hfLp : MemLp (h ∘ ⇑v.value) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound (hL.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) Ch
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact hCh _)
  have hfS := lipschitz_comp_jet hp1 hvS hL (hfLp.mono_exponent le_top)
  have hφS : MemSobolev Ω p hp1 φ Gφ :=
    ⟨hφ.1.mono_exponent (ENNReal.ofReal_le_ofReal hpr),
      hφ.2.1.mono_exponent (ENNReal.ofReal_le_ofReal hpr), hφ.2.2⟩
  have hprod := (bounded_mul_jet hp1 hfS hφS hfLp hφb).1
  have hgrad := DF1_grad_ae_eq hΩ hp1 (memSobolev_of_sobolevSpace w) hprod
    (hwtae.symm.trans (hvtae.mono fun x hx => by simp only [Function.comp_apply, hx]))
  have hDw : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ i,
      WithLp.ofLp (w.grad x) i = deriv h (u x) * φ x * G x i + h (u x) * Gφ x i := by
    filter_upwards [hgrad, hvv, hvg] with x hx h2 h3 i
    have hxi := congrFun hx i
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxi
    rw [hxi, h2, comp_trunc_eq_of_constOutside hM hhM hhm]
    have h3i := congrFun h3 i
    by_cases hux : |u x| < M
    · rw [h3i, Set.indicator_of_mem (show x ∈ {x | |u x| < M} from hux),
        DF1_trunc_of_abs_lt hM hux]
      ring
    · rw [h3i, Set.indicator_of_notMem (show x ∉ {x | |u x| < M} from hux),
        deriv_eq_zero_of_constOutside hhM hhm (not_lt.1 hux)]
      simp
  -- Step D: assembly.
  have hdot : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      dot (a x (G x)) (WithLp.ofLp (w.grad x)) =
        deriv h (u x) * φ x * dot (a x (G x)) (G x) + h (u x) * dot (a x (G x)) (Gφ x) := by
    filter_upwards [hDw] with x hx
    simp only [dot, hx, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h1 : Integrable (fun x => deriv h (u x) * φ x * dot (a x (G x)) (G x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have hm : AEStronglyMeasurable (fun x => deriv h (u x) * φ x)
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      ((measurable_deriv h).comp_aemeasurable hu).aestronglyMeasurable.mul
        hφb.aestronglyMeasurable
    refine (hA.bdd_mul hm (c := L * Cφ) ?_).congr (Eventually.of_forall fun x => ?_)
    · filter_upwards [hCφ] with x hx
      rw [norm_mul]
      exact mul_le_mul (norm_deriv_le_of_lipschitz hL) hx (norm_nonneg _) L.coe_nonneg
    · by_cases hux : |u x| < M
      · simp only [Set.indicator_of_mem (show x ∈ {x | |u x| < M} from hux)]
      · simp only [Set.indicator_of_notMem (show x ∉ {x | |u x| < M} from hux),
          deriv_eq_zero_of_constOutside hhM hhm (not_lt.1 hux)]
        ring
  have h2 : Integrable (fun x => h (u x) * dot (a x (G x)) (Gφ x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (hB1.sub h1).congr (hdot.mono fun x hx => by simp only [Pi.sub_apply, hx]; ring)
  -- the diffuse term
  have hS : MeasurableSet (Problem.dirichlet.carrier Ω) := Ω.isOpen.measurableSet
  have hqe := hvqe vt hvtqc hvtae
  have hpol : IsPolar p (Subtype.val '' {x : ↥(Problem.dirichlet.carrier Ω) |
      ¬ (h (vt x) * φ x = h ((max ((-M : ℝ) : EReal)
          (min (M : EReal) (U (x : Fin n → ℝ)))).toReal) * φ x)}) := by
    refine isPolar_mono ?_ hqe
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x.2, fun hx' => hx ?_⟩
    rw [hx']
  have hae := Capacity.ae_of_qe_of_diffuse hp _ hS hd.2.1 hpol
  rw [SignedMeasure.totalVariation_eq_variation] at hae
  have h3 : μd.Integrable (fun x => h ((max ((-M : ℝ) : EReal)
      (min (M : EReal) (U (x : Fin n → ℝ)))).toReal) * φ x) := hB2.congr hae
  refine ⟨h1, h2, h3, integrable_dirichletCarrier_of_memLp_top hφc hφb μp,
      integrable_dirichletCarrier_of_memLp_top hφc hφb μm, ?_⟩
  rw [integral_const_mul, integral_const_mul] at hB5
  have hsum : ∫ x in (Ω : Set (Fin n → ℝ)), (deriv h (u x) * φ x * dot (a x (G x)) (G x) +
      h (u x) * dot (a x (G x)) (Gφ x)) =
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (G x)) (WithLp.ofLp (w.grad x)) :=
    integral_congr_ae (hdot.mono fun x hx => hx.symm)
  rw [← integral_add h1 h2, hsum, hB5, VectorMeasure.integral_congr_ae hae]

end PLaplace.DMOP

end
