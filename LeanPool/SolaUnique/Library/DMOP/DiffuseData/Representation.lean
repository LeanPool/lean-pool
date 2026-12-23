/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.DiffuseData.Split
public import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.QE
public import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.Density
public import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.Extension
public import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.Diffuse
public import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.Action
public import LeanPool.SolaUnique.Library.Classical.SmoothMeasureApprox.Bounded
public import LeanPool.SolaUnique.Library.Classical.SmoothMeasureApprox.Load
public import LeanPool.SolaUnique.Library.Classical.SobolevDual.Gradient
public import LeanPool.SolaUnique.Library.Classical.DualSeparation.SmoothLoads
public import LeanPool.SolaUnique.Library.Classical.ConvexMinimum
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.BoundedPoincare
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.ZeroTrace
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.Weak.ZeroExtension
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Reflexive
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Subsequence
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Liminf
public import LeanPool.SolaUnique.Library.Potential.WolffEnergyDual.TestDensity
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Positive
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Variation
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.SignedRiesz
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Dual
public import LeanPool.SolaUnique.Library.Capacity.Representative.Unique
public import LeanPool.SolaUnique.Library.Capacity.Representative.Existence
public import LeanPool.SolaUnique.Library.Capacity.Representative.Subsequence
public import LeanPool.SolaUnique.Library.Capacity.Outer.Null
public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
public import LeanPool.SolaUnique.Library.Common.Sobolev.CarrierMeasures
public import LeanPool.SolaUnique.Library.Common.Sobolev.DualLoads
public import LeanPool.SolaUnique.Library.Common.Sobolev.SmoothTests
public import LeanPool.SolaUnique.Library.Common.WeakGradient

/-!
# Diffuse data are `f - div g` (Boccardo–Gallouët–Orsina)

On a bounded open `Ω ⊆ ℝⁿ`, `n ≥ 2`, `1 < p`, a finite signed measure `ν` on `Ω` whose total
variation charges no Borel set with polar image is `f - div g` on smooth tests, with
`f ∈ L¹(Ω)` and `g ∈ Lᵖ'(Ω; ℝⁿ)` (`PLaplace.DMOP.exists_representsLoad_of_diffuse`). The proof
treats the Jordan parts `ν⁺`, `ν⁻` separately (each is diffuse since `|ν| = ν⁺ + ν⁻`) and
subtracts the two representations.

1. A nonzero dual piece (`DD3_exists_density`). For a finite diffuse `μ ≥ 0` on `Ω`, let
   `J(u) = ‖u‖ + ∫ Ψ(ũ) dμ` on `W^{1,p}_0(Ω)`, with the softplus penalty `Ψ(s) = log (1 + e^{-s})`
   (`DD3_pen`) and `ũ` a quasi continuous representative of the zero extension of `u`.
   `J` is lower semicontinuous (`DD3_lsc`: take a quasi-everywhere convergent subsequence,
   integration against diffuse measures makes it `μ`-a.e., then Fatou) and finite at `0`
   (quasi-everywhere uniqueness: `0̃ = 0` q.e.). Ekeland's principle
   (`DD3_ekeland`, proved here; completeness of the Sobolev graph) gives `v` with `J v ≤ J u + ‖u
   - v‖` for all `u`.
   Along `u = v + t w_φ`, `t ↓ 0`, for a smooth test `φ` with class `w_φ` (the representative of
   `v + t w_φ` is `ṽ + t φ`, `DD3_rep_add` with quasi-everywhere uniqueness and integration
   against diffuse measures), dominated convergence of the
   difference quotients of the `1`-Lipschitz `Ψ` gives `|∫ σ(ṽ) φ dμ| ≤ 2 ‖w_φ‖` with
   `σ = -Ψ' ∈ (0, 1]` (`DD3_integral_sig_le`). So `σ(ṽ) μ ≤ μ` acts boundedly on smooth tests,
   and it is nonzero whenever `μ` is, since `σ > 0`. This replaces the convex direct method of
   convex minimization route.
2. The exhaustion (`DD3_exhaustion`). Greedily choose densities `e_k ≤ g_k` with bounded test
   action and mass at least half the supremum available below `g_k`, `g_0 = 1`,
   `g_{k+1} = g_k - e_k`. The masses are summable, so the supremum tends to zero; a remainder
   `1 - ∑ e_k` of positive mass would carry a further nonzero piece (step 1) below every `g_k`,
   a contradiction. Hence `μ = ∑_k e_k μ`.
3. Smoothing (`DD3_positive`). Each piece `γ_k = e_k μ` extends to `L_k ∈ W^{-1,p'}`. Smooth
approximation
   gives a smooth `f_k` with `∫ |f_k| ≤ γ_k(Ω)` and `|∫ f_k w - L_k w| ≤ 2^{-k} ‖Dw‖`. The errors
   `L_k - f_k` sum to a continuous functional (`DD3_exists_tsum_dual`), represented by one
   `G ∈ Lᵖ'(Ω; ℝⁿ)` through the divergence representation of dual loads. With `f = ∑ f_k ∈ L¹(Ω)`
   (`DD3_integrable_sum`) the identities on
   the pieces sum to `∫ φ dμ = ∫ f φ + ∫ G · Dφ` (`DD3_tsum_identity`); classes of smooth tests
   come from `DD3_exists_class`.
-/

public section

section DD3Helpers

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace PLaplace.DMOP

/-! ### Ekeland's variational principle -/

/-- Ekeland's variational principle (weak form): a lower semicontinuous `F : X → ℝ≥0∞` on a
complete metric space, finite at `x₀`, has a point `v` with `F v ≤ F x₀` at which
`w ↦ F w + ε d(v, w)` is minimal. -/
theorem DD3_ekeland {X : Type*} [MetricSpace X] [CompleteSpace X] {F : X → ℝ≥0∞}
    (hF : LowerSemicontinuous F) (x₀ : X) (hx₀ : F x₀ ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : X, F v ≤ F x₀ ∧ ∀ w : X, F v ≤ F w + ENNReal.ofReal (ε * dist v w) := by
  classical
  set S : X → Set X := fun x => {y | F y + ENNReal.ofReal (ε * dist x y) ≤ F x} with hS
  have hself : ∀ x, x ∈ S x := fun x => by simp [hS]
  have hle : ∀ x y, y ∈ S x → F y ≤ F x := fun x y hy => le_self_add.trans hy
  have hclosed : ∀ x, IsClosed (S x) := by
    intro x
    have h1 : LowerSemicontinuous fun y => F y + ENNReal.ofReal (ε * dist x y) :=
      hF.add (ENNReal.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.dist continuous_id))).lowerSemicontinuous
    exact h1.isClosed_preimage (F x)
  have htrans : ∀ x y z, y ∈ S x → z ∈ S y → z ∈ S x := by
    intro x y z hy hz
    simp only [hS, Set.mem_ofPred_eq] at hy hz ⊢
    have hd : ENNReal.ofReal (ε * dist x z) ≤
        ENNReal.ofReal (ε * dist y z) + ENNReal.ofReal (ε * dist x y) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (by linarith [dist_triangle x y z]) hε.le)
    calc F z + ENNReal.ofReal (ε * dist x z)
        ≤ F z + (ENNReal.ofReal (ε * dist y z) + ENNReal.ofReal (ε * dist x y)) := by gcongr
      _ = (F z + ENNReal.ofReal (ε * dist y z)) + ENNReal.ofReal (ε * dist x y) := by
          rw [add_assoc]
      _ ≤ F y + ENNReal.ofReal (ε * dist x y) := by gcongr
      _ ≤ F x := hy
  have hstep : ∀ (x : X) (k : ℕ), ∃ y ∈ S x, ∀ z ∈ S x,
      F y ≤ F z + ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    intro x k
    by_cases hm : (⨅ z ∈ S x, F z) = ⊤
    · refine ⟨x, hself x, fun z hz => ?_⟩
      simp only [iInf_eq_top] at hm
      rw [hm z hz]
      exact le_top.trans le_self_add
    · have hlt : (⨅ z ∈ S x, F z) < (⨅ z ∈ S x, F z) + ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
        ENNReal.lt_add_right hm (ENNReal.ofReal_pos.2 (by positivity)).ne'
      obtain ⟨y, hy⟩ := iInf_lt_iff.1 hlt
      obtain ⟨hyS, hy'⟩ := iInf_lt_iff.1 hy
      exact ⟨y, hyS, fun z hz => hy'.le.trans (add_le_add_left (iInf₂_le z hz) _)⟩
  choose g hgS hg using hstep
  let x : ℕ → X := fun k => Nat.rec x₀ (fun k xk => g xk k) k
  have hx0 : x 0 = x₀ := rfl
  have hxs : ∀ k, x (k + 1) = g (x k) k := fun k => rfl
  have hnest : ∀ k, S (x (k + 1)) ⊆ S (x k) := fun k z hz =>
    htrans _ _ _ (hxs k ▸ hgS (x k) k) hz
  have hanti : ∀ i j, i ≤ j → S (x j) ⊆ S (x i) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact subset_rfl
    | succ j _ ih => exact (hnest j).trans ih
  have hfin : ∀ k, ∀ z ∈ S (x k), F z ≠ ⊤ := fun k z hz =>
    ne_top_of_le_ne_top hx₀ ((hle _ _ hz).trans (hx0 ▸ hle _ _ (hanti 0 k (Nat.zero_le k)
      (hself _))))
  have hdiam : ∀ k, ∀ z ∈ S (x (k + 1)), dist (x (k + 1)) z ≤ (1 / 2 : ℝ) ^ k / ε := by
    intro k z hz
    have h1 : F (x (k + 1)) ≤ F z + ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      rw [hxs k]
      exact hg (x k) k z (hnest k hz)
    have h2 : F z + ENNReal.ofReal (ε * dist (x (k + 1)) z) ≤
        F z + ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := (show _ ≤ _ from hz).trans h1
    have h3 := (ENNReal.add_le_add_iff_left (hfin (k + 1) z hz)).1 h2
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    rw [le_div_iff₀ hε, mul_comm]
    exact h3
  set y : ℕ → X := fun k => x (k + 1) with hy
  have hyS : ∀ N n, N ≤ n → y n ∈ S (y N) := fun N n hNn =>
    hanti (N + 1) (n + 1) (by omega) (hself _)
  have hb : Tendsto (fun N : ℕ => 2 * ((1 / 2 : ℝ) ^ N / ε)) atTop (𝓝 0) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).div_const ε).const_mul 2
    simpa using h
  have hcauchy : CauchySeq y := by
    refine cauchySeq_of_le_tendsto_0 _ (fun n m N hn hm => ?_) hb
    calc dist (y n) (y m) ≤ dist (y N) (y n) + dist (y N) (y m) := dist_triangle_left _ _ _
      _ ≤ (1 / 2 : ℝ) ^ N / ε + (1 / 2 : ℝ) ^ N / ε :=
          add_le_add (hdiam N _ (hyS N n hn)) (hdiam N _ (hyS N m hm))
      _ = 2 * ((1 / 2 : ℝ) ^ N / ε) := by ring
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hvS : ∀ N, v ∈ S (y N) := fun N =>
    (hclosed _).mem_of_tendsto hv (eventually_atTop.2 ⟨N, fun n hn => hyS N n hn⟩)
  refine ⟨v, (hle _ _ (hvS 0)).trans (hle _ _ (hgS x₀ 0)), fun w => ?_⟩
  by_contra hcon
  have hw : w ∈ S v := (not_le.1 hcon).le
  have hwN : ∀ N, dist (y N) w ≤ (1 / 2 : ℝ) ^ N / ε := fun N =>
    hdiam N w (htrans _ _ _ (hvS N) hw)
  have hyw : Tendsto y atTop (𝓝 w) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun N => dist_nonneg) hwN ?_
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).div_const ε
    simpa using h
  have hvw : v = w := tendsto_nhds_unique hv hyw
  subst hvw
  simp at hcon

/-! ### The softplus penalty -/

/-- The penalty `Ψ(s) = log (1 + e^{-s})`. -/
noncomputable def DD3_pen (s : ℝ) : ℝ := Real.log (1 + Real.exp (-s))

/-- Minus the derivative of the penalty, `σ(s) = e^{-s} / (1 + e^{-s}) ∈ (0, 1]`. -/
noncomputable def DD3_sig (s : ℝ) : ℝ := Real.exp (-s) / (1 + Real.exp (-s))

theorem DD3_pen_nonneg (s : ℝ) : 0 ≤ DD3_pen s :=
  Real.log_nonneg (by linarith [Real.exp_pos (-s)])

theorem DD3_continuous_pen : Continuous DD3_pen :=
  (continuous_const.add (Real.continuous_exp.comp continuous_neg)).log fun s =>
    (by positivity : (0 : ℝ) < 1 + Real.exp (-s)).ne'

theorem DD3_sig_pos (s : ℝ) : 0 < DD3_sig s := by
  unfold DD3_sig
  positivity

theorem DD3_sig_le_one (s : ℝ) : DD3_sig s ≤ 1 := by
  unfold DD3_sig
  rw [div_le_one (by positivity)]
  linarith

theorem DD3_continuous_sig : Continuous DD3_sig :=
  (Real.continuous_exp.comp continuous_neg).div
    (continuous_const.add (Real.continuous_exp.comp continuous_neg)) fun s =>
    (by positivity : (0 : ℝ) < 1 + Real.exp (-s)).ne'

theorem DD3_hasDerivAt_pen (s : ℝ) : HasDerivAt DD3_pen (-DD3_sig s) s := by
  have h1 : HasDerivAt (fun s => 1 + Real.exp (-s)) (Real.exp (-s) * -1) s :=
    ((hasDerivAt_neg s).exp).const_add 1
  have h2 := h1.log (by positivity)
  unfold DD3_pen DD3_sig
  convert h2 using 1
  ring

/-- The penalty is `1`-Lipschitz. -/
theorem DD3_abs_pen_sub_le (a b : ℝ) : |DD3_pen a - DD3_pen b| ≤ |a - b| := by
  have hL : LipschitzWith 1 DD3_pen := lipschitzWith_of_nnNorm_deriv_le
    (fun s => (DD3_hasDerivAt_pen s).differentiableAt) (fun s => by
      rw [(DD3_hasDerivAt_pen s).deriv, nnNorm_neg, ← NNReal.coe_le_coe, coe_nnNorm,
        Real.norm_eq_abs, abs_of_pos (DD3_sig_pos s), NNReal.coe_one]
      exact DD3_sig_le_one s)
  have h := hL.dist_le_mul a b
  simpa [Real.dist_eq] using h

/-- The one-sided difference quotients of the penalty along `t = 1/(k+1)`. -/
theorem DD3_tendsto_slope (a b : ℝ) :
    Tendsto (fun k : ℕ => (DD3_pen a - DD3_pen (a + 1 / ((k : ℝ) + 1) * b)) /
      (1 / ((k : ℝ) + 1))) atTop (𝓝 (DD3_sig a * b)) := by
  have hd : HasDerivAt (fun t : ℝ => DD3_pen (a + t * b)) (-DD3_sig a * b) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
    have h2 : HasDerivAt DD3_pen (-DD3_sig a) (a + 0 * b) := by
      simpa using DD3_hasDerivAt_pen a
    have h3 : HasDerivAt (DD3_pen ∘ fun t : ℝ => a + t * b) (-DD3_sig a * b) 0 :=
      HasDerivAt.comp (0 : ℝ) h2 h1
    exact h3
  have h2 := hasDerivAt_iff_tendsto_slope_zero.1 hd
  have ht : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun k => ?_)
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    positivity
  have h3 := (h2.comp ht).neg
  rw [show -(-DD3_sig a * b) = DD3_sig a * b by ring] at h3
  refine h3.congr' (Eventually.of_forall fun k => ?_)
  simp only [Function.comp, zero_add, zero_mul, add_zero, smul_eq_mul]
  rw [div_eq_inv_mul]
  ring

/-! ### Quasi continuous representatives against a diffuse measure -/

/-- A quasi-everywhere statement on `ℝⁿ` holds almost everywhere for a diffuse measure on the
open set `Ω`. -/
theorem DD3_ae_of_qe {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) {μ : Measure Ω}
    (hμ : ∀ E : Set Ω, MeasurableSet E → IsPolar p (Subtype.val '' E) → μ E = 0)
    {P₀ : (Fin n → ℝ) → Prop} (h : QuasiEverywhereOn p Set.univ P₀) :
    ∀ᵐ x : Ω ∂μ, P₀ (x : Fin n → ℝ) := by
  refine Capacity.ae_of_qe_of_diffuse hp (Ω : Set (Fin n → ℝ)) Ω.isOpen.measurableSet hμ ?_
  refine le_antisymm ((capacity_mono ?_).trans (le_of_eq h)) bot_le
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨Set.mem_univ _, hx⟩

/-- Two quasi continuous representatives of the same element agree almost everywhere for a
diffuse measure on `Ω`. -/
theorem DD3_ae_eq_of_rep {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) {μ : Measure Ω}
    (hμ : ∀ E : Set Ω, MeasurableSet E → IsPolar p (Subtype.val '' E) → μ E = 0)
    {u : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsQuasiContinuousRep p u f) (hg : IsQuasiContinuousRep p u g) :
    ∀ᵐ x : Ω ∂μ, f (x : Fin n → ℝ) = g x := by
  have hf' : IsQuasiContinuousOn p ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) :
      Set (Fin n → ℝ)) f := by
    rw [TopologicalSpace.Opens.coe_top]
    exact hf.1
  have hg' : IsQuasiContinuousOn p ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) :
      Set (Fin n → ℝ)) g := by
    rw [TopologicalSpace.Opens.coe_top]
    exact hg.1
  have he : f =ᵐ[volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) :
      Set (Fin n → ℝ))] g := by
    rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
    exact hf.2.trans hg.2.symm
  have hq := Capacity.qe_eq_of_ae_eq hp ⊤ hf' hg' he
  rw [TopologicalSpace.Opens.coe_top] at hq
  exact DD3_ae_of_qe hp Ω hμ hq

/-- Almost everywhere on the whole space restricted to `⊤` is almost everywhere. -/
theorem DD3_ae_top {n : ℕ} {q : (Fin n → ℝ) → Prop}
    (h : ∀ᵐ x ∂(volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) :
      Set (Fin n → ℝ))), q x) : ∀ᵐ x ∂volume, q x := by
  rwa [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h

/-- The quasi continuous representative of `v + t w`, for `w` the class of a smooth test `φ`, is
`f + t φ`. -/
theorem DD3_rep_add {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (Z : zeroTraceSubspace Ω p →ₗᵢ[ℝ] SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p)
    (hZ : ∀ u : zeroTraceSubspace Ω p, ⇑(Z u).value =ᵐ[volume]
      (Ω : Set (Fin n → ℝ)).indicator ⇑(u : SobolevSpace Ω p).value)
    {v w : zeroTraceSubspace Ω p} {f φ : (Fin n → ℝ) → ℝ} (hf : IsQuasiContinuousRep p (Z v) f)
    (hφ : Continuous φ) (hs : tsupport φ ⊆ (Ω : Set (Fin n → ℝ)))
    (hw : (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ) (t : ℝ) :
    IsQuasiContinuousRep p (Z (v + t • w)) (fun x => f x + t * φ x) := by
  refine ⟨fun ε hε => ?_, ?_⟩
  · obtain ⟨G, hG, hcap, hcont⟩ := hf.1 ε hε
    exact ⟨G, hG, hcap, hcont.add (continuous_const.mul hφ).continuousOn⟩
  · have hZ' : Z (v + t • w) = Z v + t • Z w := by rw [Z.map_add, Z.map_smul]
    have hval : (Z (v + t • w)).value = (Z v).value + t • (Z w).value := by
      rw [hZ']
      rfl
    rw [hval]
    filter_upwards [DD3_ae_top (Lp.coeFn_add (Z v).value (t • (Z w).value)),
      DD3_ae_top (Lp.coeFn_smul t (Z w).value),
      hf.2, hZ w, indicator_ae_eq_of_tsupport_subset Ω hs hw] with x h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5, smul_eq_mul]

/-- The zero function is the quasi continuous representative of `Z 0`. -/
theorem DD3_rep_zero {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (Z : zeroTraceSubspace Ω p →ₗᵢ[ℝ] SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) :
    IsQuasiContinuousRep p (Z 0) (fun _ => 0) := by
  refine ⟨isQuasiContinuousOn_of_continuous hp _ continuous_const, ?_⟩
  rw [Z.map_zero]
  have h0 : (0 : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p).value = 0 := rfl
  rw [h0]
  filter_upwards [DD3_ae_top (Lp.coeFn_zero ℝ (ENNReal.ofReal p)
    (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))))] with x hx
  rw [hx]
  rfl

/-- The penalty integral `v ↦ ∫ Ψ(ṽ) dμ` is lower semicontinuous on `W^{1,p}_0(Ω)` for a diffuse
finite `μ` (strong convergence, a quasi-everywhere convergent subsequence, Fatou). -/
theorem DD3_lsc {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {μ : Measure Ω}
    (hμ : ∀ E : Set Ω, MeasurableSet E → IsPolar p (Subtype.val '' E) → μ E = 0)
    (Z : zeroTraceSubspace Ω p →ₗᵢ[ℝ] SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p)
    (r : zeroTraceSubspace Ω p → (Fin n → ℝ) → ℝ) (hrm : ∀ v, Measurable (r v))
    (hrq : ∀ v, IsQuasiContinuousRep p (Z v) (r v)) :
    LowerSemicontinuous fun v => ∫⁻ x : Ω, ENNReal.ofReal (DD3_pen (r v (x : Fin n → ℝ))) ∂μ := by
  intro v y hy
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨u, hu, huy⟩ := Filter.frequently_iff_seq_forall.1 hcon
  have hZu : Tendsto (fun k => Z (u k)) atTop (𝓝 (Z v)) := (Z.continuous.tendsto v).comp hu
  obtain ⟨k, -, hqe⟩ := Capacity.exists_subseq_qe_tendsto hn hp hZu (hrq v) (fun j => hrq (u j))
  have hae := DD3_ae_of_qe hp Ω hμ hqe
  have hmeas : ∀ w, Measurable fun x : Ω => ENNReal.ofReal (DD3_pen (r w (x : Fin n → ℝ))) :=
    fun w => ENNReal.measurable_ofReal.comp
      (DD3_continuous_pen.measurable.comp ((hrm w).comp measurable_subtype_coe))
  have hfat : ∫⁻ x : Ω, ENNReal.ofReal (DD3_pen (r v (x : Fin n → ℝ))) ∂μ ≤
      liminf (fun j => ∫⁻ x : Ω, ENNReal.ofReal (DD3_pen (r (u (k j)) (x : Fin n → ℝ))) ∂μ)
        atTop := by
    calc ∫⁻ x : Ω, ENNReal.ofReal (DD3_pen (r v (x : Fin n → ℝ))) ∂μ
        = ∫⁻ x : Ω, liminf (fun j => ENNReal.ofReal (DD3_pen (r (u (k j)) (x : Fin n → ℝ))))
            atTop ∂μ := by
          refine lintegral_congr_ae (hae.mono fun x hx => ?_)
          exact (((ENNReal.continuous_ofReal.comp DD3_continuous_pen).tendsto _).comp
            hx).liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le' fun j => (hmeas _).aemeasurable
  have hle : liminf (fun j => ∫⁻ x : Ω, ENNReal.ofReal (DD3_pen (r (u (k j)) (x : Fin n → ℝ))) ∂μ)
      atTop ≤ y :=
    liminf_le_of_frequently_le' (Frequently.of_forall fun j => not_lt.1 (huy (k j)))
  exact (not_lt.2 (hfat.trans hle)) hy

/-! ### A nonzero dual piece below a diffuse measure -/

/-- The Ekeland inequality along `v + t w`, read in real numbers. -/
theorem DD3_sub_le_of_ekeland {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (v w : E) {t I₀ I : ℝ} (ht : 0 < t) (hI₀ : 0 ≤ I₀) (hI : 0 ≤ I)
    (h : ENNReal.ofReal ‖v‖ + ENNReal.ofReal I₀ ≤
      ENNReal.ofReal ‖v + t • w‖ + ENNReal.ofReal I + ENNReal.ofReal (1 * dist v (v + t • w))) :
    I₀ - I ≤ 2 * (t * ‖w‖) := by
  have hd : dist v (v + t • w) = t * ‖w‖ := by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht]
  have htw : 0 ≤ t * ‖w‖ := mul_nonneg ht.le (norm_nonneg _)
  rw [hd, one_mul, ← ENNReal.ofReal_add (norm_nonneg _) hI₀,
    ← ENNReal.ofReal_add (norm_nonneg _) hI, ← ENNReal.ofReal_add (by positivity) htw,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have hn := norm_add_le v (t • w)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hn
  linarith

/-- The penalty along a bounded perturbation of an integrable penalty is integrable. -/
theorem DD3_integrable_pen_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {a φ : X → ℝ} (ha : Measurable a) (hφ : Measurable φ) {M : ℝ}
    (hM : ∀ x, |φ x| ≤ M) (hpen : Integrable (fun x => DD3_pen (a x)) μ) {t : ℝ}
    (ht : 0 ≤ t) : Integrable (fun x => DD3_pen (a x + t * φ x)) μ := by
  refine (hpen.add (integrable_const (t * M))).mono'
    ((DD3_continuous_pen.measurable.comp (ha.add (hφ.const_mul _))).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  have h1 := DD3_abs_pen_sub_le (a x + t * φ x) (a x)
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht] at h1
  rw [Real.norm_eq_abs, abs_of_nonneg (DD3_pen_nonneg _)]
  have h3 := (abs_le.1 h1).2
  have h4 : t * |φ x| ≤ t * M := mul_le_mul_of_nonneg_left (hM x) ht
  simp only [Pi.add_apply]
  linarith

/-- The first variation of `∫ Ψ(a) dμ` in a bounded direction `φ`: if the penalty drops by at
most `2 t C` along every `t = 1/(k+1)`, then `∫ σ(a) φ dμ ≤ 2 C`. -/
theorem DD3_integral_sig_le_of {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {a φ : X → ℝ} (ha : Measurable a) (hφ : Measurable φ) {M : ℝ}
    (hM : ∀ x, |φ x| ≤ M) (hpen : Integrable (fun x => DD3_pen (a x)) μ) {C : ℝ}
    (h : ∀ k : ℕ, ∫ x, DD3_pen (a x) ∂μ - ∫ x, DD3_pen (a x + 1 / ((k : ℝ) + 1) * φ x) ∂μ ≤
      2 * (1 / ((k : ℝ) + 1) * C)) :
    ∫ x, DD3_sig (a x) * φ x ∂μ ≤ 2 * C := by
  have ht0 : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hquot : ∀ k : ℕ, ∫ x, (DD3_pen (a x) - DD3_pen (a x + 1 / ((k : ℝ) + 1) * φ x)) /
      (1 / ((k : ℝ) + 1)) ∂μ ≤ 2 * C := by
    intro k
    rw [integral_div, integral_sub hpen (DD3_integrable_pen_add ha hφ hM hpen (ht0 k).le),
      div_le_iff₀ (ht0 k)]
    linarith [h k]
  have hlim : Tendsto (fun k : ℕ => ∫ x, (DD3_pen (a x) -
      DD3_pen (a x + 1 / ((k : ℝ) + 1) * φ x)) / (1 / ((k : ℝ) + 1)) ∂μ)
      atTop (𝓝 (∫ x, DD3_sig (a x) * φ x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M) (fun k => ?_)
      (integrable_const M) (fun k => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => DD3_tendsto_slope (a x) (φ x))
    · exact (((DD3_continuous_pen.measurable.comp ha).sub (DD3_continuous_pen.measurable.comp
        (ha.add (hφ.const_mul _)))).div_const _).aestronglyMeasurable
    · have h1 := DD3_abs_pen_sub_le (a x) (a x + 1 / ((k : ℝ) + 1) * φ x)
      rw [sub_add_cancel_left, abs_neg, abs_mul, abs_of_pos (ht0 k)] at h1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (ht0 k), div_le_iff₀ (ht0 k)]
      have h4 : 1 / ((k : ℝ) + 1) * |φ x| ≤ 1 / ((k : ℝ) + 1) * M :=
        mul_le_mul_of_nonneg_left (hM x) (ht0 k).le
      linarith
  exact le_of_tendsto' hlim hquot

/-- The first variation at an Ekeland point `v` of `J(u) = ‖u‖ + ∫ Ψ(ũ) dμ`: for a smooth test `φ`
with class `w`, `∫ σ(ṽ) φ dμ ≤ 2 ‖w‖`. -/
theorem DD3_integral_sig_le {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : ∀ E : Set Ω, MeasurableSet E → IsPolar p (Subtype.val '' E) → μ E = 0)
    (Z : zeroTraceSubspace Ω p →ₗᵢ[ℝ] SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p)
    (hZ : ∀ u : zeroTraceSubspace Ω p, ⇑(Z u).value =ᵐ[volume]
      (Ω : Set (Fin n → ℝ)).indicator ⇑(u : SobolevSpace Ω p).value)
    (r : zeroTraceSubspace Ω p → (Fin n → ℝ) → ℝ) (hrm : ∀ v, Measurable (r v))
    (hrq : ∀ v, IsQuasiContinuousRep p (Z v) (r v)) (v : zeroTraceSubspace Ω p)
    (hfin : ∫⁻ x : Ω, ENNReal.ofReal (DD3_pen (r v x)) ∂μ ≠ ⊤)
    (hmin : ∀ u : zeroTraceSubspace Ω p,
      ENNReal.ofReal ‖v‖ + ∫⁻ x : Ω, ENNReal.ofReal (DD3_pen (r v x)) ∂μ ≤
        ENNReal.ofReal ‖u‖ + ∫⁻ x : Ω, ENNReal.ofReal (DD3_pen (r u x)) ∂μ +
          ENNReal.ofReal (1 * dist v u))
    {φ : (Fin n → ℝ) → ℝ} {w : zeroTraceSubspace Ω p} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ (Ω : Set (Fin n → ℝ)))
    (hw : (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ) :
    ∫ x : Ω, DD3_sig (r v x) * φ x ∂μ ≤ 2 * ‖w‖ := by
  obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hM' : ∀ x : Ω, |φ x| ≤ M := fun x => by simpa [Real.norm_eq_abs] using hM x
  have ham : Measurable fun x : Ω => r v x := (hrm v).comp measurable_subtype_coe
  have hφm : Measurable fun x : Ω => φ x := hφ.continuous.measurable.comp measurable_subtype_coe
  have hpen0 : Integrable (fun x : Ω => DD3_pen (r v x)) μ := by
    refine ⟨(DD3_continuous_pen.measurable.comp ham).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => DD3_pen_nonneg _)]
    exact lt_top_iff_ne_top.2 hfin
  refine DD3_integral_sig_le_of ham hφm hM' hpen0 fun k => ?_
  have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hrep : ∀ᵐ x : Ω ∂μ, r (v + (1 / ((k : ℝ) + 1)) • w) x =
      r v x + 1 / ((k : ℝ) + 1) * φ x :=
    DD3_ae_eq_of_rep hp Ω hμ (hrq _)
      (DD3_rep_add Z hZ (hrq v) hφ.continuous hφs hw (1 / ((k : ℝ) + 1)))
  have hP : ∫⁻ x : Ω, ENNReal.ofReal (DD3_pen (r (v + (1 / ((k : ℝ) + 1)) • w) x)) ∂μ =
      ENNReal.ofReal (∫ x : Ω, DD3_pen (r v x + 1 / ((k : ℝ) + 1) * φ x) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (DD3_integrable_pen_add ham hφm hM' hpen0 hk.le)
      (Eventually.of_forall fun x => DD3_pen_nonneg _)]
    exact lintegral_congr_ae (hrep.mono fun x hx => by simp only [hx])
  have hP0 : ∫⁻ x : Ω, ENNReal.ofReal (DD3_pen (r v x)) ∂μ =
      ENNReal.ofReal (∫ x : Ω, DD3_pen (r v x) ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hpen0
      (Eventually.of_forall fun x => DD3_pen_nonneg _)).symm
  have h := hmin (v + (1 / ((k : ℝ) + 1)) • w)
  rw [hP, hP0] at h
  exact DD3_sub_le_of_ekeland v w hk (integral_nonneg fun x => DD3_pen_nonneg _)
    (integral_nonneg fun x => DD3_pen_nonneg _) h

/-- Below a finite diffuse measure `μ` on `Ω` lies a measure `h μ` with density `0 < h ≤ 1` and
bounded action on smooth tests: `|∫ h φ dμ| ≤ 2 ‖w‖` for every test `φ` with class `w`
(Ekeland's principle for `J(u) = ‖u‖ + ∫ Ψ(ũ) dμ`, then `h = σ(ṽ)`). -/
theorem DD3_exists_density {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hμ : ∀ E : Set Ω, MeasurableSet E → IsPolar p (Subtype.val '' E) → μ E = 0) :
    ∃ h : Ω → ℝ, Measurable h ∧ (∀ x, 0 < h x ∧ h x ≤ 1) ∧
      ∀ (φ : (Fin n → ℝ) → ℝ) (w : zeroTraceSubspace Ω p),
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
        (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ →
        |∫ x : Ω, h x * φ x ∂μ| ≤ 2 * ‖w‖ := by
  obtain ⟨Z, hZ⟩ := exists_zeroExtension Ω p
  have hrep : ∀ v : zeroTraceSubspace Ω p, ∃ f : (Fin n → ℝ) → ℝ,
      Measurable f ∧ IsQuasiContinuousRep p (Z v) f := fun v => by
    obtain ⟨f, hf, hr, -⟩ := Capacity.exists_preciseRep hn hp (Z v)
    exact ⟨f, hf, hr⟩
  choose r hrm hrq using hrep
  have hZv : ∀ u : zeroTraceSubspace Ω p, ⇑(Z u).value =ᵐ[volume]
      (Ω : Set (Fin n → ℝ)).indicator ⇑(u : SobolevSpace Ω p).value := fun u => (hZ u).1
  have hJlsc : LowerSemicontinuous fun v : zeroTraceSubspace Ω p =>
      ENNReal.ofReal ‖v‖ + ∫⁻ x : Ω, ENNReal.ofReal (DD3_pen (r v x)) ∂μ :=
    (ENNReal.continuous_ofReal.comp continuous_norm).lowerSemicontinuous.add
      (DD3_lsc hn hp hμ Z r hrm hrq)
  have hr0 : ∀ᵐ x : Ω ∂μ, r 0 x = 0 := DD3_ae_eq_of_rep hp Ω hμ (hrq 0) (DD3_rep_zero hp Z)
  have hJ0 : ENNReal.ofReal ‖(0 : zeroTraceSubspace Ω p)‖ +
      ∫⁻ x : Ω, ENNReal.ofReal (DD3_pen (r 0 x)) ∂μ ≠ ⊤ := by
    have h1 : ∫⁻ x : Ω, ENNReal.ofReal (DD3_pen (r 0 x)) ∂μ =
        ∫⁻ _ : Ω, ENNReal.ofReal (DD3_pen 0) ∂μ :=
      lintegral_congr_ae (hr0.mono fun x hx => by simp only [hx])
    rw [h1, lintegral_const]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)⟩
  obtain ⟨v, hvJ, hv⟩ := DD3_ekeland hJlsc 0 hJ0 one_pos
  have hfin : ∫⁻ x : Ω, ENNReal.ofReal (DD3_pen (r v x)) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top hJ0 (le_add_self.trans hvJ)
  refine ⟨fun x => DD3_sig (r v x),
    DD3_continuous_sig.measurable.comp ((hrm v).comp measurable_subtype_coe),
    fun x => ⟨DD3_sig_pos _, DD3_sig_le_one _⟩, fun φ w hφ hφc hφs hwv => ?_⟩
  have h1 := DD3_integral_sig_le hp hμ Z hZv r hrm hrq v hfin hv hφ hφc hφs hwv
  have hnegv : ((-w : zeroTraceSubspace Ω p) : SobolevSpace Ω p).value
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (-φ) := by
    have e : ((-w : zeroTraceSubspace Ω p) : SobolevSpace Ω p).value =
        -(w : SobolevSpace Ω p).value := rfl
    rw [e]
    filter_upwards [Lp.coeFn_neg (w : SobolevSpace Ω p).value, hwv] with x h1 h2
    rw [h1, Pi.neg_apply, h2, Pi.neg_apply]
  have h2 := DD3_integral_sig_le hp hμ Z hZv r hrm hrq v hfin hv hφ.neg hφc.neg
    ((tsupport_neg φ).trans_subset hφs) hnegv
  have hn : ‖-w‖ = ‖w‖ := norm_neg w
  rw [hn] at h2
  simp only [mul_neg, integral_neg] at h2
  change |∫ x : Ω, DD3_sig (r v x) * φ x ∂μ| ≤ 2 * ‖w‖
  rw [abs_le]
  constructor <;> linarith

/-! ### The exhaustion -/

/-- `γ` acts boundedly on smooth tests: `|∫ φ dγ| ≤ A ‖w‖` for every test `φ` with class `w`
(the hypothesis of `PLaplace.Capacity.existsUnique_energyExtension`). -/
@[expose] def DD3_TestBound {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    [Fact (1 ≤ p)] (γ : Measure Ω) : Prop :=
  ∃ A : ℝ≥0, ∀ (φ : (Fin n → ℝ) → ℝ) (w : zeroTraceSubspace Ω p),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
    (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ →
    (fun x => WithLp.ofLp ((w : SobolevSpace Ω p).grad x))
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x i => fderiv ℝ φ x (Pi.single i 1)) →
    |∫ y, φ y ∂γ| ≤ (A : ℝ) * ‖w‖

/-- The zero measure acts boundedly on smooth tests. -/
theorem DD3_testBound_zero {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    [Fact (1 ≤ p)] : DD3_TestBound Ω p 0 :=
  ⟨0, fun φ w _ _ _ _ _ => by simp⟩

/-- Below a nonzero finite diffuse measure `μ` there is a piece `e μ` with density `0 < e ≤ 1` and
bounded action on smooth tests. -/
theorem DD3_exists_piece {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hμ : ∀ E : Set Ω, MeasurableSet E → IsPolar p (Subtype.val '' E) → μ E = 0) :
    ∃ e : Ω → ℝ≥0∞, Measurable e ∧ (∀ x, 0 < e x ∧ e x ≤ 1) ∧
      DD3_TestBound Ω p (μ.withDensity e) := by
  obtain ⟨h, hhm, hh, hbd⟩ := DD3_exists_density hn hp Ω μ hμ
  have hf : Measurable fun x => (h x).toNNReal := hhm.real_toNNReal
  refine ⟨fun x => ((h x).toNNReal : ℝ≥0∞), hf.coe_nnreal_ennreal, fun x =>
    ⟨ENNReal.coe_pos.2 (Real.toNNReal_pos.2 (hh x).1),
      ENNReal.coe_le_one_iff.2 (Real.toNNReal_le_one.2 (hh x).2)⟩, 2,
    fun φ w hφ hφc hφs hwv _ => ?_⟩
  rw [integral_withDensity_eq_integral_smul hf]
  have he : (fun x : Ω => (h x).toNNReal • φ x) = fun x => h x * φ x := by
    funext x
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hh x).1.le, smul_eq_mul]
  rw [he]
  exact_mod_cast hbd φ w hφ hφc hφs hwv

/-- The exhaustion: a finite diffuse measure `μ` on `Ω` is the sum of countably many pieces
`e_k μ` (densities `e_k ≤ 1`) with bounded action on smooth tests. Greedy choice of pieces of at
least half the available mass; a remainder of positive mass would carry a further piece
`DD3_exists_piece` of mass bounded below, against the summability of the chosen masses. -/
theorem DD3_exhaustion {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hμ : ∀ E : Set Ω, MeasurableSet E → IsPolar p (Subtype.val '' E) → μ E = 0) :
    ∃ e : ℕ → Ω → ℝ≥0∞, (∀ k, Measurable (e k)) ∧ (∀ k x, e k x ≤ 1) ∧
      (∀ k, DD3_TestBound Ω p (μ.withDensity (e k))) ∧
      μ = Measure.sum fun k => μ.withDensity (e k) := by
  classical
  -- the admissible densities below `g` and the best mass available below `g`
  have hchoice : ∀ g : Ω → ℝ≥0∞, ∃ e : Ω → ℝ≥0∞, g ≤ 1 →
      (Measurable e ∧ e ≤ g ∧ DD3_TestBound Ω p (μ.withDensity e)) ∧
      (⨆ (e' : Ω → ℝ≥0∞) (_ : Measurable e' ∧ e' ≤ g ∧ DD3_TestBound Ω p (μ.withDensity e')),
        ∫⁻ x, e' x ∂μ) ≤ 2 * ∫⁻ x, e x ∂μ := by
    intro g
    by_cases hg : g ≤ 1
    · set s := ⨆ (e' : Ω → ℝ≥0∞) (_ : Measurable e' ∧ e' ≤ g ∧
        DD3_TestBound Ω p (μ.withDensity e')), ∫⁻ x, e' x ∂μ with hs
      by_cases hs0 : s = 0
      · refine ⟨0, fun _ => ⟨⟨measurable_zero, fun x => zero_le, ?_⟩, by rw [hs0]; exact zero_le⟩⟩
        rw [withDensity_zero]
        exact DD3_testBound_zero Ω p
      · have hsfin : s ≠ ⊤ := by
          refine ne_top_of_le_ne_top (measure_ne_top μ Set.univ) (iSup₂_le fun e he => ?_)
          calc ∫⁻ x, e x ∂μ ≤ ∫⁻ _, 1 ∂μ := lintegral_mono fun x => (he.2.1 x).trans (hg x)
            _ = μ Set.univ := lintegral_one
        obtain ⟨e, he⟩ := lt_iSup_iff.1 (ENNReal.half_lt_self hs0 hsfin)
        obtain ⟨hadm, he'⟩ := lt_iSup_iff.1 he
        refine ⟨e, fun _ => ⟨hadm, ?_⟩⟩
        have h2 := (ENNReal.div_le_iff (two_ne_zero) ENNReal.ofNat_ne_top).1 he'.le
        rw [mul_comm]
        exact h2
    · exact ⟨0, fun h => absurd h hg⟩
  choose E hE using hchoice
  let g : ℕ → Ω → ℝ≥0∞ := fun k => Nat.rec 1 (fun _ gk => gk - E gk) k
  have hgs : ∀ k, g (k + 1) = g k - E (g k) := fun k => rfl
  have hg1 : ∀ k, g k ≤ 1 := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [hgs]
      exact fun x => (tsub_le_self : g k x - E (g k) x ≤ g k x).trans (ih x)
  have hadm : ∀ k, Measurable (E (g k)) ∧ E (g k) ≤ g k ∧
      DD3_TestBound Ω p (μ.withDensity (E (g k))) := fun k => ((hE (g k)) (hg1 k)).1
  have hsk := fun k => ((hE (g k)) (hg1 k)).2
  have hem : ∀ k, Measurable (E (g k)) := fun k => (hadm k).1
  -- `g k + ∑_{j<k} e_j = 1`
  have hsum : ∀ k x, g k x + ∑ j ∈ Finset.range k, E (g j) x = 1 := by
    intro k
    induction k with
    | zero => intro x; simp [g]
    | succ k ih =>
      intro x
      have hle : E (g k) x ≤ g k x := (hadm k).2.1 x
      rw [Finset.sum_range_succ, hgs, Pi.sub_apply, add_comm (∑ j ∈ Finset.range k, E (g j) x),
        ← add_assoc, tsub_add_cancel_of_le hle, ih x]
  have hS1 : ∀ x, ∑' j, E (g j) x ≤ 1 := fun x =>
    ENNReal.tsum_le_of_sum_range_le fun k => le_add_self.trans (hsum k x).le
  -- the remainder lies below every `g k`
  have hRg : ∀ k x, 1 - ∑' j, E (g j) x ≤ g k x := by
    intro k x
    have hfin : ∑ j ∈ Finset.range k, E (g j) x ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans (hsum k x).le)
    have h1 : g k x = 1 - ∑ j ∈ Finset.range k, E (g j) x := by
      rw [← hsum k x, ENNReal.add_sub_cancel_right hfin]
    rw [h1]
    exact tsub_le_tsub_left (sum_le_tsum _) 1
  have hSm : Measurable fun x => ∑' j, E (g j) x := by
    simp_rw [tsum_eq_iSup_sum]
    exact .iSup fun s => s.measurable_fun_sum fun i _ => hem i
  have hRm : Measurable fun x => 1 - ∑' j, E (g j) x := measurable_const.sub hSm
  -- the chosen masses tend to zero
  have hmass : ∑' k, ∫⁻ x, E (g k) x ∂μ ≠ ⊤ := by
    rw [← lintegral_tsum fun k => (hem k).aemeasurable]
    refine ne_top_of_le_ne_top (measure_ne_top μ Set.univ) ?_
    calc ∫⁻ x, ∑' k, E (g k) x ∂μ ≤ ∫⁻ _, 1 ∂μ := lintegral_mono hS1
      _ = μ Set.univ := lintegral_one
  have hto0 : Tendsto (fun k => 2 * ∫⁻ x, E (g k) x ∂μ) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hmass)
      (a := 2) (Or.inr ENNReal.ofNat_ne_top)
    rwa [mul_zero] at h
  -- the remainder carries no mass
  have hR0 : ∫⁻ x, (1 - ∑' j, E (g j) x) ∂μ = 0 := by
    by_contra hpos
    have hRfin : ∫⁻ x, (1 - ∑' j, E (g j) x) ∂μ ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_ne_top μ Set.univ)
        ((lintegral_mono fun x => tsub_le_self).trans_eq lintegral_one)
    have : IsFiniteMeasure (μ.withDensity fun x => 1 - ∑' j, E (g j) x) :=
      isFiniteMeasure_withDensity hRfin
    obtain ⟨e', he'm, he'1, he'b⟩ := DD3_exists_piece hn hp Ω
      (μ.withDensity fun x => 1 - ∑' j, E (g j) x) fun F hF hpol =>
        withDensity_absolutelyContinuous μ _ (hμ F hF hpol)
    have hprod : (μ.withDensity fun x => 1 - ∑' j, E (g j) x).withDensity e' =
        μ.withDensity ((fun x => 1 - ∑' j, E (g j) x) * e') := (withDensity_mul μ hRm he'm).symm
    have hle : ∀ k, ∫⁻ x, ((fun x => 1 - ∑' j, E (g j) x) * e') x ∂μ ≤
        2 * ∫⁻ x, E (g k) x ∂μ := by
      intro k
      refine le_trans ?_ (hsk k)
      refine le_iSup₂_of_le (f := fun (e'' : Ω → ℝ≥0∞) (_ : Measurable e'' ∧ e'' ≤ g k ∧
        DD3_TestBound Ω p (μ.withDensity e'')) => ∫⁻ x, e'' x ∂μ)
        ((fun x => 1 - ∑' j, E (g j) x) * e') ⟨hRm.mul he'm, fun x => ?_, hprod ▸ he'b⟩ le_rfl
      exact (mul_le_of_le_one_right zero_le (he'1 x).2).trans (hRg k x)
    have hzero : ∫⁻ x, ((fun x => 1 - ∑' j, E (g j) x) * e') x ∂μ = 0 :=
      le_antisymm (ge_of_tendsto' hto0 hle) zero_le
    rw [← lintegral_withDensity_eq_lintegral_mul μ hRm he'm, lintegral_eq_zero_iff he'm] at hzero
    have huniv : (μ.withDensity fun x => 1 - ∑' j, E (g j) x) Set.univ = 0 := by
      have h := ae_iff.1 hzero
      have hset : {x : Ω | ¬ e' x = (0 : Ω → ℝ≥0∞) x} = Set.univ :=
        Set.eq_univ_of_forall fun x => (he'1 x).1.ne'
      rwa [hset] at h
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
    exact hpos huniv
  have hRae : ∀ᵐ x ∂μ, ∑' j, E (g j) x = 1 := by
    rw [lintegral_eq_zero_iff hRm] at hR0
    filter_upwards [hR0] with x hx
    exact le_antisymm (hS1 x) (tsub_eq_zero_iff_le.1 hx)
  refine ⟨fun k => E (g k), hem, fun k x => ((hadm k).2.1 x).trans (hg1 k x),
    fun k => (hadm k).2.2, ?_⟩
  rw [← withDensity_tsum hem]
  conv_lhs => rw [← withDensity_one (μ := μ)]
  refine withDensity_congr_ae ?_
  filter_upwards [hRae] with x hx
  rw [ENNReal.tsum_apply, hx]
  rfl

/-! ### Classes of smooth tests, loads, and the summation -/

/-- The classical gradient of `φ` as a vector of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def DD3_grad {n : ℕ} (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) := smoothGradient φ x

theorem DD3_hasCompactSupport_grad {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hc : HasCompactSupport φ) :
    HasCompactSupport (DD3_grad φ) :=
  (hc.fderiv (𝕜 := ℝ)).comp_left
    (g := fun L : (Fin n → ℝ) →L[ℝ] ℝ =>
      (WithLp.toLp 2 fun i => L (Pi.single i 1) : EuclideanSpace ℝ (Fin n)))
    (by ext i; simp)

/-- The class in `W^{1,p}_0(Ω)` of a smooth test `φ ∈ C^∞_c(Ω)`. -/
theorem DD3_exists_class {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (Ω : Set (Fin n → ℝ))) :
    ∃ w : zeroTraceSubspace Ω p,
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ ∧
      (fun x => WithLp.ofLp ((w : SobolevSpace Ω p).grad x))
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x i => fderiv ℝ φ x (Pi.single i 1) := by
  have hv : MemLp φ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hφ.continuous.memLp_of_hasCompactSupport hc
  have hg : MemLp (DD3_grad φ) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (continuous_smoothGradient hφ).memLp_of_hasCompactSupport (DD3_hasCompactSupport_grad hc)
  have hmem : HasWeakGradient Ω (⇑(hv.toLp φ)) (fun x i => (hg.toLp (DD3_grad φ)) x i) := by
    refine PLaplace.hasWeakGradient_congr_ae (hasWeakGradient_smooth_compactSupport hφ hc)
        hv.coeFn_toLp.symm ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    funext i
    rw [hx]
    rfl
  let z : SobolevSpace Ω p := ⟨WithLp.toLp _ (hv.toLp φ, hg.toLp (DD3_grad φ)), hmem⟩
  have hzv : z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ := hv.coeFn_toLp
  have hzg : (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x i => fderiv ℝ φ x (Pi.single i 1) := by
    filter_upwards [hg.coeFn_toLp] with x hx
    change WithLp.ofLp ((hg.toLp (DD3_grad φ)) x) = _
    rw [hx]
    rfl
  have hz : z ∈ zeroTraceSubspace Ω p :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, hφ, hc, hs, hzv, hzg⟩)
  exact ⟨⟨z, hz⟩, hzv, hzg⟩

/-- The gradient norm of a zero-trace element is at most its graph norm. -/
theorem DD3_norm_grad_le {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (w : zeroTraceSubspace Ω p) : ‖(w : SobolevSpace Ω p).grad‖ ≤ ‖w‖ :=
  WithLp.norm_snd_le _ (w : SobolevSpace Ω p).1

/-- A series of functions with summable `L¹` norms has an integrable pointwise sum. -/
theorem DD3_integrable_tsum {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : ℕ → α → ℝ}
    (hF : ∀ k, AEStronglyMeasurable (F k) μ) (hsum : ∑' k, ∫⁻ x, ‖F k x‖ₑ ∂μ ≠ ⊤) :
    Integrable (fun x => ∑' k, F k x) μ := by
  have hm : ∀ k, AEMeasurable (fun x => ‖F k x‖ₑ) μ := fun k => (hF k).eNorm
  have hlt : ∫⁻ x, ∑' k, ‖F k x‖ₑ ∂μ < ⊤ := by
    rw [lintegral_tsum hm]
    exact lt_top_iff_ne_top.2 hsum
  have hs : ∀ᵐ x ∂μ, Summable fun k => F k x := by
    refine (ae_lt_top' (AEMeasurable.tsum hm) hlt.ne).mono fun x hx => ?_
    exact Summable.of_nnnorm (tsum_enorm_ne_top_iff_summable_nnnorm.1 hx.ne)
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun N =>
    (Finset.range N).aestronglyMeasurable_fun_sum fun k _ => hF k)
    (hs.mono fun x hx => hx.hasSum.tendsto_sum_nat), ?_⟩
  exact (lintegral_mono fun x => eNorm_tsum_le_tsum_eNorm).trans_lt hlt

/-- Continuous functionals `T_k` with `|T_k w| ≤ 2^{-k} ‖w‖` sum pointwise to a continuous
functional. -/
theorem DD3_exists_tsum_dual {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (L F : ℕ → StrongDual ℝ E) (hT : ∀ k w, |L k w - F k w| ≤ (1 / 2 : ℝ) ^ k * ‖w‖) :
    ∃ S : StrongDual ℝ E, (∀ w, S w = ∑' k, (L k w - F k w)) ∧
      ∀ w, Summable fun k => L k w - F k w := by
  have hs : ∀ w, Summable fun k => L k w - F k w := fun w =>
    Summable.of_norm_bounded (summable_geometric_two.mul_right ‖w‖) fun k => by
      rw [Real.norm_eq_abs]
      exact hT k w
  let S₀ : E →ₗ[ℝ] ℝ :=
    { toFun := fun w => ∑' k, (L k w - F k w)
      map_add' := fun w w' => by
        rw [← (hs w).tsum_add (hs w')]
        congr 1
        funext k
        simp only [map_add]
        ring
      map_smul' := fun c w => by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        rw [← tsum_mul_left]
        congr 1
        funext k
        ring }
  refine ⟨S₀.mkContinuous 2 fun w => ?_, fun w => rfl, hs⟩
  exact tsum_of_norm_bounded (hasSum_geometric_two.mul_right ‖w‖) fun k => by
    rw [Real.norm_eq_abs]
    exact hT k w

/-- The masses of the pieces of a finite measure written as a countable sum are summable. -/
theorem DD3_mass_ne_top {β : Type*} [MeasurableSpace β] {μ : Measure β} [IsFiniteMeasure μ]
    {γ : ℕ → Measure β} (hsum : μ = Measure.sum γ) : ∑' k, γ k Set.univ ≠ ⊤ := by
  have hmass : ∑' k, γ k Set.univ = μ Set.univ := by
    rw [hsum, Measure.sum_apply _ MeasurableSet.univ]
  rw [hmass]
  exact measure_ne_top μ _

/-- Functions with `∫ |f_k| ≤ γ_k(X)`, for the pieces `γ_k` of a finite measure, have an integrable
pointwise sum. -/
theorem DD3_integrable_sum {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {μ : Measure β} [IsFiniteMeasure μ] {γ : ℕ → Measure β}
    (hsum : μ = Measure.sum γ) {fs : ℕ → α → ℝ} (hfs_int : ∀ k, Integrable (fs k) ν)
    (hfs1 : ∀ k, ∫ x, |fs k x| ∂ν ≤ (γ k).real Set.univ) :
    Integrable (fun x => ∑' k, fs k x) ν := by
  have hne := DD3_mass_ne_top hsum
  refine DD3_integrable_tsum (fun k => (hfs_int k).1) (ne_top_of_le_ne_top hne
    (tsum_le_tsum fun k => ?_))
  have hk : γ k Set.univ ≠ ⊤ :=
    ne_top_of_le_ne_top hne (le_tsum (f := fun k => γ k Set.univ) k)
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (hfs_int k)]
  calc ENNReal.ofReal (∫ x, ‖fs k x‖ ∂ν) ≤ ENNReal.ofReal ((γ k).real Set.univ) :=
        ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hfs1 k)
    _ = γ k Set.univ := ENNReal.ofReal_toReal hk

/-- Summation of the identities `∫ ψ dγ_k = ∫ f_k φ dν + c_k` over the pieces `γ_k` of a finite
measure `μ`, for bounded `φ`, `ψ` and `∫ |f_k| ≤ γ_k(X)`. -/
theorem DD3_tsum_identity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {μ : Measure β} [IsFiniteMeasure μ] {γ : ℕ → Measure β}
    (hsum : μ = Measure.sum γ) {fs : ℕ → α → ℝ} (hfs_int : ∀ k, Integrable (fs k) ν)
    (hfs1 : ∀ k, ∫ x, |fs k x| ∂ν ≤ (γ k).real Set.univ)
    {φ : α → ℝ} (hφm : AEStronglyMeasurable φ ν) {ψ : β → ℝ} (hψm : AEStronglyMeasurable ψ μ)
    {M : ℝ} (hM0 : 0 ≤ M) (hφM : ∀ x, ‖φ x‖ ≤ M) (hψM : ∀ y, ‖ψ y‖ ≤ M) {c : ℕ → ℝ}
    (hc : Summable c) (hpiece : ∀ k, ∫ y, ψ y ∂γ k = ∫ x, fs k x * φ x ∂ν + c k) :
    ∫ y, ψ y ∂μ = ∫ x, (∑' k, fs k x) * φ x ∂ν + ∑' k, c k := by
  have hsumm : Summable fun k => (γ k).real Set.univ :=
    ENNReal.summable_toReal (DD3_mass_ne_top hsum)
  have hint_k : ∀ k, Integrable (fun x => fs k x * φ x) ν := fun k =>
    (hfs_int k).mul_bdd hφm (Eventually.of_forall hφM)
  have hbd : ∀ k, ∫ x, ‖fs k x * φ x‖ ∂ν ≤ M * (γ k).real Set.univ := by
    intro k
    calc ∫ x, ‖fs k x * φ x‖ ∂ν ≤ ∫ x, M * |fs k x| ∂ν := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
            ((hfs_int k).abs.const_mul M) (Eventually.of_forall fun x => ?_)
          change ‖fs k x * φ x‖ ≤ M * |fs k x|
          rw [norm_mul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hφM x) (abs_nonneg _)
      _ = M * ∫ x, |fs k x| ∂ν := integral_const_mul _ _
      _ ≤ M * (γ k).real Set.univ := mul_le_mul_of_nonneg_left (hfs1 k) hM0
  have hsnorm : Summable fun k => ∫ x, ‖fs k x * φ x‖ ∂ν :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg fun x => norm_nonneg _) hbd
      (hsumm.mul_left M)
  have hsF : Summable fun k => ∫ x, fs k x * φ x ∂ν :=
    Summable.of_norm_bounded hsnorm fun k => norm_integral_le_integral_norm _
  have hfφ : ∫ x, (∑' k, fs k x) * φ x ∂ν = ∑' k, ∫ x, fs k x * φ x ∂ν := by
    simp_rw [← tsum_mul_right]
    exact (integral_tsum_of_summable_integral_norm hint_k hsnorm).symm
  have hψint : Integrable ψ (Measure.sum γ) := by
    rw [← hsum]
    exact Integrable.of_bound hψm M (Eventually.of_forall hψM)
  rw [hsum, integral_sum_measure hψint, tsum_congr hpiece, hsF.tsum_add hc, hfφ]

/-- The total variation of a finite positive measure, as a signed measure, is the measure. -/
theorem DD3_real_totalVariation {X : Type*} [MeasurableSpace X] (m : Measure X)
    [IsFiniteMeasure m] : m.toSignedMeasure.totalVariation.real Set.univ = m.real Set.univ := by
  rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure]

/-- A finite diffuse measure `μ` on the bounded open `Ω` is `f - div G` on smooth tests:
`∫ φ dμ = ∫_Ω f φ + ∫_Ω ⟨G, Dw⟩` for every test `φ` with class `w`, with `f ∈ L¹(Ω)` and
`G ∈ Lᵖ'(Ω; ℝⁿ)`. The pieces `γ_k` of the exhaustion define dual loads and admit smooth densities
`f_k` with `∫ |f_k| ≤ γ_k(Ω)` and dual errors `γ_k - f_k` of norm `≤ 2^{-k}`; the errors sum in
the dual and the sum has a divergence representation with one field `G`; `f = ∑ f_k`. -/
theorem DD3_positive {n : ℕ} [NeZero n] (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (hμ : ∀ E : Set Ω, MeasurableSet E → IsPolar p (Subtype.val '' E) → μ E = 0) :
    ∃ (f : (Fin n → ℝ) → ℝ) (G : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ)))),
      Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∀ (φ : (Fin n → ℝ) → ℝ) (w : zeroTraceSubspace Ω p),
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
        (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ →
        (fun x => WithLp.ofLp ((w : SobolevSpace Ω p).grad x))
          =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x i => fderiv ℝ φ x (Pi.single i 1)) →
        ∫ y, φ y ∂μ = (∫ x in (Ω : Set (Fin n → ℝ)), f x * φ x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), inner ℝ (G x) ((w : SobolevSpace Ω p).grad x) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hΩfin : volume (Ω : Set (Fin n → ℝ)) ≠ ⊤ := hΩ.measure_lt_top.ne
  obtain ⟨e, -, he1, heb, hsum⟩ := DD3_exhaustion hn hp Ω μ hμ
  have hfinγ : ∀ k, IsFiniteMeasure (μ.withDensity (e k)) := fun k =>
    isFiniteMeasure_withDensity (ne_top_of_le_ne_top (measure_ne_top μ Set.univ)
      ((lintegral_mono fun x => he1 k x).trans_eq lintegral_one))
  -- the dual functionals of the pieces
  have hL : ∀ k, ∃ L : StrongDual ℝ (zeroTraceSubspace Ω p),
      RepresentsOnTests Ω p (μ.withDensity (e k)) L := by
    intro k
    obtain ⟨A, hA⟩ := heb k
    obtain ⟨L, hL, -, -⟩ := Capacity.existsUnique_energyExtension hp Ω (μ.withDensity (e k)) A hA
    exact ⟨L, hL⟩
  choose L hLr using hL
  -- smooth densities with small dual errors
  have hY : ∀ k, ∃ f : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest Ω f ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), |f x| ≤ (μ.withDensity (e k)).real Set.univ ∧
      ∀ w : zeroTraceSubspace Ω p,
        |(∫ x in (Ω : Set (Fin n → ℝ)), f x * (w : SobolevSpace Ω p).value x) - L k w| ≤
          (1 / 2 : ℝ) ^ k * ‖(w : SobolevSpace Ω p).grad‖ := by
    intro k
    have hℓ : ∀ (φ : (Fin n → ℝ) → ℝ) (w : zeroTraceSubspace Ω p),
        Problem.dirichlet.IsSmoothTest Ω φ →
        (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ →
        (fun x => WithLp.ofLp ((w : SobolevSpace Ω p).grad x))
          =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x i => fderiv ℝ φ x (Pi.single i 1)) →
        L k w = ∫ᵛ x, φ x ∂<•(μ.withDensity (e k)).toSignedMeasure := by
      intro φ w hφ hv hg
      rw [VectorMeasure.integral_toSignedMeasure]
      exact hLr k φ w hφ.1 hφ.2.1 hφ.2.2 hv hg
    obtain ⟨f, hf, hf1, hf2⟩ := exists_smooth_density_of_measure_load Ω hΩ hp
      (μ.withDensity (e k)).toSignedMeasure (L k) hℓ ((1 / 2 : ℝ) ^ k) (by positivity)
    exact ⟨f, hf, hf1.trans_eq (DD3_real_totalVariation (μ.withDensity (e k))), hf2⟩
  choose fs hfs hfs1 hfs2 using hY
  -- the loads and the dual errors
  have hload : ∀ k, ∃ F : StrongDual ℝ (zeroTraceSubspace Ω p), ∀ w : zeroTraceSubspace Ω p,
      F w = ∫ x in (Ω : Set (Fin n → ℝ)), fs k x * (w : SobolevSpace Ω p).value x :=
    fun k => exists_dual_of_smooth_load hΩfin p (hfs k)
  choose F hF using hload
  have hEk : ∀ k (w : zeroTraceSubspace Ω p), |L k w - F k w| ≤ (1 / 2 : ℝ) ^ k * ‖w‖ := by
    intro k w
    rw [hF k w, abs_sub_comm]
    exact (hfs2 k w).trans (mul_le_mul_of_nonneg_left (DD3_norm_grad_le w) (by positivity))
  obtain ⟨S, hS, hsEw⟩ := @DD3_exists_tsum_dual _ _ (zeroTraceSubspace Ω p).normedSpace L F hEk
  obtain ⟨G, hG, -⟩ := exists_gradient_density_norm_eq Ω hΩ hp S
  have hfs_int : ∀ k, Integrable (fs k) (volume.restrict (Ω : Set (Fin n → ℝ))) := fun k =>
    ((hfs k).1.continuous.integrable_of_hasCompactSupport (hfs k).2.1).restrict
  refine ⟨fun x => ∑' k, fs k x, G, DD3_integrable_sum hsum hfs_int hfs1,
    fun φ w hφ hφc hφs hwv hwg => ?_⟩
  obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ.continuous
  -- each piece
  have hpiece : ∀ k, ∫ y, φ y ∂(μ.withDensity (e k)) =
      (∫ x in (Ω : Set (Fin n → ℝ)), fs k x * φ x) + (L k w - F k w) := by
    intro k
    rw [← hLr k φ w hφ hφc hφs hwv hwg, hF k w]
    have h : ∫ x in (Ω : Set (Fin n → ℝ)), fs k x * (w : SobolevSpace Ω p).value x =
        ∫ x in (Ω : Set (Fin n → ℝ)), fs k x * φ x :=
      integral_congr_ae (hwv.mono fun x hx => by simp only [hx])
    rw [h]
    ring
  have hid := DD3_tsum_identity (ψ := fun y : Ω => φ y) hsum hfs_int hfs1
    hφ.continuous.aestronglyMeasurable
    (hφ.continuous.comp continuous_subtype_val).aestronglyMeasurable
    ((norm_nonneg _).trans (hM 0)) hM (fun y => hM y) (hsEw w) hpiece
  rw [hid, ← hS w, hG w]

/-! ### Back to the statement's form -/

/-- The Euclidean inner product is the `dot` of the coordinates. -/
theorem DD3_inner_eq_dot {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    inner ℝ a b = dot (WithLp.ofLp a) (WithLp.ofLp b) := by
  rw [PiLp.inner_apply]
  unfold dot
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-- The coordinates of an `Lᵖ` field with Euclidean values form an `Lᵖ` field. -/
theorem DD3_memLp_ofLp {n : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℝ≥0∞}
    (G : Lp (EuclideanSpace ℝ (Fin n)) q μ) : MemLp (fun x => WithLp.ofLp (G x)) q μ :=
  (Lp.memLp G).of_le ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable G)) (Eventually.of_forall fun x =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => PiLp.norm_apply_le (G x) i)

/-- `x ↦ g(x) · Dφ(x)` is integrable on `Ω` of finite measure for `g ∈ Lᵖ'(Ω; ℝⁿ)` and a smooth
compactly supported `φ`. -/
theorem DD3_integrable_dot {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : volume (Ω : Set (Fin n → ℝ)) ≠ ⊤) {p : ℝ} (hp : 1 < p)
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x => dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / (p - 1)) := by
    refine ENNReal.one_le_ofReal.2 ?_
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hgi : Integrable g (volume.restrict (Ω : Set (Fin n → ℝ))) := hg.integrable hq1
  unfold dot
  refine integrable_finsetSum _ fun i _ => ?_
  have hc : Continuous fun x => fderiv ℝ φ x (Pi.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := (hφc.fderiv_apply ℝ (Pi.single i 1)).exists_bound_of_continuous hc
  have hgi_i : Integrable (fun x => g x i) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hgi.norm.mono' ((continuous_apply i).comp_aestronglyMeasurable hgi.1)
      (Eventually.of_forall fun x => norm_le_pi_norm (g x) i)
  exact hgi_i.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall hC)

/-- The signed integral against `ν` is the difference of the integrals against its Jordan
parts. -/
theorem DD3_vintegral_eq_sub {X : Type*} [MeasurableSpace X] (ν : SignedMeasure X)
    {ψ : X → ℝ} (hψ : Integrable ψ ν.totalVariation) :
    ∫ᵛ x, ψ x ∂<•ν = ∫ x, ψ x ∂ν.toJordanDecomposition.posPart -
      ∫ x, ψ x ∂ν.toJordanDecomposition.negPart := by
  have hle : ∀ m : Measure X, m ≤ ν.totalVariation → [IsFiniteMeasure m] →
      m.toSignedMeasure.Integrable ψ := by
    intro m hm _
    change Integrable ψ m.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact hψ.mono_measure hm
  have hν : ν = ν.toJordanDecomposition.posPart.toSignedMeasure -
      ν.toJordanDecomposition.negPart.toSignedMeasure :=
    ν.toSignedMeasure_toJordanDecomposition.symm
  calc ∫ᵛ x, ψ x ∂<•ν = ∫ᵛ x, ψ x ∂<•(ν.toJordanDecomposition.posPart.toSignedMeasure -
        ν.toJordanDecomposition.negPart.toSignedMeasure) := by
        rw [← hν]
    _ = _ := by
        rw [VectorMeasure.integral_sub_vectorMeasure
          (hle _ (Measure.le_add_right le_rfl)) (hle _ (Measure.le_add_left le_rfl)),
          VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]

end PLaplace.DMOP

end DD3Helpers

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.DMOP

/-- In the diffuse-to-representation direction (BGO Theorem 2.1 and DMOP Proposition 2.4), a
finite signed measure on the bounded open `Ω` whose total variation charges no
Borel set with polar image is `f - div g` on smooth tests for some `f ∈ L¹(Ω)` and
`g ∈ Lᵖ'(Ω; ℝⁿ)` (exhaustion of each Jordan part by positive dual pieces, smoothing of the
increments with summable dual errors). -/
theorem exists_representsLoad_of_diffuse {n : ℕ} (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) (ν : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hν : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → ν.totalVariation E = 0) :
    ∃ (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → (Fin n → ℝ)),
      Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
        ν.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
        Integrable (fun x => f x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        Integrable (fun x => dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•ν =
          (∫ x in (Ω : Set (Fin n → ℝ)), f x * φ x) +
            ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
  have : NeZero n := ⟨by omega⟩
  have hΩfin : volume (Ω : Set (Fin n → ℝ)) ≠ ⊤ := hΩ.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩfin
  -- the Jordan parts are diffuse
  have hP : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → ν.toJordanDecomposition.posPart E = 0 := fun E hE hpol => by
    have h := hν E hE hpol
    simp only [SignedMeasure.totalVariation, FunLike.coe_add, Pi.add_apply] at h
    exact (add_eq_zero.1 h).1
  have hN : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → ν.toJordanDecomposition.negPart E = 0 := fun E hE hpol => by
    have h := hν E hE hpol
    simp only [SignedMeasure.totalVariation, FunLike.coe_add, Pi.add_apply] at h
    exact (add_eq_zero.1 h).2
  have hfP : IsFiniteMeasure ν.toJordanDecomposition.posPart := inferInstance
  have hfN : IsFiniteMeasure ν.toJordanDecomposition.negPart := inferInstance
  obtain ⟨f₁, G₁, hf₁, h₁⟩ := @DD3_positive n _ Ω hΩ p _ hp ν.toJordanDecomposition.posPart hfP hP
  obtain ⟨f₂, G₂, hf₂, h₂⟩ := @DD3_positive n _ Ω hΩ p _ hp ν.toJordanDecomposition.negPart hfN hN
  have hg : MemLp (fun x => WithLp.ofLp (G₁ x) - WithLp.ofLp (G₂ x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := (DD3_memLp_ofLp G₁).sub (DD3_memLp_ofLp G₂)
  refine ⟨fun x => f₁ x - f₂ x, fun x => WithLp.ofLp (G₁ x) - WithLp.ofLp (G₂ x), hf₁.sub hf₂,
    hg, fun φ hφ hφc hφs => ?_⟩
  obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ.continuous
  obtain ⟨w, hwv, hwg⟩ := DD3_exists_class (p := p) hφ hφc hφs
  have e₁ := h₁ φ w hφ hφc hφs hwv hwg
  have e₂ := h₂ φ w hφ hφc hφs hwv hwg
  -- the inner products are the `dot` products with the classical gradient
  have hdot : ∀ G : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))),
      ∫ x in (Ω : Set (Fin n → ℝ)), inner ℝ (G x) ((w : SobolevSpace Ω p).grad x) =
        ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (WithLp.ofLp (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
    intro G
    refine integral_congr_ae (hwg.mono fun x hx => ?_)
    simp only [DD3_inner_eq_dot]
    exact congrArg (dot _) hx
  have hTV : Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => φ (x : Fin n → ℝ))
      ν.totalVariation :=
    Integrable.of_bound (hφ.continuous.comp continuous_subtype_val).aestronglyMeasurable M
      (Eventually.of_forall fun x => hM x)
  have hi₁ := DD3_integrable_dot hΩfin hp (DD3_memLp_ofLp G₁) hφ hφc
  have hi₂ := DD3_integrable_dot hΩfin hp (DD3_memLp_ofLp G₂) hφ hφc
  have hf₁φ : Integrable (fun x => f₁ x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hf₁.mul_bdd hφ.continuous.aestronglyMeasurable (Eventually.of_forall hM)
  have hf₂φ : Integrable (fun x => f₂ x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hf₂.mul_bdd hφ.continuous.aestronglyMeasurable (Eventually.of_forall hM)
  refine ⟨?_, (hf₁.sub hf₂).mul_bdd hφ.continuous.aestronglyMeasurable (Eventually.of_forall hM),
    DD3_integrable_dot hΩfin hp hg hφ hφc, ?_⟩
  · change Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => φ (x : Fin n → ℝ)) ν.variation
    rw [← SignedMeasure.totalVariation_eq_variation]
    exact hTV
  · have hsub1 : ∫ x in (Ω : Set (Fin n → ℝ)), (f₁ x - f₂ x) * φ x =
        (∫ x in (Ω : Set (Fin n → ℝ)), f₁ x * φ x) - ∫ x in (Ω : Set (Fin n → ℝ)), f₂ x * φ x := by
      rw [← integral_sub hf₁φ hf₂φ]
      exact integral_congr_ae (Eventually.of_forall fun x => sub_mul _ _ _)
    have hsub2 : ∫ x in (Ω : Set (Fin n → ℝ)), dot (WithLp.ofLp (G₁ x) - WithLp.ofLp (G₂ x))
        (fun i => fderiv ℝ φ x (Pi.single i 1)) =
        (∫ x in (Ω : Set (Fin n → ℝ)),
          dot (WithLp.ofLp (G₁ x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) -
        ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (WithLp.ofLp (G₂ x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
      rw [← integral_sub hi₁ hi₂]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have e₁' : ∫ x : ↥(Problem.dirichlet.carrier Ω), φ (x : Fin n → ℝ)
        ∂ν.toJordanDecomposition.posPart = (∫ x in (Ω : Set (Fin n → ℝ)), f₁ x * φ x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), inner ℝ (G₁ x) ((w : SobolevSpace Ω p).grad x) := e₁
    have e₂' : ∫ x : ↥(Problem.dirichlet.carrier Ω), φ (x : Fin n → ℝ)
        ∂ν.toJordanDecomposition.negPart = (∫ x in (Ω : Set (Fin n → ℝ)), f₂ x * φ x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), inner ℝ (G₂ x) ((w : SobolevSpace Ω p).grad x) := e₂
    beta_reduce
    rw [DD3_vintegral_eq_sub ν hTV, e₁', e₂', hsub1, hsub2, hdot G₁, hdot G₂]
    ring

end PLaplace.DMOP

end
