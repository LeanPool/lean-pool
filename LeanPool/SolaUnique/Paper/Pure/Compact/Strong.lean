/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.Compact.ValueExtraction
public import LeanPool.SolaUnique.Frozen.Definitions
public import LeanPool.SolaUnique.Paper.Pure.Compact.DifferenceTest
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
import LeanPool.SolaUnique.Paper.Pure.Compact.StrongValues
import LeanPool.SolaUnique.Paper.Prelim.Coercive.FluxContinuity
import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.GradientConvergence
import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
import LeanPool.SolaUnique.Library.Classical.Vitali.Strong

/-! # Compact: Strong -/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Paper

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
variable {p : ℝ} [Fact (1 ≤ p)]

local notation "X" => (Fin n → ℝ)
local notation "W" => SobolevSpace Ω p
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "mΩ" => volume.restrict (Ω : Set X)
local notation "pr" => ENNReal.ofReal p

private theorem difference_test_grads_cauchy {Z : Type} [SeminormedAddCommGroup Z]
    (hb : Bornology.IsBounded (Ω : Set X)) (F : ℕ → X → ℝ) (G : ℕ → X → X) (u : X → ℝ)
    (hFm : ∀ j, AEStronglyMeasurable (F j) mΩ)
    (hF : ∀ᵐ x ∂mΩ, Tendsto (fun j => F j x) atTop (𝓝 (u x)))
    (L : ℕ → Z) (L₀ : Z) (hL : Tendsto L atTop (𝓝 L₀))
    (p q : ℝ) (hq : 0 < q)
    (hTest : ∀ K : Set X, IsCompact K → K ⊆ (Ω : Set X) →
      ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ (j l : ℕ) (t α : ℝ), 0 < t → 0 < α →
        mΩ (K ∩ {x | α < len (G j x - G l x)}) ≤ mΩ {x | t ≤ |F j x - F l x|} +
          ENNReal.ofReal (α ^ (-p)) * ENNReal.ofReal (C * t + c * ‖L j - L l‖ ^ q)) :
    ∀ α : ℝ, 0 < α → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ j l, N ≤ j → N ≤ l →
      mΩ {x | α < ‖G j x - G l x‖} ≤ ENNReal.ofReal δ := by
  intro α hα δ hδ
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  let ε := ENNReal.ofReal (δ / 4)
  have hε : 0 < ε := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨K, hKΩ, hKc, hKsmall⟩ :=
    Ω.isOpen.measurableSet.exists_isCompact_sdiff_lt (μ := volume) hb.measure_lt_top.ne hε.ne'
  have hKcompl : mΩ Kᶜ ≤ ε := by
    rw [Measure.restrict_apply' Ω.isOpen.measurableSet, Set.inter_comm, ← Set.sdiff_eq]
    exact hKsmall.le
  obtain ⟨C, c, hC, hc, hEst⟩ := hTest K hKc hKΩ
  let A := α ^ (-p)
  have hA : 0 ≤ A := Real.rpow_nonneg hα.le _
  have hPow : ContinuousAt (fun z : ℝ × ℝ => z.2 ^ q) (0, 0) :=
    continuousAt_snd.rpow_const (Or.inr hq.le)
  have htend : Tendsto (fun z : ℝ × ℝ => ENNReal.ofReal (A * (C * z.1 + c * z.2 ^ q)))
      (𝓝 (0, 0)) (𝓝 0) := by
    have hh : ContinuousAt (fun z : ℝ × ℝ => A * (C * z.1 + c * z.2 ^ q)) (0, 0) :=
      continuousAt_const.mul ((continuousAt_const.mul continuousAt_fst).add
        (continuousAt_const.mul hPow))
    have hzero : ENNReal.ofReal (A * (C * (0 : ℝ) + c * (0 : ℝ) ^ q)) = 0 := by
      rw [Real.zero_rpow hq.ne', mul_zero, mul_zero, zero_add, mul_zero, ENNReal.ofReal_zero]
    exact hzero ▸ ENNReal.tendsto_ofReal hh
  obtain ⟨b, hb₀, hball⟩ := Metric.eventually_nhds_iff.1 (htend.eventually_le_const hε)
  let t := b / 2
  have ht : 0 < t := half_pos hb₀
  have hLoadSmall : ∀ᶠ j in atTop, ‖L j - L₀‖ < b / 4 := by
    have h := hL.eventually (Metric.ball_mem_nhds L₀ (show 0 < b / 4 by positivity))
    simpa only [Metric.mem_ball, dist_eq_norm] using h
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hLoadSmall
  have hV := (tendstoInMeasure_iff_norm.1 (tendstoInMeasure_of_tendsto_ae hFm hF))
    (t / 2) (half_pos ht)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hV.eventually_le_const hε)
  refine ⟨max N₁ N₂, fun j l hj hl => ?_⟩
  have hj₁ := hN₁ j ((le_max_left _ _).trans hj)
  have hl₁ := hN₁ l ((le_max_left _ _).trans hl)
  have hj₂ := hN₂ j ((le_max_right _ _).trans hj)
  have hl₂ := hN₂ l ((le_max_right _ _).trans hl)
  have hLd : ‖L j - L l‖ < b := by
    have hh := norm_sub_le (L j - L₀) (L l - L₀)
    rw [sub_sub_sub_cancel_right] at hh
    linarith
  have hd : ENNReal.ofReal A * ENNReal.ofReal (C * t + c * ‖L j - L l‖ ^ q) ≤ ε := by
    rw [← ENNReal.ofReal_mul hA]
    refine hball (y := (t, ‖L j - L l‖)) ?_
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg (norm_nonneg (L j - L l)), max_lt_iff]
    exact ⟨half_lt_self hb₀, hLd⟩
  let B₁ := {x | t / 2 ≤ ‖F j x - u x‖}
  let B₂ := {x | t / 2 ≤ ‖F l x - u x‖}
  have hSmallV : mΩ {x | t ≤ |F j x - F l x|} ≤ ε + ε := by
    have hx : {x | t ≤ |F j x - F l x|} ⊆ B₁ ∪ B₂ := by
      intro x hx
      by_contra hn
      obtain ⟨h₁, h₂⟩ := not_or.mp hn
      replace h₁ : ‖F j x - u x‖ < t / 2 := lt_of_not_ge h₁
      replace h₂ : ‖F l x - u x‖ < t / 2 := lt_of_not_ge h₂
      have hh := norm_sub_le (F j x - u x) (F l x - u x)
      rw [sub_sub_sub_cancel_right, Real.norm_eq_abs] at hh
      exact (not_lt_of_ge hx) (hh.trans_lt (by linarith))
    exact (measure_mono hx).trans ((measure_union_le B₁ B₂).trans (add_le_add hj₂ hl₂))
  let C₁ := K ∩ {x | α < len (G j x - G l x)}
  have hCover : {x | α < ‖G j x - G l x‖} ⊆ C₁ ∪ Kᶜ := by
    intro x hx
    by_cases h : x ∈ K
    · exact Or.inl ⟨h, hx.trans_le (norm_le_len _)⟩
    · exact Or.inr h
  calc
    _ ≤ mΩ C₁ + mΩ Kᶜ := (measure_mono hCover).trans (measure_union_le C₁ Kᶜ)
    _ ≤ ((ε + ε) + ε) + ε :=
      add_le_add ((hEst j l t α ht hα).trans (add_le_add hSmallV hd)) hKcompl
    _ = _ := by
      dsimp only [ε]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

omit [Fact (1 ≤ p)] in
private theorem identify_strong_sobolev_limit (hb : Bornology.IsBounded (Ω : Set X))
    (s : ℝ) (hs : 1 ≤ s) (hsp : s ≤ p)
    (U : ℕ → W) (u : X → ℝ) (G : X → X)
    (hu : MemLp u (ENNReal.ofReal s) mΩ)
    (hG : MemLp (fun x => WithLp.toLp 2 (G x)) (ENNReal.ofReal s) mΩ)
    (hval : Tendsto (fun j => eLpNorm (fun x => (U j).value x - u x) (ENNReal.ofReal s) mΩ)
      atTop (𝓝 0))
    (hgrad : Tendsto (fun j => eLpNorm (fun x => (U j).grad x - WithLp.toLp 2 (G x))
      (ENNReal.ofReal s) mΩ) atTop (𝓝 0)) :
    MemSobolev Ω s hs u G := by
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  let : Fact (1 ≤ s) := ⟨hs⟩
  let sr := ENNReal.ofReal s
  let : Fact (1 ≤ sr) := ⟨ENNReal.one_le_ofReal.mpr hs⟩
  let v (j : ℕ) := ⇑(U j).value
  let g (j : ℕ) := ⇑(U j).grad
  let H := fun x => WithLp.toLp 2 (G x)
  have hsp' : sr ≤ pr := ENNReal.ofReal_le_ofReal hsp
  have hv (j : ℕ) : MemLp (v j) sr mΩ := (Lp.memLp (U j).value).mono_exponent hsp'
  have hg (j : ℕ) : MemLp (g j) sr mΩ := (Lp.memLp (U j).grad).mono_exponent hsp'
  let z (j : ℕ) := WithLp.toLp sr ((hv j).toLp (v j), (hg j).toLp (g j))
  let z₀ := WithLp.toLp sr (hu.toLp u, hG.toLp H)
  have hz (j : ℕ) : z j ∈ sobolevSubmodule Ω s := by
    change HasWeakGradient Ω (⇑((hv j).toLp (v j))) (fun x i => (hg j).toLp (g j) x i)
    refine hasWeakGradient_congr_of_aeEq (U j).property (hv j).coeFn_toLp.symm ?_
    filter_upwards [(hg j).coeFn_toLp] with x hx
    exact congrArg WithLp.ofLp hx.symm
  have hV := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' v hv u hu).2 hval
  have hG' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg H hG).2 hgrad
  have hZ : Tendsto z atTop (𝓝 z₀) :=
    ((WithLp.prod_continuous_toLp _ _ _).tendsto _).comp (hV.prodMk_nhds hG')
  have hz₀ : z₀ ∈ sobolevSubmodule Ω s :=
    (W1_isClosed_sobolevSubmodule Ω s).mem_of_tendsto hZ (Eventually.of_forall hz)
  refine ⟨hu, (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' hG, ?_⟩
  change HasWeakGradient Ω (⇑(hu.toLp u)) (fun x i => hG.toLp H x i) at hz₀
  refine hasWeakGradient_congr_of_aeEq hz₀ hu.coeFn_toLp ?_
  exact hG.coeFn_toLp.mono fun _ hx => congrArg WithLp.ofLp hx

omit [Fact (1 ≤ p)] in
private theorem strong_gradient_convergence (hb : Bornology.IsBounded (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} (U : ℕ → W) (G : X → X)
    (hW : ∀ r : ℝ, 1 ≤ r → r < sStar n p hp hpn →
      (⨆ j, eLpNorm (⇑(U j).value) (ENNReal.ofReal r) mΩ +
        eLpNorm (⇑(U j).grad) (ENNReal.ofReal r) mΩ) < ⊤)
    (hG : ∀ᵐ x ∂mΩ, Tendsto (fun j => WithLp.ofLp ((U j).grad x)) atTop (𝓝 (G x))) :
    ∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn →
      MemLp (fun x => WithLp.toLp 2 (G x)) (ENNReal.ofReal s) mΩ ∧
        Tendsto (fun j => eLpNorm (fun x => (U j).grad x - WithLp.toLp 2 (G x))
          (ENNReal.ofReal s) mΩ) atTop (𝓝 0) := by
  intro s hs hss
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  obtain ⟨r, hsr, hrs⟩ := exists_between hss
  have hr : 1 < r := hs.trans_lt hsr
  let C := ⨆ j, eLpNorm (⇑(U j).value) (ENNReal.ofReal r) mΩ +
    eLpNorm (⇑(U j).grad) (ENNReal.ofReal r) mΩ
  have hC : C < ⊤ := hW r hr.le hrs
  let ξ (j : ℕ) (x : X) := WithLp.ofLp ((U j).grad x)
  have hm (j : ℕ) : AEStronglyMeasurable (ξ j) mΩ :=
    (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable (U j).grad)
  have hFin : mΩ Set.univ < ⊤ := measure_lt_top _ _
  have hBound (j : ℕ) : eLpNorm (fun x => len (ξ j x)) (ENNReal.ofReal r) mΩ ≤
      (C.toNNReal : ENNReal) := by
    rw [ENNReal.coe_toNNReal hC.ne]
    simp only [ξ, ← norm_ofLp_eq_len]
    rw [eLpNorm_norm _ (Lp.aestronglyMeasurable _)]
    exact le_add_self.trans (le_iSup (fun i => eLpNorm (⇑(U i).value) (ENNReal.ofReal r) mΩ +
      eLpNorm (⇑(U i).grad) (ENNReal.ofReal r) mΩ) j)
  obtain ⟨-, hGm, hStrong⟩ := vec_vitali_below_exponent Ω.isOpen.measurableSet.nullMeasurableSet
    hFin ξ G hm (tendstoInMeasure_of_tendsto_ae hm hG) r hr C.toNNReal hBound s hs hsr
  let G' := fun x => WithLp.toLp 2 (G x)
  have hG'm : AEStronglyMeasurable G' mΩ :=
    (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable hGm.1
  have hn (j : ℕ) (x : X) : len (ξ j x - G x) = ‖(U j).grad x - G' x‖ := by
    rw [← norm_toLp_eq_len, WithLp.toLp_sub]
  refine ⟨?_, hStrong.congr fun j => ?_⟩
  · rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.2 (by linarith)),
      ← eLpNorm_norm _ hG'm]
    simpa only [G', norm_toLp_eq_len] using hGm.2.eLpNorm_lt_top
  · simp only [hn]
    exact eLpNorm_norm _ ((Lp.aestronglyMeasurable (U j).grad).sub hG'm)

omit [Fact (1 ≤ p)] in
private theorem strong_flux_of_gradient (hb : Bornology.IsBounded (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}
    {B : X → X → X} (hB : IsCaratheodory Ω B) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (U : ℕ → W) (G : X → X)
    (hGrad : ∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn →
      MemLp (fun x => WithLp.toLp 2 (G x)) (ENNReal.ofReal s) mΩ ∧
        Tendsto (fun j => eLpNorm (fun x => (U j).grad x - WithLp.toLp 2 (G x))
          (ENNReal.ofReal s) mΩ) atTop (𝓝 0)) :
    ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
      Tendsto (fun j => eLpNorm (fun x => len (B x (WithLp.ofLp ((U j).grad x)) - B x (G x)))
        (ENNReal.ofReal q) mΩ) atTop (𝓝 0) := by
  intro q hq hqn
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  let r := q * (p - 1)
  have hp₁ : 0 < p - 1 := by linarith
  have hr : p - 1 ≤ r := by
    exact (one_mul (p - 1)).symm.trans_le (mul_le_mul_of_nonneg_right hq hp₁.le)
  have hrs : r < sStar n p hp hpn := by
    dsimp only [r, sStar]
    rw [← div_mul_eq_mul_div]
    exact mul_lt_mul_of_pos_right hqn hp₁
  have hqr : r / (p - 1) = q := mul_div_cancel_right₀ _ hp₁.ne'
  have hMr (j : ℕ) : MemLp (⇑(U j).grad) (ENNReal.ofReal r) mΩ :=
    (Lp.memLp (U j).grad).mono_exponent
      (ENNReal.ofReal_le_ofReal (hrs.trans (sStar_spec n p hp hpn).2).le)
  obtain ⟨hG, hL⟩ := hGrad r (by linarith) hrs
  obtain ⟨hB₁, hB₂, hBlim⟩ :=
    lem_coercive.flux_continuity p hp hpn ν Λ hν hνΛ Ω B hB hg r hr (Ω : Set X)
      Set.Subset.rfl Ω.isOpen.measurableSet.nullMeasurableSet hb.measure_lt_top
      (fun j x => WithLp.ofLp ((U j).grad x)) G hMr hG hL
  rw [hqr] at hBlim hB₁ hB₂
  refine hBlim.congr fun j => ?_
  have hnorm (x : X) :
      ‖WithLp.toLp 2 (B x (WithLp.ofLp ((U j).grad x))) - WithLp.toLp 2 (B x (G x))‖ =
        len (B x (WithLp.ofLp ((U j).grad x)) - B x (G x)) := by
    rw [← WithLp.toLp_sub, norm_toLp_eq_len]
  rw [← eLpNorm_norm _ ((hB₁ j).aestronglyMeasurable.sub hB₂.aestronglyMeasurable)]
  simp only [Pi.sub_apply, hnorm]

/-- `lem:compact#strong`: one further subsequence yields both almost
everywhere limits, identifies the weak gradient, and gives both strong limits in (cp2). -/
theorem lem_compact.strong {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) (P : Problem)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hB : IsCaratheodory Ω B) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (ℒs : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (lams : ℕ → SignedMeasure ↥(P.carrier Ω))
    (hlams : ∀ j, IsEnergyMeasure P Ω hΩb p (lams j))
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, IsEnergySolutionFor P Ω hΩb hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth (lams j)
      (hlams j) (ℒs j) (U j))
    (hTV : (⨆ j, (lams j).totalVariation Set.univ) < ⊤)
    (hℒ : Tendsto ℒs atTop (𝓝 ℒ))
    (hP : match P, lams, ℒs with
      | .dirichlet, _, _ =>
          ∃ M : ℝ, ∀ j, ‖(Submodule.Quotient.mk (U j) : TraceSpace Ω hΩb hΩL p)‖ ≤ M
      | .neumann, lams, ℒs =>
          (∀ j, IsNeumannBalanced Ω hΩb p (lams j) (ℒs j)) ∧
            ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (U j).value x = 0) :
    let μΩ := volume.restrict (Ω : Set (Fin n → ℝ))
    -- the convergences of (cp2) of a sequence `V` to `u` with weak gradient `G`
    let converges (V : ℕ → SobolevSpace Ω p) (u : (Fin n → ℝ) → ℝ)
        (G : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
      (∀ᵐ x ∂μΩ, Tendsto (fun j => (V j).value x) atTop (𝓝 (u x))) ∧
      (∀ᵐ x ∂μΩ, Tendsto (fun j => WithLp.ofLp ((V j).grad x)) atTop (𝓝 (G x))) ∧
      (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
        MemSobolev Ω s hs u G ∧
        Tendsto (fun j => eLpNorm (fun x => (V j).value x - u x) (ENNReal.ofReal s) μΩ +
            eLpNorm (fun x => len (WithLp.ofLp ((V j).grad x) - G x)) (ENNReal.ofReal s) μΩ)
          atTop (𝓝 0)) ∧
      (∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
        Tendsto (fun j => eLpNorm
            (fun x => len (B x (WithLp.ofLp ((V j).grad x)) - B x (G x))) (ENNReal.ofReal q) μΩ)
          atTop (𝓝 0))
    (∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn →
      (⨆ j, eLpNorm (⇑(U j).value) (ENNReal.ofReal s) μΩ +
        eLpNorm (⇑(U j).grad) (ENNReal.ofReal s) μΩ) < ⊤) →
    (∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
      (⨆ j, eLpNorm (fun x => len (B x (WithLp.ofLp ((U j).grad x)))) (ENNReal.ofReal q) μΩ) < ⊤) →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
        converges (fun j => U (φ (ψ j))) u G := by
  intro μ converges hW hFlux φ hφ
  obtain ⟨ψ, hψ, u, -, hL1, hAE⟩ :=
    lem_compact.value_extraction Ω hΩb hΩL p hp hpn U hW φ hφ
  let V (j : ℕ) := U (φ (ψ j))
  let D (j : ℕ) (x : Fin n → ℝ) := WithLp.ofLp ((V j).grad x)
  obtain ⟨c, hc, hD⟩ := lem_compact.difference_test p hp ν hν
  have hDiff := hD hpn Ω hΩb hΩc hΩL Λ hνΛ P B hB hgrowth ℒ ℒs lams hlams U hU hTV hℒ (by cases
      P <;> exact hP) hFlux
  let : NormedSpace ℝ ↥(P.testSubmodule Ω p) := Submodule.normedSpace _
  have hL : Tendsto (fun j => ℒs (φ (ψ j))) atTop (𝓝 ℒ) :=
    hℒ.comp (hφ.comp hψ).tendsto_atTop
  have hCauchy := difference_test_grads_cauchy hΩb (fun j => ⇑(V j).value) D u
    (fun j => Lp.aestronglyMeasurable (V j).value) hAE (fun j => ℒs (φ (ψ j))) ℒ hL
    p (p / (p - 1)) (div_pos (by linarith) (by linarith)) (by
      intro K hK hKΩ
      obtain ⟨η, hη, hηc, hηs, hη01, T, -, hKT, -, hOne⟩ :=
        exists_smooth_cutoff_eq_one Ω.isOpen hK hKΩ
      obtain ⟨-, C, hC, hEst⟩ := hDiff K hK η hη hη01 (fun x hx => hOne x (hKT hx))
        (Or.inl ⟨hηc, hηs⟩)
      exact ⟨C, c, hC, hc, fun j l t α ht hα => (hEst (φ (ψ j)) (φ (ψ l)) t ht).2 α hα⟩)
  obtain ⟨σ, G, hσ, hG⟩ := DMOP.DE1_exists_subseq_ae_of_cauchy hCauchy
  let U' (j : ℕ) := V (σ j)
  have hU'a : ∀ᵐ x ∂μ, Tendsto (fun j => (U' j).value x) atTop (𝓝 (u x)) :=
    hAE.mono fun _ hx => hx.comp hσ.tendsto_atTop
  have hU'₁ : Tendsto (fun j => eLpNorm (fun x => (U' j).value x - u x) 1 μ) atTop (𝓝 0) :=
    hL1.comp hσ.tendsto_atTop
  have hU'W (s : ℝ) (hs : 1 ≤ s) (hss : s < sStar n p hp hpn) :
      (⨆ j, eLpNorm (⇑(U' j).value) (ENNReal.ofReal s) μ +
        eLpNorm (⇑(U' j).grad) (ENNReal.ofReal s) μ) < ⊤ :=
    (iSup_le fun j => le_iSup (fun i => eLpNorm (⇑(U i).value) (ENNReal.ofReal s) μ +
      eLpNorm (⇑(U i).grad) (ENNReal.ofReal s) μ) (φ (ψ (σ j)))).trans_lt (hW s hs hss)
  have hGV := strong_gradient_convergence hΩb U' G hU'W hG
  refine ⟨ψ ∘ σ, hψ.comp hσ, u, G, hU'a, hG, ?_, strong_flux_of_gradient hΩb hB hgrowth U' G hGV⟩
  intro s hs hss
  obtain ⟨hu, hVal⟩ := lem_compact.strong_values Ω hΩb p hp hpn U' u hU'W hU'₁ hU'a s hs hss
  obtain ⟨hGm, hGr⟩ := hGV s hs hss
  have hMem := identify_strong_sobolev_limit hΩb s hs (hss.trans (sStar_spec n p hp hpn).2).le
    U' u G hu hGm hVal hGr
  have hGrad : Tendsto (fun j => eLpNorm (fun x => len (WithLp.ofLp ((U' j).grad x) - G x))
      (ENNReal.ofReal s) μ) atTop (𝓝 0) := by
    refine hGr.congr fun j => ?_
    let D' := fun x => (U' j).grad x - WithLp.toLp 2 (G x)
    have hm : AEStronglyMeasurable D' μ :=
      (Lp.aestronglyMeasurable (U' j).grad).sub hGm.aestronglyMeasurable
    calc
      _ = eLpNorm (fun x => ‖D' x‖) (ENNReal.ofReal s) μ := (eLpNorm_norm D' hm).symm
      _ = _ := by
        congr 1
        funext x
        dsimp only [D']
        rw [norm_ofLp_eq_len, WithLp.ofLp_sub, WithLp.ofLp_toLp]
  refine ⟨hMem, ?_⟩
  have hh := hVal.add hGrad
  rw [zero_add] at hh
  exact hh

end PLaplace.Paper

end
