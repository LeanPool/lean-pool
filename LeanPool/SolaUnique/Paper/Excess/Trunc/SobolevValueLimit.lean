/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.THyp
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
public import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
public import LeanPool.SolaUnique.Library.Sobolev.Trace.Exponents
public import LeanPool.SolaUnique.Library.Sobolev.DomainEmbedding.ZeroTrace
public import LeanPool.SolaUnique.Library.Sobolev.DomainEmbedding.MeanPoincare
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! # Trunc: Sobolev Value Limit -/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported ENNReal ContDiff

namespace PLaplace.Paper

private theorem truncLowerZeroTrace {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {s p : ℝ} [Fact (1 ≤ s)] [Fact (1 ≤ p)]
    (hsp : s ≤ p) {v : SobolevSpace Ω p} (hv : v ∈ zeroTraceSubspace Ω p)
    {w : SobolevSpace Ω s} (hw : w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v.value)
    (hg : w.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v.grad) :
    w ∈ zeroTraceSubspace Ω s := by
  have := DT3_finite hb
  rw [zeroTraceSubspace_eq_closure_span_tests] at hv
  obtain ⟨z, hz, hzl⟩ := mem_closure_iff_seq_limit.1 hv
  choose z' hval hgrad using fun j => DT3_lower hb hsp (z j)
  have hz' (j : ℕ) : z' j ∈ zeroTraceSubspace Ω s := by
    obtain ⟨φ, hφ, hc, hs, hvalφ, hgradφ⟩ := exists_smooth_of_mem_span_tests (hz j)
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨φ, hφ, hc, hs, (hval j).trans hvalφ,
        ((hgrad j).fun_comp WithLp.ofLp).trans hgradφ⟩)
  have hle := ENNReal.ofReal_le_ofReal hsp
  exact (zeroTraceSubspace_isClosed Ω s).mem_of_tendsto
    (DT3_tendsto_sobolev (DT3_tendsto_Lp hle hval hw (DT3_tendsto_value hzl))
      (DT3_tendsto_Lp hle hgrad hg (DT3_tendsto_grad hzl))) (Eventually.of_forall hz')

private theorem truncSobolevNormBound {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hc : IsConnected (Ω : Set (Fin n → ℝ))) (hL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (hn : 2 ≤ n) {s : ℝ} [Fact (1 ≤ s)] (hsn : s < n) :
    ∃ B ≥ 0, ∀ w : SobolevSpace Ω s,
      (P = Problem.dirichlet → w ∈ zeroTraceSubspace Ω s) →
      ‖w‖ ≤ B * (‖w.grad‖ + |∫ x in (Ω : Set (Fin n → ℝ)), w.value x|) := by
  have := DT3_finite hb
  let dx := volume.restrict (Ω : Set (Fin n → ℝ))
  have hs : (1 : ℝ) ≤ s := Fact.out
  have hsLp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s := Fact.out
  have hvI (w : SobolevSpace Ω s) : Integrable w.value dx := (Lp.memLp w.value).integrable hsLp
  have toNorm {C : ℝ} (hC : 0 ≤ C) (w : SobolevSpace Ω s)
      (h : eLpNorm w.value (ENNReal.ofReal s) dx ≤
        ENNReal.ofReal C * eLpNorm w.grad (ENNReal.ofReal s) dx) :
      ‖w.value‖ ≤ C * ‖w.grad‖ := by
    simp only [Lp.norm_def]
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Lp.eLpNorm_ne_top w.grad)) h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using h'
  cases P with
  | dirichlet =>
    obtain ⟨C, hC, hP⟩ := poincare_zero_boundary_domain hn Ω hb hL s hsn
    refine ⟨C + 1, by positivity, fun w hw => ?_⟩
    have h := toNorm hC.le w (hP w (hw rfl))
    have hbnd := sobolev_norm_le_add w
    nlinarith [abs_nonneg (∫ x, w.value x ∂dx),
      mul_nonneg hC.le (abs_nonneg (∫ x, w.value x ∂dx))]
  | neumann =>
    let V := (dx Set.univ).toReal
    have hV : 0 < V := by
      apply ENNReal.toReal_pos _ (measure_ne_top dx _)
      rw [Measure.restrict_apply_univ]
      exact (Ω.isOpen.measure_pos volume hc.nonempty).ne'
    obtain ⟨C, hC, hP⟩ := poincare_zero_mean_domain hn Ω hb hL s hsn hc
    let hOne : MemLp (fun _ : Fin n → ℝ => (1 : ℝ)) (ENNReal.ofReal s) dx := memLp_const _
    let B₀ := ‖hOne.toLp _‖
    refine ⟨C + 1 + B₀ / V, by positivity, fun w _ => ?_⟩
    let t := (∫ x, w.value x ∂dx) / V
    obtain ⟨z, hzv, hzg⟩ := exists_sobolev_of_memSobolev hs (memSobolev_const Ω hb hs t)
    have hgradz : z.grad = 0 := by
      apply Lp.ext
      filter_upwards [hzg, Lp.coeFn_zero (E := EuclideanSpace ℝ (Fin n))
        (p := ENNReal.ofReal s) (μ := dx)] with x hx hzero
      rw [hzero]
      exact WithLp.ofLp_injective _ hx
    have hsub : (⇑(w - z).value : (Fin n → ℝ) → ℝ) =ᵐ[dx]
        fun x => w.value x - t := by
      filter_upwards [Lp.coeFn_sub w.value z.value, hzv] with x hx hzx
      change ((w.value - z.value) x) = _
      rw [hx, Pi.sub_apply, hzx]
    have hmean : (∫ x, (w - z).value x ∂dx) = 0 := by
      rw [integral_congr_ae hsub, integral_sub (hvI w) (integrable_const _),
        integral_const, smul_eq_mul]
      change (∫ x, w.value x ∂dx) - V * ((∫ x, w.value x ∂dx) / V) = 0
      field_simp
      ring
    have hbound := toNorm hC.le (w - z) (hP _ hmean)
    change ‖w.value - z.value‖ ≤ C * ‖w.grad - z.grad‖ at hbound
    rw [hgradz, sub_zero] at hbound
    have hzLp : z.value = t • hOne.toLp _ := by
      apply Lp.ext
      filter_upwards [hzv, Lp.coeFn_smul t (hOne.toLp _), hOne.coeFn_toLp] with x hx hx' hx''
      rw [hx, hx', Pi.smul_apply, hx'', smul_eq_mul, mul_one]
    have hv : ‖w.value‖ ≤ C * ‖w.grad‖ + B₀ / V * |∫ x, w.value x ∂dx| := by
      calc
        ‖w.value‖ = ‖w.value - z.value + z.value‖ := by rw [sub_add_cancel]
        _ ≤ ‖w.value - z.value‖ + ‖z.value‖ := norm_add_le _ _
        _ ≤ _ := by
          have hzNorm : ‖z.value‖ = B₀ / V * |∫ x, w.value x ∂dx| := by
            rw [hzLp, norm_smul, Real.norm_eq_abs]
            dsimp only [t, B₀]
            rw [abs_div, abs_of_pos hV]
            ring
          rw [hzNorm]
          exact add_le_add_left hbound _
    have hbnd := sobolev_norm_le_add w
    nlinarith [norm_nonneg w.grad, abs_nonneg (∫ x, w.value x ∂dx),
      mul_nonneg (show 0 ≤ B₀ / V by positivity) (norm_nonneg w.grad),
      mul_nonneg hC.le (abs_nonneg (∫ x, w.value x ∂dx))]

private theorem truncValueIntegralTendsto {α : Type*} [MeasurableSpace α] {dx : Measure α}
    {f : ℕ → Lp ℝ 1 dx} {g : Lp ℝ 1 dx} (h : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun j => ∫ x, f j x ∂dx) atTop (𝓝 (∫ x, g x ∂dx)) := by
  have heq (v : Lp ℝ 1 dx) : (∫ x, v x ∂dx) = L1.integralCLM v := by
    rw [integral_eq _ (L1.integrable_coeFn v), L1.integral_eq, Integrable.toL1_coeFn]
  simp only [heq]
  exact (L1.integralCLM.continuous.tendsto g).comp h

/-- `lem:trunc#sobolev-value-limit`: reconstruct the Sobolev value and the Dirichlet zero trace. -/
theorem lem_trunc.sobolev_value_limit {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (u : (Fin n → ℝ) → ℝ) (hu : Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (W : ℝ → ↥(P.testSubmodule Ω p))
    (_hW : ∀ (k : ℝ) (hk : 0 < k),
      (W k : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => trunc k hk (u x))
    (hval : Tendsto (fun k : ℝ => eLpNorm (fun x => (W k : SobolevSpace Ω p).value x - u x)
      1 (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0))
    (Z : (Fin n → ℝ) → Fin n → ℝ)
    (hZ : ∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn →
      MemLp (fun x => WithLp.toLp 2 (Z x) : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
        (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Tendsto (fun k : ℝ => eLpNorm
        (fun x => (W k : SobolevSpace Ω p).grad x - WithLp.toLp 2 (Z x))
        (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0)) :
    (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn → MemSobolev Ω s hs u Z) ∧
    (P = Problem.dirichlet → ∀ (s : ℝ) [Fact (1 ≤ s)], s < sStar n p hp hpn →
      ∃ v ∈ zeroTraceSubspace Ω s, v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u) := by
  classical
  have := DT3_finite hΩb
  let dx := volume.restrict (Ω : Set (Fin n → ℝ))
  have hn : 2 ≤ n := by exact_mod_cast (hp.trans hpn).le
  have hres (s : ℝ) [Fact (1 ≤ s)] (hs : s < sStar n p hp hpn) :
      ∃ v : SobolevSpace Ω s,
        (P = Problem.dirichlet → v ∈ zeroTraceSubspace Ω s) ∧
        v.value =ᵐ[dx] u ∧ v.grad =ᵐ[dx] fun x => WithLp.toLp 2 (Z x) := by
    have hs1 : 1 ≤ s := Fact.out
    have hsp := hs.trans (sStar_spec n p hp hpn).2
    let k := fun j : ℕ => (j : ℝ) + 1
    have hk : Tendsto k atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    let V : ℕ → SobolevSpace Ω p := fun j => W (k j)
    choose v hvv hvg using fun j => DT3_lower hΩb hsp.le (V j)
    have hzero (Pdir : P = Problem.dirichlet) (j : ℕ) :
        v j ∈ zeroTraceSubspace Ω s := by
      apply truncLowerZeroTrace hΩb hsp.le (v := V j) ?_ (hvv j) (hvg j)
      have := (W (k j)).property
      simpa only [Pdir, Problem.testSubmodule] using this
    obtain ⟨hZm, hZl⟩ := hZ s hs1 hs
    let g := hZm.toLp _
    have hg : Tendsto (fun j => (v j).grad) atTop (𝓝 g) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      refine (hZl.comp hk).congr fun j => eLpNorm_congr_ae ?_
      filter_upwards [hvg j, hZm.coeFn_toLp] with x hx hx'
      simp only [Pi.sub_apply, show g x = WithLp.toLp 2 (Z x) from hx']
      exact congrArg (fun z => z - WithLp.toLp 2 (Z x)) hx.symm
    have hsLp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s := Fact.out
    let val₁ := fun j => ((Lp.memLp (v j).value).mono_exponent hsLp).toLp (⇑(v j).value)
    have huLp : MemLp u 1 dx := memLp_one_iff_integrable.2 hu
    let u₁ := huLp.toLp u
    have hv₁ (j : ℕ) : val₁ j =ᵐ[dx] (v j).value :=
      ((Lp.memLp (v j).value).mono_exponent hsLp).coeFn_toLp
    have hv : Tendsto val₁ atTop (𝓝 u₁) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      refine (hval.comp hk).congr fun j => eLpNorm_congr_ae ?_
      filter_upwards [hv₁ j, hvv j, huLp.coeFn_toLp] with x hx hx' hx''
      simp only [Pi.sub_apply, show u₁ x = u x from hx'']
      exact congrArg (fun y => y - u x) (hx.trans hx').symm
    have hi : Tendsto (fun j => ∫ x, (v j).value x ∂dx) atTop (𝓝 (∫ x, u x ∂dx)) := by
      rw [← integral_congr_ae (show u₁ =ᵐ[dx] u from huLp.coeFn_toLp)]
      exact (truncValueIntegralTendsto hv).congr
        (fun j => integral_congr_ae (hv₁ j))
    obtain ⟨B, hB, hbound⟩ := truncSobolevNormBound P Ω hΩb hΩc hΩL hn (hsp.trans hpn)
    have hcv : CauchySeq v := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      let δ := ε / (2 * (B + 1))
      have hδ : 0 < δ := by dsimp [δ]; positivity
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hg.cauchySeq δ hδ
      obtain ⟨N', hN'⟩ := Metric.cauchySeq_iff.1 hi.cauchySeq δ hδ
      refine ⟨max N N', fun i hi' j hj' => ?_⟩
      have h1 := hN i ((le_max_left _ _).trans hi') j ((le_max_left _ _).trans hj')
      have h2 := hN' i ((le_max_right _ _).trans hi') j ((le_max_right _ _).trans hj')
      rw [dist_eq_norm] at h1 h2 ⊢
      have h := hbound (v i - v j) (fun hd => (zeroTraceSubspace Ω s).sub_mem
        (hzero hd i) (hzero hd j))
      have h₃ : (∫ x, (v i - v j).value x ∂dx) =
          (∫ x, (v i).value x ∂dx) - (∫ x, (v j).value x ∂dx) := by
        change (∫ x, ((v i).value - (v j).value) x ∂dx) = _
        exact (integral_congr_ae (Lp.coeFn_sub _ _)).trans (integral_sub
          ((Lp.memLp (v i).value).integrable hsLp) ((Lp.memLp (v j).value).integrable hsLp))
      rw [h₃] at h
      change ‖v i - v j‖ ≤ B * (‖(v i).grad - (v j).grad‖ + _) at h
      refine h.trans_lt ((mul_le_mul_of_nonneg_left (add_le_add h1.le h2.le) hB).trans_lt ?_)
      dsimp [δ]
      rw [← add_div, ← mul_div_assoc]
      exact (div_lt_iff₀ (by positivity)).2 (by nlinarith)
    obtain ⟨v₀, hv₀⟩ := cauchySeq_tendsto_of_complete hcv
    let v₀₁ := ((Lp.memLp v₀.value).mono_exponent hsLp).toLp (⇑v₀.value)
    have hv₀₁ : v₀₁ =ᵐ[dx] v₀.value := ((Lp.memLp v₀.value).mono_exponent hsLp).coeFn_toLp
    have heq : v₀₁ = u₁ := tendsto_nhds_unique
      (DT3_tendsto_Lp hsLp hv₁ hv₀₁ (DT3_tendsto_value hv₀)) hv
    have heqg : v₀.grad = g := tendsto_nhds_unique (DT3_tendsto_grad hv₀) hg
    refine ⟨v₀, fun hd => (zeroTraceSubspace_isClosed Ω s).mem_of_tendsto hv₀
      (Eventually.of_forall (hzero hd)), ?_, ?_⟩
    · exact hv₀₁.symm.trans (heq ▸ huLp.coeFn_toLp)
    · rw [heqg]
      exact hZm.coeFn_toLp
  refine ⟨?_, ?_⟩
  · intro s hs hs'
    let _ : Fact (1 ≤ s) := ⟨hs⟩
    obtain ⟨v, _, hval', hgrad'⟩ := hres s hs'
    have h := memSobolev_of_sobolevSpace v
    have hgrad'' := hgrad'.fun_comp (@WithLp.ofLp 2 (Fin n → ℝ))
    exact ⟨h.1.ae_eq hval', h.2.1.ae_eq hgrad'',
      hasWeakGradient_congr_of_aeEq h.2.2 hval' hgrad''⟩
  · intro hd s _ hs
    obtain ⟨v, hzero, hv, _⟩ := hres s hs
    exact ⟨v, hzero hd, hv⟩

end PLaplace.Paper

end
