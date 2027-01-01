/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.Super.Lower
public import LeanPool.SolaUnique.Paper.Flux.Super.Step1
public import LeanPool.SolaUnique.Paper.Prelim.Potential.RepresentativeExists
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Library.Potential.ObstacleApproximation.WeakContinuity.GradientAndFluxConvergence
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.NullPreimage
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz

/-! # Super: Step2 -/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal ContDiff

namespace PLaplace.Paper

private theorem lintegral_compact_bound {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {f : ℕ → (Fin n → ℝ) → ℝ≥0∞}
    (hball : ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r → closure (euclidBall x r : Set (Fin n → ℝ)) ⊆ Q →
      (⨆ j, ∫⁻ y in (euclidBall x r : Set (Fin n → ℝ)), f j y) < ⊤)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKQ : K ⊆ (Q : Set (Fin n → ℝ))) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ j, ∫⁻ y in K, f j y ≤ M := by
  classical
  have hex (x : K) : ∃ r > 0, closure (euclidBall (x : Fin n → ℝ) r : Set (Fin n → ℝ)) ⊆ Q := by
    obtain ⟨t, ht, htQ⟩ := exists_euclidBall_sub Q.isOpen (hKQ x.property)
    refine ⟨t / 2, half_pos ht, ?_⟩
    have hc : closure (euclidBall (x : Fin n → ℝ) (t / 2) : Set (Fin n → ℝ)) ⊆
        {y | len (y - (x : Fin n → ℝ)) ≤ t / 2} :=
      closure_minimal (fun y hy => (show len (y - (x : Fin n → ℝ)) < t / 2 from hy).le)
        (isClosed_le (continuous_len_sub (x : Fin n → ℝ)) continuous_const)
    exact hc.trans fun y hy => htQ (show len (y - (x : Fin n → ℝ)) < t from
      (show len (y - (x : Fin n → ℝ)) ≤ t / 2 from hy).trans_lt (half_lt_self ht))
  choose r hr hQ using hex
  let balls (x : K) : Set (Fin n → ℝ) := euclidBall (x : Fin n → ℝ) (r x)
  have hc : K ⊆ ⋃ x, balls x := by
    intro x hx
    let y : K := ⟨x, hx⟩
    exact mem_iUnion.2 ⟨y, mem_euclidBall_self x (hr y)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover balls
    (fun x => (euclidBall (x : Fin n → ℝ) (r x)).isOpen) hc
  let M (x : s) := ⨆ j, ∫⁻ y in balls x, f j y
  have hM (x : s) : M x < ⊤ := hball (x : K) (r x) (hr x) (hQ x)
  refine ⟨∑ x : s, M x, ENNReal.sum_lt_top.mpr (fun x _ => hM x), fun j => ?_⟩
  have hs' : K ⊆ ⋃ x : s, balls x :=
    hs.trans (by
      intro y hy
      obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 hy
      exact mem_iUnion.2 ⟨⟨x, hx⟩, hxy⟩)
  exact (lintegral_mono' (Measure.restrict_mono hs' le_rfl) le_rfl).trans
    ((lintegral_iUnion_le (fun x : s => balls x) (f j)).trans (by
      rw [tsum_fintype]
      exact Finset.sum_le_sum fun x _ => le_iSup (fun j => ∫⁻ y in balls x, f j y) j))

private theorem cap_value_gradient {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {v : (Fin n → ℝ) → ℝ} {D : (Fin n → ℝ) → Fin n → ℝ}
    (hv : MemSobolevLoc Q 1 le_rfl v D) (k : ℝ) :
    MemSobolevLoc Q 1 le_rfl (fun x => min (v x) k) (fun x => if v x < k then D x else 0) := by
  refine memSobolevLoc_congr (lipschitz_comp_locJet le_rfl hv (LipschitzWith.id.min_const k))
    (fun _ _ => rfl) ?_
  filter_upwards [grad_zero_on_null_preimage le_rfl hv (Z := {k}) Real.volume_singleton] with x hx
  change deriv (fun s : ℝ => min s k) (v x) • D x = _
  rcases lt_trichotomy (v x) k with h | h | h
  · have he : (fun s : ℝ => min s k) =ᶠ[𝓝 (v x)] fun s => s := by
      filter_upwards [Iio_mem_nhds h] with s hs using min_eq_left hs.le
    rw [he.deriv_eq, deriv_id'', one_smul, ite_eq_left h]
  · simp [hx (mem_singleton_iff.mpr h)]
  · have he : (fun s : ℝ => min s k) =ᶠ[𝓝 (v x)] fun _ => k := by
      filter_upwards [Ioi_mem_nhds h] with s hs using min_eq_right hs.le
    rw [he.deriv_eq, deriv_const, zero_smul, ite_eq_right h.not_gt]

private theorem cap_limit_subsequence {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {vj : ℕ → (Fin n → ℝ) → ℝ} {v : (Fin n → ℝ) → ℝ}
    {Gj : ℕ → (Fin n → ℝ) → Fin n → ℝ} {G : (Fin n → ℝ) → Fin n → ℝ}
    (hv : Tendsto (fun j => eLpNorm (vj j - v) 1 μ) atTop (𝓝 0))
    (hG : Tendsto (fun j => eLpNorm (fun x => len (Gj j x - G x)) 1 μ) atTop (𝓝 0))
    (hGm : ∀ j, AEStronglyMeasurable (Gj j - G) μ) (k : ℝ) (hz : ∀ᵐ x ∂μ, v x = k → G x = 0) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ,
      Tendsto (fun j => if vj (σ j) x < k then Gj (σ j) x else 0)
        atTop (𝓝 (if v x < k then G x else 0)) := by
  have hG' : Tendsto (fun j => eLpNorm (Gj j - G) 1 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG
      (fun _ => zero_le) fun j => eLpNorm_mono_ae_real (hGm j)
        (Eventually.of_forall fun x => norm_le_len (Gj j x - G x))
  obtain ⟨σ, hσ, hvσ⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hv).exists_seq_tendsto_ae
  obtain ⟨τ, hτ, hGτ⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (hG'.comp hσ.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨σ ∘ τ, hσ.comp hτ, ?_⟩
  filter_upwards [hvσ, hGτ, hz] with x hx hy hz
  have hvx := hx.comp hτ.tendsto_atTop
  rcases lt_trichotomy (v x) k with h | h | h
  · rw [ite_eq_left h]
    refine hy.congr' ?_
    filter_upwards [hvx.eventually (Iio_mem_nhds h)] with j hj
    exact (ite_eq_left (show vj (σ (τ j)) x < k from hj)).symm
  · rw [ite_eq_right h.not_lt]
    have hy0 : Tendsto (fun j => Gj (σ (τ j)) x) atTop (𝓝 0) := hz h ▸ hy
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_zero_iff_norm_tendsto_zero.mp hy0) (fun _ => norm_nonneg _) (fun j => ?_)
    split_ifs <;> simp
  · rw [ite_eq_right h.not_gt]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hvx.eventually (Ioi_mem_nhds h)] with j hj
    exact (ite_eq_right (not_lt_of_ge (show k < vj (σ (τ j)) x from hj).le)).symm

/-- `lem:super#step2`: every upper cap of the limit is a local
Sobolev supersolution, and the limit admits an almost-everywhere equal superharmonic
representative. -/
theorem lem_super.step2 {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) (I : ℕ)
    (hI : 1 ≤ I) (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (hL : SatisfiesLocalFluxAssumptions Q p hp hpn b I hI mSeq vSeq)
    (hnonneg : ∀ i j, (mSeq i j).neg = 0)
    (i : Fin I) (v : (Fin n → ℝ) → ℝ) (Dv : (Fin n → ℝ) → Fin n → ℝ)
    (hv : IsLocalFluxLimit Q p hp hpn (vSeq i) v Dv) :
    (∀ k : ℝ, 0 < k → IsLocalWeakSolution Q p hp hpn b hL.1 (fun x => min (v x) k) .gt) ∧
    ∃ u : (Fin n → ℝ) → EReal, IsSuperharmonic Q p hp hpn b hL.1 u ∧
      u =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => (v x : EReal)) := by
  classical
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hs : 1 < sStar n p hp hpn := by linarith [(sStar_spec n p hp hpn).1]
  obtain ⟨ν, Λ, hb⟩ := hL.1
  have hlow := lem_super.lower Q p hp hpn b I hI mSeq vSeq hL hnonneg i v Dv hv
  obtain ⟨G, hG, hconv, hball⟩ := hv
  obtain ⟨hv1, hconv1⟩ := hconv 1 le_rfl hs
  have hcap (k : ℝ) (hk : 0 < k) :
      IsLocalWeakSolution Q p hp hpn b hL.1 (fun x => min (v x) k) .gt := by
    let Ak (j : ℕ) (x : Fin n → ℝ) := if vSeq i j x < k then G j x else 0
    let A (x : Fin n → ℝ) := if v x < k then Dv x else 0
    have hA1 := cap_value_gradient hv1 k
    have hAk j := lem_super.step1 Q p hp hpn b I hI mSeq vSeq hL hnonneg i j k hk (G j) (hG j)
    have hloc (V : TopologicalSpace.Opens (Fin n → ℝ))
        (hc : IsCompact (closure (V : Set (Fin n → ℝ))))
        (hVQ : closure (V : Set (Fin n → ℝ)) ⊆ Q) :
        MemLp (fun x => min (v x) k) (ENNReal.ofReal p) (volume.restrict (V : Set (Fin n → ℝ))) ∧
        MemLp A (ENNReal.ofReal p) (volume.restrict (V : Set (Fin n → ℝ))) ∧
        ∃ (M : ℝ≥0∞) (σ : ℕ → ℕ), M < ⊤ ∧
          (∀ j, ∫⁻ x in (V : Set (Fin n → ℝ)), ‖Ak (σ j) x‖ₑ ^ p ≤ M) ∧
          (∀ᵐ x ∂volume.restrict (V : Set (Fin n → ℝ)),
            Tendsto (fun j => Ak (σ j) x) atTop (𝓝 (A x))) := by
      let μ := volume.restrict (V : Set (Fin n → ℝ))
      have hμ : volume (V : Set (Fin n → ℝ)) ≠ ⊤ :=
        ((measure_mono subset_closure).trans_lt hc.measure_lt_top).ne
      let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hμ
      obtain ⟨C, hCj, hC⟩ := hlow _ hc hVQ
      let H := max k C + 1
      have hH : 0 < H := by dsimp [H]; linarith [le_max_left k C]
      have hHC : C < H := by dsimp [H]; linarith [le_max_right k C]
      have hkH : k < H := by dsimp [H]; linarith [le_max_left k C]
      obtain ⟨M, hM, hMbd⟩ := lintegral_compact_bound (hball H hH) hc hVQ
      have hbnd j : ∫⁻ x, ‖Ak j x‖ₑ ^ p ∂μ ≤ M := by
        have hCJ := ae_restrict_of_ae_restrict_of_subset
          (subset_closure : (V : Set (Fin n → ℝ)) ⊆ closure (V : Set (Fin n → ℝ))) (hCj j)
        refine (lintegral_mono_ae ?_).trans ((lintegral_mono'
          (Measure.restrict_mono subset_closure le_rfl) le_rfl).trans (hMbd j))
        filter_upwards [hCJ] with x hx
        have hle : len (Ak j x) ≤ len (if |vSeq i j x| < H then G j x else 0) := by
          by_cases hvk : vSeq i j x < k
          · have hlt : |vSeq i j x| < H := abs_lt.mpr
              ⟨(neg_lt_neg hHC).trans_le hx, hvk.trans hkH⟩
            simp [Ak, hvk, hlt]
          · simp [Ak, hvk, len_zero, len_nonneg]
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (norm_nonneg _) ((norm_le_len _).trans hle) hp0.le)
      have ht := hconv1 V hc hVQ
      have hz := grad_zero_on_null_preimage le_rfl hv1 (Z := {k}) Real.volume_singleton
      obtain ⟨σ, -, hσ⟩ := cap_limit_subsequence (by simpa using ht.1) (by simpa using ht.2)
        (fun j => ((hG j).2.1 V hc hVQ).aestronglyMeasurable.sub (hv1.2.1 V hc
            hVQ).aestronglyMeasurable) k
        ((ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVQ) hz).mono
          fun x hx hxk => hx (mem_singleton_iff.mpr hxk))
      have hAkmeas j : AEStronglyMeasurable (Ak j) μ :=
        ((hAk j).1.2.1 V hc hVQ).aestronglyMeasurable
      have hAm : AEStronglyMeasurable A μ := (hA1.2.1 V hc hVQ).aestronglyMeasurable
      have hAknorm j : eLpNorm (Ak j) (ENNReal.ofReal p) μ ≤ M ^ (1 / p) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
          ENNReal.ofReal_ne_top (hAkmeas j), ENNReal.toReal_ofReal hp0.le]
        exact ENNReal.rpow_le_rpow (hbnd j) (by positivity)
      have hAlp : MemLp A (ENNReal.ofReal p) μ :=
        (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.2 hp0)).2 <|
          (Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun j => hAknorm (σ j))
            (fun j => hAkmeas (σ j)) hAm hσ).trans_lt
              (ENNReal.rpow_lt_top_of_nonneg (by positivity) hM.ne)
      have hval : MemLp (fun x => min (v x) k) (ENNReal.ofReal p) μ := by
        apply MemLp.of_bound (hA1.1 V hc hVQ).aestronglyMeasurable (max k C)
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (subset_closure : (V : Set (Fin n → ℝ)) ⊆ closure (V : Set (Fin n → ℝ))) hC] with x hx
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨le_min ((neg_le_neg (le_max_right _ _)).trans hx) (by
          linarith [le_max_left k C]), (min_le_right _ _).trans (le_max_left _ _)⟩
      exact ⟨hval, hAlp, M, σ, hM, fun j => hbnd (σ j), hσ⟩
    refine ⟨A, ⟨fun V hVc hVQ => (hloc V hVc hVQ).1,
      fun V hVc hVQ => (hloc V hVc hVQ).2.1, hA1.2.2⟩, ?_⟩
    intro φ hφ hφc hφQ
    dsimp only
    intro hφ0
    obtain ⟨V, hφV, hVc, hVQ⟩ := exists_open_between_compact_and_open hφc hφQ
    obtain ⟨-, -, M, σ, hM, hbd, hσ⟩ := hloc V hVc hVQ
    have hμ : volume (V : Set (Fin n → ℝ)) ≠ ⊤ :=
      ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
    let : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) := isFiniteMeasure_restrict.2 hμ
    have hAm j := ((hAk (σ j)).1.2.1 V hVc hVQ).aestronglyMeasurable
    have hlim := OA3_fluxConv (subset_closure.trans hVQ) hμ hp1
      (zero_le_one.trans hb.2.2.2.1) hb.1 (hb.2.2.2.2.mono fun x hx z => (hx z 0 0).1)
      hAm (tendstoInMeasure_of_tendsto_ae hAm hσ) (by linarith : p - 1 < p) hM.ne
      hbd hφ hφc hφV
    exact ge_of_tendsto' hlim fun j => ((hAk (σ j)).2 φ hφ hφc hφQ hφ0).2
  exact ⟨hcap, thm_potential.representative_exists Q p hp hpn b hL.1 v
    (locallyIntegrableOn_of_memLpLoc hv1.1).aestronglyMeasurable.aemeasurable hcap⟩

end PLaplace.Paper

end
