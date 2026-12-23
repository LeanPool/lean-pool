/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsEnergyDirichletSolution
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import LeanPool.SolaUnique.Paper.Prelim.Poincare
import LeanPool.SolaUnique.Library.Sobolev.TraceRange.Quotient
import LeanPool.SolaUnique.Library.Sobolev.Product.ZeroMultiplier
import LeanPool.SolaUnique.Library.Sobolev.DomainEmbedding.Rellich
import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Subsequence
import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Reflexive
import LeanPool.SolaUnique.Library.Classical.DualSeparation.SmoothLoads
import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals

/-! # Bdry E: Trace -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace PLaplace.Paper.lem_bdry_E

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
private theorem weighted_gradient_bound (hp : 0 < p) {χ : (Fin n → ℝ) → ℝ}
    (hχ : Continuous χ) (hχ0 : ∀ x, 0 ≤ χ x)
    (U : ℕ → SobolevSpace Ω p)
    (hco1 : (⨆ j, ∫⁻ x in (Ω : Set (Fin n → ℝ)),
        ENNReal.ofReal (χ x ^ p * len (WithLp.ofLp ((U j).grad x)) ^ p)) < ⊤) :
    ∃ B : ENNReal, B < ⊤ ∧ ∀ j,
      AEStronglyMeasurable (fun x => χ x • (U j).grad x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        eLpNorm (fun x => χ x • (U j).grad x) (ENNReal.ofReal p)
          (volume.restrict (Ω : Set (Fin n → ℝ))) ≤ B := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let E := fun j => ∫⁻ x, ENNReal.ofReal (χ x ^ p * len (WithLp.ofLp ((U j).grad x)) ^ p) ∂μ
  refine ⟨(⨆ j, E j) ^ p⁻¹, ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hp.le) hco1.ne, ?_⟩
  intro j
  have hm : AEStronglyMeasurable (fun x => χ x • (U j).grad x) μ :=
    hχ.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  have he : eLpNorm (fun x => χ x • (U j).grad x) (ENNReal.ofReal p) μ ^ p = E j := by
    rw [← lintegral_ofReal_norm_rpow_eq hp hm]
    apply lintegral_congr
    intro x
    rw [norm_smul, Real.norm_of_nonneg (hχ0 x), Real.mul_rpow (hχ0 x) (norm_nonneg _),
      norm_ofLp_eq_len]
  refine ⟨hm, ?_⟩
  have h := ENNReal.rpow_le_rpow (he.trans_le (le_iSup E j)) (inv_nonneg.mpr hp.le)
  rwa [ENNReal.rpow_rpow_inv hp.ne'] at h

private theorem weak_trace_limit (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (hp : 1 < p) (hpn : p < n)
    (hn : 2 ≤ n) (wJ : ℕ → ↥(zeroTraceSubspace Ω p)) {C : ℝ} (hb : ∀ j, ‖wJ j‖ ≤ C)
    (A : ℕ → SobolevSpace Ω p) {f : (Fin n → ℝ) → ℝ}
    (hA : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      Tendsto (fun j => (A j).value x) atTop (𝓝 (f x)))
    (hAw : Tendsto (fun j => A j - (wJ j : SobolevSpace Ω p)) atTop (𝓝 0)) :
    ∃ w : ↥(zeroTraceSubspace Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f := by
  have : CompleteSpace (SobolevSpace Ω p) :=
    (W1_isClosed_sobolevSubmodule Ω p).completeSpace_coe
  have : CompleteSpace ↥(zeroTraceSubspace Ω p) :=
    (zeroTraceSubspace_isClosed Ω p).completeSpace_coe
  obtain ⟨w, k, hk, hw⟩ :=
    @exists_weakly_convergent_subseq (zeroTraceSubspace Ω p) _
      (zeroTraceSubspace Ω p).normedSpace (reflexive_w1pZero Ω p hp) wJ ⟨C, hb⟩
  have hAb : ∃ C' : ℝ, ∀ j, ‖A (k j)‖ ≤ C' := by
    have hbd : Bornology.IsBounded (Set.range fun j => A j - (wJ j : SobolevSpace Ω p)) :=
      Metric.isBounded_range_of_tendsto _ hAw
    obtain ⟨C', hC'⟩ := isBounded_iff_forall_norm_le.1 hbd
    refine ⟨C' + C, fun j => ?_⟩
    calc ‖A (k j)‖ ≤ ‖A (k j) - (wJ (k j) : SobolevSpace Ω p)‖ +
        ‖(wJ (k j) : SobolevSpace Ω p)‖ := by
          simpa only [sub_add_cancel] using
            norm_add_le (A (k j) - (wJ (k j) : SobolevSpace Ω p)) (wJ (k j) : SobolevSpace Ω p)
      _ ≤ C' + C := add_le_add (hC' _ (Set.mem_range_self _)) (hb _)
  obtain ⟨l, f', hl, _, hf'ae, hLp⟩ :=
    exists_subseq_ae_all_subcritical hn Ω hΩb hΩL p hpn (A ∘ k) hAb
  have hpp : p < (n : ℝ) * p / ((n : ℝ) - p) := by
    apply (lt_div_iff₀ (sub_pos.mpr hpn)).2
    nlinarith [sq_pos_of_pos (zero_lt_one.trans hp)]
  obtain ⟨_, hf'Lp, hstrong⟩ := hLp p hp.le hpp
  have hf'eq : f' =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f := by
    filter_upwards [hA, hf'ae] with x hx hx'
    exact tendsto_nhds_unique hx' ((hx.comp hk.tendsto_atTop).comp hl.tendsto_atTop)
  let v := hf'Lp.toLp f'
  have hv : Tendsto (fun j => (A (k (l j))).value) atTop (𝓝 v) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hstrong.congr (fun j => ?_)
    apply eLpNorm_congr_ae
    filter_upwards [hf'Lp.coeFn_toLp] with x hx
    simp [v, hx, Function.comp_apply]
  let valMap := h3ValueCLM Ω p
  have hweakVal (L : StrongDual ℝ (Lp ℝ (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))))) :
      Tendsto (fun j => L ((wJ (k (l j)) : SobolevSpace Ω p).value)) atTop
        (𝓝 (L (w : SobolevSpace Ω p).value)) :=
    (hw (L.comp (valMap.comp (zeroTraceSubspace Ω p).subtypeL))).comp hl.tendsto_atTop
  have herr : Tendsto (fun j => (A (k (l j))).value -
      (wJ (k (l j)) : SobolevSpace Ω p).value) atTop (𝓝 0) := by
    have hc := (valMap.continuous.tendsto 0).comp
      ((hAw.comp hk.tendsto_atTop).comp hl.tendsto_atTop)
    change Tendsto (fun j => valMap (A (k (l j)) - (wJ (k (l j)) : SobolevSpace Ω p)))
      atTop (𝓝 (valMap 0)) at hc
    simpa only [map_sub, map_zero, H3_valueCLM_apply, valMap] using hc
  have hz : Tendsto (fun j => (wJ (k (l j)) : SobolevSpace Ω p).value) atTop (𝓝 v) := by
    simpa only [sub_sub_cancel, sub_zero] using hv.sub herr
  have hveq : (w : SobolevSpace Ω p).value = v := by
    by_contra hne
    obtain ⟨L, _, hL⟩ := exists_dual_vector ℝ ((w : SobolevSpace Ω p).value - v)
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    have he := tendsto_nhds_unique (hweakVal L) ((L.continuous.tendsto v).comp hz)
    rw [map_sub, he, sub_self] at hL
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp hL.symm))
  exact ⟨w, hveq ▸ (hf'Lp.coeFn_toLp.trans hf'eq)⟩

private theorem bounded_cutoff_products
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (hp : 2 < p) (hpn : p < n)
    {χ : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)} (hHc : Continuous H)
    (M : SobolevSpace Ω p →L[ℝ] SobolevSpace Ω p) (hM : ∀ v, IsMulOf χ H v (M v))
    (U Gs : ℕ → SobolevSpace Ω p) (G : SobolevSpace Ω p)
    (hGlim : Tendsto Gs atTop (𝓝 G))
    {A : ENNReal} (hAt : A < ⊤)
    (hA : ∀ j, eLpNorm (fun x => χ x • (U j).grad x) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) ≤ A)
    {R : ℝ} (hprod : ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      ‖(U j).value x • WithLp.toLp 2 (H x)‖ ≤ R)
    (wJ : ℕ → ↥(zeroTraceSubspace Ω p))
    (hwEq : ∀ j, (wJ j : SobolevSpace Ω p) = M (U j - Gs j)) :
    ∃ C : ℝ, ∀ j, ‖wJ j‖ ≤ C := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let P := ENNReal.ofReal p
  have hP : 1 ≤ P := by simpa [P] using ENNReal.ofReal_le_ofReal (Fact.out : 1 ≤ p)
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hΩb.measure_lt_top (μ := volume)⟩
  have hGb : ∃ Cg : ℝ, ∀ j, ‖M (Gs j)‖ ≤ Cg := by
    obtain ⟨Cg, hCg⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto
      (fun j => M (Gs j)) ((M.continuous.tendsto G).comp hGlim))
    exact ⟨Cg, fun j => hCg _ (Set.mem_range_self j)⟩
  obtain ⟨Cg, hCg⟩ := hGb
  let T := eLpNorm (fun _ : Fin n → ℝ => R) P μ
  have hT : T < ⊤ := (memLp_const (p := P) (μ := μ) R).eLpNorm_lt_top
  let S := A + T + ENNReal.ofReal Cg
  have hS : S < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hAt, hT⟩, ENNReal.ofReal_lt_top⟩
  have hgradJ (j : ℕ) :
      eLpNorm ((wJ j : SobolevSpace Ω p).grad : (Fin n → ℝ) → _) P μ ≤ S := by
    let F := fun x => χ x • (U j).grad x
    let Z := fun x => (U j).value x • WithLp.toLp 2 (H x)
    have hg : ((wJ j : SobolevSpace Ω p).grad : (Fin n → ℝ) → _) =ᵐ[μ]
        F + Z + -(⇑(M (Gs j)).grad) := by
      rw [hwEq j, map_sub]
      change (((M (U j)).grad - (M (Gs j)).grad :
        Lp (EuclideanSpace ℝ (Fin n)) P μ) : (Fin n → ℝ) → _) =ᵐ[μ] _
      filter_upwards [Lp.coeFn_sub (M (U j)).grad (M (Gs j)).grad, (hM (U j)).2] with x h₁ h₂
      apply WithLp.ofLp_injective
      rw [h₁, Pi.sub_apply, WithLp.ofLp_sub, h₂]
      simp [F, Z, sub_eq_add_neg, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg]
    have hZ : eLpNorm Z P μ ≤ T :=
      eLpNorm_mono_ae_real ((Lp.aestronglyMeasurable (U j).value).smul
        ((PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable hHc.aestronglyMeasurable)) (hprod j)
    have hGg : eLpNorm (⇑(M (Gs j)).grad) P μ ≤ ENNReal.ofReal Cg := by
      have hle : ‖(M (Gs j)).grad‖ ≤ Cg := (WithLp.norm_snd_le (x := (M (Gs j)).1)).trans (hCg j)
      have h := ENNReal.ofReal_le_ofReal hle
      rwa [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)] at h
    rw [eLpNorm_congr_ae hg]
    exact (eLpNorm_add_le hP).trans (add_le_add
      ((eLpNorm_add_le hP).trans (add_le_add (hA j) hZ))
      (by rwa [eLpNorm_neg]))
  obtain ⟨Cp, _, hCp⟩ := eq_poincare Ω hΩb hΩc hΩL p
  have hPoinc (j : ℕ) := (hCp p hp hpn le_rfl).1 _ (wJ j).2
  let C := (ENNReal.ofReal Cp * S).toReal + S.toReal
  have hwBd (j : ℕ) : ‖wJ j‖ ≤ C := by
    refine (sobolev_norm_le_add (wJ j : SobolevSpace Ω p)).trans (add_le_add ?_ ?_)
    · rw [Lp.norm_def]
      exact ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS).ne
        ((hPoinc j).trans (mul_le_mul_right (hgradJ j) _))
    · rw [Lp.norm_def]
      exact ENNReal.toReal_mono hS.ne (hgradJ j)
  exact ⟨C, hwBd⟩

/-- `lem:bdry-E#trace`: for every lift `G` of the limiting trace, there are
factor-two lifts `G_j → G`. The zero-trace products `χ(U_j-G_j)` are bounded in `W^{1,p}`,
and their limit `χ(u-G)` has zero trace. The limit belongs to `W^{1,p}` in the interior
of the level set `{χ = 1}` in `Ω`. -/
theorem trace (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (_hb : IsCenteredField Ω p hp hpn b)
    (K₀ : Set (Fin n → ℝ)) (_hK₀ : IsCompact K₀) (_hK₀Ω : K₀ ⊆ (Ω : Set (Fin n → ℝ)))
    (χ : (Fin n → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (_hχK₀ : ∃ W : Set (Fin n → ℝ), IsOpen W ∧ K₀ ⊆ W ∧ ∀ x ∈ W, χ x = 0)
    (_hχbdry : ∃ W : Set (Fin n → ℝ), IsOpen W ∧ frontier (Ω : Set (Fin n → ℝ)) ⊆ W ∧
      ∀ x ∈ W, χ x = 1)
    (α : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (_hα : ∀ j, IsEnergyMeasure Problem.dirichlet Ω hΩb p (α j))
    (_hαK₀ : ∀ j, (α j).totalVariation {x | (x : Fin n → ℝ) ∉ K₀} = 0)
    (_hαbd : (⨆ j, (α j).totalVariation Set.univ) < ⊤)
    (gs : ℕ → TraceSpace Ω hΩb hΩL p) (_hgs : Bornology.IsBounded (Set.range gs))
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, IsEnergyDirichletSolution Ω hΩb hΩL p b (α j) 0 (gs j) (U j))
    (hD : ∃ A : ℝ, ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      x ∈ closure (Ω : Set (Fin n → ℝ)) ∩ tsupport (fderiv ℝ χ) → |(U j).value x| ≤ A)
    (hco1 : (⨆ j, ∫⁻ x in (Ω : Set (Fin n → ℝ)),
        ENNReal.ofReal (χ x ^ p * len (WithLp.ofLp ((U j).grad x)) ^ p)) < ⊤)
    (g : TraceSpace Ω hΩb hΩL p) (hgs_lim : Tendsto gs atTop (𝓝 g))
    (u : (Fin n → ℝ) → ℝ) (Gu : (Fin n → ℝ) → (Fin n → ℝ)) (hGu : HasWeakGradient Ω u Gu)
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      Tendsto (fun j => (U j).value x) atTop (𝓝 (u x)))
    (hgrad : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      Tendsto (fun j => WithLp.ofLp ((U j).grad x)) atTop (𝓝 (Gu x))) :
    (∀ G : SobolevSpace Ω p, Submodule.Quotient.mk G = g →
      ∃ (Gs : ℕ → SobolevSpace Ω p) (wJ : ℕ → ↥(zeroTraceSubspace Ω p)) (C : ℝ),
        (∀ j, Submodule.Quotient.mk (Gs j) = gs j ∧ ‖Gs j - G‖ ≤ 2 * ‖gs j - g‖) ∧
        Tendsto Gs atTop (𝓝 G) ∧
        (∀ j, ‖wJ j‖ ≤ C ∧
          (wJ j : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            fun x => χ x * ((U j).value x - (Gs j).value x)) ∧
        ∃ w : ↥(zeroTraceSubspace Ω p),
          (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            fun x => χ x * (u x - G.value x)) ∧
      MemSobolev ⟨interior {x | x ∈ (Ω : Set (Fin n → ℝ)) ∧ χ x = 1}, isOpen_interior⟩
        p Fact.out u Gu := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let P := ENNReal.ofReal p
  have hp' : 1 < p := one_lt_two.trans hp
  have hn : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hΩb.measure_lt_top (μ := volume)⟩
  let H := fun (x : Fin n → ℝ) (i : Fin n) => fderiv ℝ χ x (Pi.single i 1)
  have hHc : Continuous H :=
    continuous_pi fun i => (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨B, hB⟩ := hΩb.isCompact_closure.bddAbove_image
    (continuous_len.comp hHc).continuousOn
  have hBH x (hx : x ∈ (Ω : Set (Fin n → ℝ))) : len (H x) ≤ max B 0 :=
    (hB ⟨x, subset_closure hx, rfl⟩).trans (le_max_left _ _)
  have hH : MemLp H ⊤ μ := by
    refine memLp_top_of_bound hHc.aestronglyMeasurable (max B 0) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact (norm_le_len _).trans (hBH x hx)
  have hχm : MemLp χ ⊤ μ := memLp_top_of_bound hχ.continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hχ01 x).1]; exact (hχ01 x).2)
  obtain ⟨M, hM, -⟩ := exists_mul_w1infty (r := p) hχm hH (hasWeakGradient_of_contDiff hχ)
  obtain ⟨A, hAt, hA⟩ :=
    weighted_gradient_bound (zero_lt_one.trans hp') hχ.continuous (fun x => (hχ01 x).1) U hco1
  obtain ⟨D, hD⟩ := hD
  let R := max D 0 * max B 0
  have hprod (j : ℕ) :
      ∀ᵐ x ∂μ, ‖(U j).value x • WithLp.toLp 2 (H x)‖ ≤ R := by
    filter_upwards [hD j, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    by_cases hs : x ∈ tsupport (fderiv ℝ χ)
    · rw [norm_smul, norm_toLp_eq_len, Real.norm_eq_abs]
      exact mul_le_mul ((hx ⟨subset_closure hxΩ, hs⟩).trans (le_max_left _ _))
        (hBH x hxΩ) (len_nonneg _) (le_max_right _ _)
    · have hzero : H x = 0 := by
        funext i
        simp [H, image_eq_zero_of_notMem_tsupport hs]
      simp only [hzero, WithLp.toLp_zero, smul_zero, norm_zero]
      exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have hlifts (G : SobolevSpace Ω p) (hG : Submodule.Quotient.mk G = g) : ∃
      (Gs : ℕ → SobolevSpace Ω p) (wJ : ℕ → ↥(zeroTraceSubspace Ω p)) (C : ℝ),
        (∀ j, Submodule.Quotient.mk (Gs j) = gs j ∧ ‖Gs j - G‖ ≤ 2 * ‖gs j - g‖) ∧
        Tendsto Gs atTop (𝓝 G) ∧
        (∀ j, ‖wJ j‖ ≤ C ∧ (wJ j : SobolevSpace Ω p).value =ᵐ[μ]
          fun x => χ x * ((U j).value x - (Gs j).value x)) ∧
        ∃ w : ↥(zeroTraceSubspace Ω p), (w : SobolevSpace Ω p).value =ᵐ[μ]
          fun x => χ x * (u x - G.value x) := by
    obtain ⟨Gs, hGs, hGlim⟩ := exists_lifts_tendsto hn Ω hΩb hΩL p hp' g gs hgs_lim G hG
    let wJ (j : ℕ) : ↥(zeroTraceSubspace Ω p) :=
      ⟨M (U j - Gs j), P5_map_mem M (fun v => (hM v).1) (by
        apply (Submodule.Quotient.mk_eq_zero _).1
        rw [Submodule.Quotient.mk_sub, (hU j).2, (hGs j).1, sub_self])⟩
    have hval (V W : SobolevSpace Ω p) :
        (M (V - W)).value =ᵐ[μ] fun x => χ x * (V.value x - W.value x) := by
      have he : (V - W).value = V.value - W.value := map_sub (h3ValueCLM Ω p) _ _
      filter_upwards [(hM (V - W)).1, Lp.coeFn_sub V.value W.value] with x hx hx'
      rw [hx, he, Pi.sub_apply] at *
      rw [hx']
    obtain ⟨C, hwBd⟩ := bounded_cutoff_products hΩb hΩc hΩL hp hpn hHc M hM U Gs G hGlim
      hAt (fun j => (hA j).2) hprod wJ (fun _ => rfl)
    let V := fun j => M (U j - G)
    have hV : ∀ᵐ x ∂μ, Tendsto (fun j => (V j).value x) atTop
        (𝓝 (χ x * (u x - G.value x))) := by
      filter_upwards [hu, ae_all_iff.2 (fun j => hval (U j) G)] with x hx hx'
      exact ((hx.sub_const _).const_mul _).congr (fun j => (hx' j).symm)
    have hVw : Tendsto (fun j => V j - (wJ j : SobolevSpace Ω p)) atTop (𝓝 0) := by
      have e : ∀ j, V j - (wJ j : SobolevSpace Ω p) = M (Gs j - G) := by
        intro j
        simp only [V, wJ, ← map_sub]
        congr 1
        abel
      simp only [e]
      have ht : Tendsto (fun j => Gs j - G) atTop (𝓝 0) := by
        simpa only [sub_self] using hGlim.sub (tendsto_const_nhds (x := G))
      have h := (M.continuous.tendsto 0).comp ht
      change Tendsto (fun j => M (Gs j - G)) atTop (𝓝 (M 0)) at h
      simpa only [map_zero] using h
    exact ⟨Gs, wJ, C, hGs, hGlim, fun j => ⟨hwBd j, hval (U j) (Gs j)⟩,
      weak_trace_limit hΩb hΩL hp' hpn hn wJ hwBd V hV hVw⟩
  refine ⟨hlifts, ?_⟩
  obtain ⟨G, hG, _⟩ := exists_lift_le_two hn Ω hΩb hΩL p hp' g
  obtain ⟨_, _, _, _, _, _, w, hw⟩ := hlifts G hG
  let I : TopologicalSpace.Opens (Fin n → ℝ) :=
    ⟨interior {x | x ∈ (Ω : Set (Fin n → ℝ)) ∧ χ x = 1}, isOpen_interior⟩
  have hI : (I : Set (Fin n → ℝ)) ⊆ {x | x ∈ (Ω : Set (Fin n → ℝ)) ∧ χ x = 1} :=
    interior_subset
  have hμI : volume.restrict (I : Set (Fin n → ℝ)) ≤ μ :=
    Measure.restrict_mono (fun _ hx => (hI hx).1) le_rfl
  have hiu : MemLp u P (volume.restrict (I : Set (Fin n → ℝ))) := by
    refine (memLp_congr_ae ?_).1
      (((Lp.memLp (w : SobolevSpace Ω p).value).add (Lp.memLp G.value)).mono_measure hμI)
    filter_upwards [ae_mono hμI hw, ae_restrict_mem I.isOpen.measurableSet] with x hx hxI
    rw [Pi.add_apply, hx, (hI hxI).2, one_mul, sub_add_cancel]
  let Ugrad := fun j x => χ x • (U j).grad x
  let ugrad := fun x => χ x • WithLp.toLp 2 (Gu x)
  have hga : ∀ᵐ x ∂μ, Tendsto (fun j => Ugrad j x) atTop (𝓝 (ugrad x)) := by
    filter_upwards [hgrad] with x hx
    have ht := ((PiLp.continuous_toLp 2 _).tendsto (Gu x)).comp hx
    exact ht.const_smul _
  have hgLp : MemLp ugrad P μ := (eLpNorm_le_of_tendstoInMeasure
    (Eventually.of_forall fun j => (hA j).2) (tendstoInMeasure_of_tendsto_ae
      (fun j => (hA j).1) hga) (fun j => (hA j).1)).trans_lt hAt
  have hgI : MemLp Gu P (volume.restrict (I : Set (Fin n → ℝ))) := by
    refine (memLp_congr_ae ?_).1 ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp'
      (hgLp.mono_measure hμI))
    filter_upwards [ae_restrict_mem I.isOpen.measurableSet] with x hx
    simp only [Function.comp_apply, ugrad, (hI hx).2, one_smul]
    rfl
  exact ⟨hiu, hgI, hasWeakGradient_mono hGu (fun _ hx => (hI hx).1)⟩

end PLaplace.Paper.lem_bdry_E

end
