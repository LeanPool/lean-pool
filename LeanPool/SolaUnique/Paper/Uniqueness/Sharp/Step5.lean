/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.Tail
public import LeanPool.SolaUnique.Paper.Prelim.Strict
public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.MeasureTheory.Integral.Average

import all LeanPool.SolaUnique.Paper.Uniqueness.Sharp.Step3Aux
import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Positive
import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Variation
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.DMOP.Products.Ball
import LeanPool.SolaUnique.Library.DMOP.ReverseLevels.Tail
import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.TruncationData.LevelMeasures
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Limit
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Continuity
import Mathlib.Topology.Order.LiminfLimsup

/-! # Sharp: Step5 -/

public section

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction CompactlySupported ContDiff ZeroAtInfty

namespace PLaplace.Paper.lemSharp

private theorem one_lt_sstar {n : ℕ} {p : ℝ} (hp : 2 < p) (hpn : p < (n : ℝ)) :
    1 < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) := by
  have hn : (0 : ℝ) < n := by linarith
  rw [lt_div_iff₀ (by linarith), one_mul]
  exact (sub_lt_self _ zero_lt_one).trans (lt_mul_of_one_lt_right hn (by linarith))

private theorem sharp_grad_ae {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] {u : (Fin n → ℝ) → ℝ}
    {Du : (Fin n → ℝ) → (Fin n → ℝ)} (hu : MemSobolev Ω 1 le_rfl u Du)
    {k : ℝ} (hk : 0 < k) {w : SobolevSpace Ω p}
    (hw : w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x))) :
    (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => if |u x| < k then Du x else 0 :=
  truncation_gradient hu hk w hw

private theorem gradient_of_centered_value {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)] (w W : SobolevSpace Ω p) (c : ℝ)
    (hW : W.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => w.value x - c)) :
    (fun x => WithLp.ofLp (W.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => WithLp.ofLp (w.grad x)) := by
  obtain ⟨C, hC, hGC⟩ :=
    exists_sobolev_of_memSobolev (r := p) Fact.out (memSobolev_const Ω hΩb Fact.out c)
  have he : (w - C).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => w.value x - c) := by
    change ⇑(w.value - C.value) =ᵐ[_] _
    filter_upwards [Lp.coeFn_sub w.value C.value, hC] with x hx h'
    rw [hx, Pi.sub_apply, h']
  refine (sobolev_ofLp_grad_ae_eq (hW.trans he.symm)).trans ?_
  change (fun x => WithLp.ofLp ((w.grad - C.grad) x)) =ᵐ[_] _
  filter_upwards [Lp.coeFn_sub w.grad C.grad, hGC] with x hx h'
  rw [hx, Pi.sub_apply, WithLp.ofLp_sub, h', sub_zero]

private theorem flux_lp_at_limit {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} (hp : 2 < p) (hpn : p < (n : ℝ))
    {ν Λ : ℝ} (hν : 0 < ν) (hνΛ : ν < Λ)
    {B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hB : IsCaratheodory Ω B)
    (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    {u : (Fin n → ℝ) → ℝ} {Du : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ∀ s : ℝ, ∀ hs : 1 ≤ s, s < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) → MemSobolev Ω s hs u Du)
    {q : ℝ} (hq : 1 ≤ q) (hqn : q < (n : ℝ) / ((n : ℝ) - 1)) :
    let m := volume.restrict (Ω : Set (Fin n → ℝ))
    MemLp (fun x => B x (Du x)) (ENNReal.ofReal q) m ∧
      MemLp (fun x => B x 0) (ENNReal.ofReal q) m := by
  intro m
  have : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let r := q * (p - 1)
  have hp0 : 0 < p - 1 := by linarith
  have hr : 1 ≤ r := (show 1 ≤ p - 1 by linarith).trans (le_mul_of_one_le_left hp0.le hq)
  have hrl : r < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) := by
    simpa only [div_mul_eq_mul_div] using mul_lt_mul_of_pos_right hqn hp0
  have hG := (hu r hr hrl).2.1
  let E := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  have hE := E.comp_memLp' hG
  have hPow := hE.norm_rpow_div (q := ENNReal.ofReal (p - 1))
    (.inr (ENNReal.ofReal_pos.2 (by linarith)).ne') ENNReal.ofReal_ne_top
  have hPow' : MemLp (fun x => len (Du x) ^ (p - 1)) (ENNReal.ofReal q) m := by
    rw [ENNReal.toReal_ofReal hp0.le, ← ENNReal.ofReal_div_of_pos hp0] at hPow
    have hre : r / (p - 1) = q := mul_div_cancel_right₀ q hp0.ne'
    simpa only [hre, E, ContinuousLinearEquiv.coe_coe, Function.comp_apply, norm_symm_eq_len]
        using hPow
  have hdom := ((memLp_const (1 : ℝ)).add hPow').const_mul Λ
  refine ⟨hdom.of_le (aestronglyMeasurable_caratheodory_comp hB hG.aestronglyMeasurable) ?_,
    MemLp.of_bound (hB.1 0).aestronglyMeasurable Λ ?_⟩
  · filter_upwards [hgrowth] with x hx
    exact (norm_le_len _).trans (((hx _ 0 0).1).trans (Real.le_norm_self _))
  · filter_upwards [hgrowth] with x hx
    exact (norm_le_len _).trans (by simpa only [len_zero, Real.zero_rpow hp0.ne', add_zero,
      mul_one] using (hx 0 0 0).1)

private theorem selects_sharp {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < (n : ℝ)) {ν Λ : ℝ} (hν : 0 < ν) (hνΛ : ν < Λ)
    {B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hB : IsCaratheodory Ω B)
    (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    {u : (Fin n → ℝ) → ℝ} {Du : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ∀ s : ℝ, ∀ hs : 1 ≤ s, s < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) → MemSobolev Ω s hs u Du)
    (k : ℕ → ℝ) (hk : ∀ j, 0 < k j) (hkT : Tendsto k atTop atTop)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) (w : ℕ → SobolevSpace Ω p)
    (hw : ∀ j, (w j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => trunc (k j) (hk j) (u x) - c j)
    (hg : ∀ j, (fun x => WithLp.ofLp ((w j).grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => if |u x| < k j then Du x else 0) :
    Selects Ω hΩb p hp hpn B w u := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto c hc)
  let W := fun j x => WithLp.ofLp ((w j).grad x)
  have hWm (j : ℕ) : AEStronglyMeasurable (W j) m :=
    (memSobolev_of_sobolevSpace (w j)).2.1.aestronglyMeasurable
  have hwEv : ∀ᵐ x ∂m, ∀ᶠ j in atTop, (w j).value x - u x = -c j := by
    filter_upwards [ae_all_iff.2 hw] with x hx
    filter_upwards [hkT.eventually (eventually_ge_atTop |u x|)] with j hj
    rw [hx j, T6_trunc_eq_self (k j) (hk j) hj]
    ring
  have hgEv : ∀ᵐ x ∂m, ∀ᶠ j in atTop, W j x = Du x := by
    filter_upwards [ae_all_iff.2 hg] with x hx
    filter_upwards [hkT.eventually (eventually_gt_atTop |u x|)] with j hj
    simp only [W, hx j, ite_eq_left hj]
  refine ⟨Du, fun s hs hsl => ?_, fun q hq hql => ?_⟩
  · have H := hu s hs hsl
    have hs0 := zero_lt_one.trans_le hs
    refine ⟨H, ?_, ?_⟩
    · refine DMOP.DF4_tendsto_eLpNorm_of_dominated hs0
        (fun j x => (w j).value x - u x)
        (fun j => (Lp.aestronglyMeasurable (w j).value).sub H.1.aestronglyMeasurable)
        (fun x => |u x| + C) (H.1.abs.add (memLp_const C)) (fun j => ?_) ?_
      · filter_upwards [hw j] with x hx
        have hCJ : ‖c j‖ ≤ C := hC _ ⟨j, rfl⟩
        rw [Real.norm_eq_abs] at hCJ ⊢
        rw [hx, show trunc (k j) (hk j) (u x) - c j - u x =
          (trunc (k j) (hk j) (u x) - u x) + -c j by ring]
        exact (abs_add_le ..).trans (add_le_add (T6_abs_trunc_sub_le _ _ _)
          (by simpa only [abs_neg] using hCJ))
      · filter_upwards [hwEv] with x hx
        exact (by simpa using hc.neg : Tendsto (fun j => -c j) atTop (𝓝 0)).congr' (hx.mono fun
            _ h => h.symm)
    · refine DMOP.DF4_tendsto_eLpNorm_of_dominated hs0 (fun j x => W j x - Du x)
        (fun j => (hWm j).sub H.2.1.aestronglyMeasurable) (fun x => ‖Du x‖) H.2.1.norm (fun j =>
            ?_) ?_
      · filter_upwards [hg j] with x hx
        change ‖W j x - Du x‖ ≤ ‖Du x‖
        simpa only [W, hx] using T6_norm_ite_sub_le (|u x| < k j) (Du x)
      · filter_upwards [hgEv] with x hx
        exact tendsto_const_nhds.congr' (hx.mono fun j h => by
          dsimp only
          rw [h, sub_self])
  · obtain ⟨hBu, hB0⟩ := flux_lp_at_limit hΩb hp hpn hν hνΛ hB hgrowth hu hq hql
    have hDom := hBu.norm.add hB0.norm
    have hBm (j : ℕ) := aestronglyMeasurable_caratheodory_comp hB (hWm j)
    have hBuM := hBu.aestronglyMeasurable
    refine ⟨fun j => hDom.of_le (hBm j) ?_, hBu, ?_⟩
    · filter_upwards [hg j] with x hx
      change ‖B x (W j x)‖ ≤ ‖‖B x (Du x)‖ + ‖B x 0‖‖
      rw [show W j x = (if |u x| < k j then Du x else 0) from hx,
        Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      split_ifs
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _)
    · refine DMOP.DF4_tendsto_eLpNorm_of_dominated (zero_lt_one.trans_le hq)
        (fun j x => B x (W j x) - B x (Du x))
        (fun j => (hBm j).sub hBuM) _ hDom (fun j => ?_) ?_
      · filter_upwards [hg j] with x hx
        change ‖B x (W j x) - B x (Du x)‖ ≤ ‖B x (Du x)‖ + ‖B x 0‖
        rw [show W j x = (if |u x| < k j then Du x else 0) from hx]
        split_ifs
        · rw [sub_self, norm_zero]
          exact add_nonneg (norm_nonneg _) (norm_nonneg _)
        · exact (norm_sub_le _ _).trans_eq (add_comm _ _)
      · filter_upwards [hgEv] with x hx
        exact tendsto_const_nhds.congr' (hx.mono fun j h => by
          dsimp only
          rw [h, sub_self])

private theorem trace_of_truncations_tendsto {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (k : ℕ → ℝ) (hk : ∀ j, 0 < k j) (hkT : Tendsto k atTop atTop)
    (G : SobolevSpace Ω p) (W : ℕ → SobolevSpace Ω p)
    (hW : ∀ j, (W j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => trunc (k j) (hk j) (G.value x))) :
    Tendsto (fun j => (Submodule.Quotient.mk (W j) : SobolevSpace Ω p ⧸ zeroTraceSubspace Ω p))
      atTop (𝓝 (Submodule.Quotient.mk G)) := by
  classical
  let Z (t : ℝ) := if ht : 0 < t then (continuous_truncW (Ω := Ω) (r := p) t ht).choose G else G
  have hZ (t : ℝ) (ht : 0 < t) : IsTruncationOf t ht G (Z t) := by
    rw [show Z t = (continuous_truncW (Ω := Ω) (r := p) t ht).choose G from dite_eq_left ht]
    exact (continuous_truncW t ht).choose_spec.2 G
  have hEq (j : ℕ) : Z (k j) = W j := by
    have hv := (hZ _ (hk j)).1.trans (hW j).symm
    apply Subtype.ext
    apply WithLp.ofLp_injective
    exact Prod.ext (Lp.ext hv) (Lp.ext (sobolev_grad_ae_eq hv))
  have hWlim : Tendsto W atTop (𝓝 G) := ((tendsto_truncW G Z hZ).comp hkT).congr hEq
  exact ((zeroTraceSubspace Ω p).continuous_mkQ.tendsto G).comp hWlim

private theorem strict_of_smooth {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (α : ℕ → SignedMeasure ↥(P.carrier Ω)) (μ : SignedMeasure ↥(P.carrier Ω))
    (hlim : atTop.limsup (fun j => (α j).totalVariation univ) ≤ μ.totalVariation univ)
    (hs : ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
      Tendsto (fun j => ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(α j)) atTop
        (𝓝 (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μ))) :
    IsStrictlyConvergent P Ω hΩb α μ := by
  have := locallyCompactSpace_problemCarrier P Ω
  have hc0 (f : C₀(P.carrier Ω, ℝ)) :
      Tendsto (fun j => ∫ᵛ x, f x ∂<•(α j)) atTop (𝓝 (∫ᵛ x, f x ∂<•μ)) := by
    obtain ⟨M, hM, hMf⟩ := exists_between (measure_lt_top μ.totalVariation univ)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt (hlim.trans_lt hM))
    obtain ⟨L, hL⟩ := Radon.c0Action_bijective.1 μ
    choose T hT using fun j => Radon.c0Action_bijective.1 (α (j + N))
    have hB (j : ℕ) : ‖T j‖ ≤ M.toReal := by
      rw [Radon.norm_c0Action _ _ (hT j), measureReal_def]
      exact ENNReal.toReal_mono hMf.ne ((hN _ (Nat.le_add_left _ _)).le)
    have hD (ψ : C₀(P.carrier Ω, ℝ)) (hψ : ψ ∈ smoothTestSubmodule P Ω hΩb) :
        Tendsto (fun j => T j ψ) atTop (𝓝 (L ψ)) := by
      obtain ⟨φ, hφ, hψφ⟩ := M4_exists_of_mem P Ω hΩb hψ
      simp only [hT, hL, hψφ]
      exact (hs φ hφ).comp (tendsto_add_atTop_nat N)
    have ht := Testing.RR4_tendsto_of_dense T L hB _ (dense_smooth_testSpace P Ω hΩb) hD f
    rw [hL] at ht
    have H := ht.congr (fun j => hT j f)
    exact (tendsto_add_atTop_iff_nat N).1 H
  have hv : match P, α, μ with
      | .dirichlet, α, μ => ∀ φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ),
        Tendsto (fun j => ∫ᵛ x, φ x ∂<•(α j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•μ))
      | .neumann, α, μ => ∀ φ : C(↥(Problem.neumann.carrier Ω), ℝ),
        Tendsto (fun j => ∫ᵛ x, φ x ∂<•(α j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•μ)) := by
    cases P with
    | dirichlet =>
      intro φ
      let F : C₀(Problem.dirichlet.carrier Ω, ℝ) :=
        ⟨φ.toContinuousMap, φ.hasCompactSupport.is_zero_at_infty⟩
      exact hc0 F
    | neumann =>
      have : CompactSpace ↥(Problem.neumann.carrier Ω) :=
        isCompact_iff_compactSpace.1 hΩb.isCompact_closure
      intro φ
      exact hc0 (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty φ)
  have ht := tendsto_of_le_liminf_of_limsup_le ((lem_strict P Ω hΩb).1 α μ (by cases P <;> exact
      hv)) hlim
  cases P <;> exact ⟨hv, ht⟩

private theorem eq_test_of_ae {n : ℕ} {P : Problem} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] {v w : ↥(P.testSubmodule Ω p)}
    (h : (v : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (w : SobolevSpace Ω p).value) : v = w := by
  apply Subtype.ext
  apply Subtype.ext
  apply WithLp.ofLp_injective
  exact Prod.ext (Lp.ext h) (Lp.ext (sobolev_grad_ae_eq h))

private theorem measure_test_limit {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < (n : ℝ)) {ν Λ : ℝ} (hν : 0 < ν) (hνΛ : ν < Λ)
    {B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hB : IsCaratheodory Ω B)
    (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    {u : (Fin n → ℝ) → ℝ} {Du : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ∀ s : ℝ, ∀ hs : 1 ≤ s, s < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) → MemSobolev Ω s hs u Du)
    (k : ℕ → ℝ) (hkT : Tendsto k atTop atTop) (w : ℕ → SobolevSpace Ω p)
    (hg : ∀ j, (fun x => WithLp.ofLp ((w j).grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => if |u x| < k j then Du x else 0)
    (μ : SignedMeasure ↥(P.carrier Ω)) (α : ℕ → SignedMeasure ↥(P.carrier Ω))
    (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (Lₙ : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (hL : Tendsto Lₙ atTop (𝓝 L)) (φ : (Fin n → ℝ) → ℝ)
    (hφ : IsC1OnClosure Ω φ)
    (hD :
      let m := volume.restrict (Ω : Set (Fin n → ℝ))
      let Dφ := fun x i => fderiv ℝ φ x (Pi.single i 1)
      Integrable (fun x => dot (B x (Du x)) (Dφ x)) m ∧
      ∃ η : ↥(P.testSubmodule Ω p), (η : SobolevSpace Ω p).value =ᵐ[m] φ ∧
        (∫ x, dot (B x (Du x)) (Dφ x) ∂m) =
          (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μ) + L η)
    (hEq : ∀ j,
      let m := volume.restrict (Ω : Set (Fin n → ℝ))
      let Dφ := fun x i => fderiv ℝ φ x (Pi.single i 1)
      ∃ η : ↥(P.testSubmodule Ω p), (η : SobolevSpace Ω p).value =ᵐ[m] φ ∧
        Integrable (fun x => dot (B x (WithLp.ofLp ((w j).grad x))) (Dφ x)) m ∧
        (∫ x, dot (B x (WithLp.ofLp ((w j).grad x))) (Dφ x) ∂m) =
          (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(α j)) + Lₙ j η) :
    Tendsto (fun j => ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(α j)) atTop (𝓝 (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μ))
        := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  let Dφ := fun x i => fderiv ℝ φ x (Pi.single i 1)
  let d := fun j x => dot (B x (WithLp.ofLp ((w j).grad x))) (Dφ x)
  let b := fun x => dot (B x (Du x)) (Dφ x)
  let b₀ := fun x => dot (B x 0) (Dφ x)
  obtain ⟨hBi, η, hη, hηeq⟩ := hD
  choose ηj hηj hdi hηjeq using hEq
  have hEq' (j : ℕ) : (∫ x, d j x ∂m) = (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(α j)) + Lₙ j η := by
    rw [← eq_test_of_ae (hηj j |>.trans hη.symm)]
    exact hηjeq j
  obtain ⟨_, _, hDφ, _⟩ := smooth_test_data P Ω hΩb hφ
  have hq : (1 : ℝ) < (n : ℝ) / ((n : ℝ) - 1) := by
    rw [lt_div_iff₀ (by linarith), one_mul]
    linarith
  have hB0 := (flux_lp_at_limit hΩb hp hpn hν hνΛ hB hgrowth hu le_rfl hq).2
  have hb₀ : Integrable b₀ m := integrable_dot (by simpa only [ENNReal.ofReal_one] using hB0) hDφ
  have hl : Tendsto (fun j => ∫ x, d j x ∂m) atTop (𝓝 (∫ x, b x ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |b x| + |b₀ x|)
      (fun j => (hdi j).aestronglyMeasurable) (hBi.abs.add hb₀.abs) (fun j => ?_) ?_
    · filter_upwards [hg j] with x hx
      change ‖dot (B x (WithLp.ofLp ((w j).grad x))) (Dφ x)‖ ≤ |b x| + |b₀ x|
      rw [hx, Real.norm_eq_abs]
      split_ifs
      · exact le_add_of_nonneg_right (abs_nonneg _)
      · exact le_add_of_nonneg_left (abs_nonneg _)
    · filter_upwards [ae_all_iff.2 hg] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hkT.eventually (eventually_gt_atTop |u x|)] with j hj
      simp only [d, b, hx j, ite_eq_left hj]
  have hLη : Tendsto (fun j => Lₙ j η) atTop (𝓝 (L η)) :=
    ((ContinuousLinearMap.apply ℝ ℝ η).continuous.tendsto L).comp hL
  have H := hl.sub hLη
  rw [hηeq, add_sub_cancel_right] at H
  exact H.congr fun j => by rw [hEq' j, add_sub_cancel_right]

private theorem mean_truncations_tendsto {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} {u : (Fin n → ℝ) → ℝ}
    (hu : Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hu₀ : ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0)
    (k : ℕ → ℝ) (hk : ∀ j, 0 < k j) (hkT : Tendsto k atTop atTop)
    (w : ℕ → SobolevSpace Ω p)
    (hw : ∀ j, (w j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => trunc (k j) (hk j) (u x)) :
    Tendsto (fun j => ⨍ x in (Ω : Set (Fin n → ℝ)), (w j).value x) atTop (𝓝 0) := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have hl : Tendsto (fun j => ∫ x, (w j).value x ∂m) atTop (𝓝 (∫ x, u x ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |u x|)
      (fun _ => Lp.aestronglyMeasurable _) hu.abs (fun j => ?_) ?_
    · filter_upwards [hw j] with x hx
      rw [hx, Real.norm_eq_abs]
      exact abs_trunc_le _ _ _
    · filter_upwards [ae_all_iff.2 hw] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hkT.eventually (eventually_ge_atTop |u x|)] with j hj
      rw [hx j, T6_trunc_eq_self _ _ hj]
  simp only [average_eq, smul_eq_mul]
  have h0 : ∫ x, u x ∂m = 0 := hu₀
  simpa only [h0, mul_zero] using hl.const_mul (m.real univ)⁻¹

/-- `lem:sharp#step5`. The selected sharp truncations converge strongly
in the Sobolev and flux ranges of (select). The Neumann means tend to zero and the normalized
truncations select the same solution. The measures converge strictly, the loads converge in
the dual norm, and truncating any fixed Dirichlet lift gives convergent traces. -/
theorem step5 {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < (n : ℝ)) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (hB : IsCaratheodory Ω B)
    (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (μ : SignedMeasure ↥(P.carrier Ω)) (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (u : (Fin n → ℝ) → ℝ)
    (hsol : match P, μ, L with
      | .dirichlet, μ, L => ∃ g : TraceSpace Ω hΩb hΩL p,
          IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn B μ L g u
      | .neumann, μ, L => IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn B μ L u)
    (hmean : P = .neumann → ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0)
    (Du : (Fin n → ℝ) → (Fin n → ℝ))
    (hDu : ∀ s : ℝ, ∀ hs : 1 ≤ s, s < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) → MemSobolev Ω s hs u Du)
    (ut : (Fin n → ℝ) → ℝ)
    (hut : ∀ (k : ℝ) (hk : 0 < k) (v : SobolevSpace Ω p),
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p P Ω hΩb hΩL v (fun x => trunc k hk (ut x)))
    (μd : SignedMeasure ↥(P.carrier Ω)) (μp μm : FiniteMeasure ↥(P.carrier Ω))
    (hdec : IsCapacitaryDecomposition p P Ω hΩb μ μd μp μm)
    (k : ℕ → ℝ) (hk : ∀ j, 0 < k j) (hkT : Tendsto k atTop atTop)
    (w : ℕ → SobolevSpace Ω p)
    (hw : ∀ j, (w j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => trunc (k j) (hk j) (u x))
    (α : ℕ → SignedMeasure ↥(P.carrier Ω)) (Lk : ℝ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (hLk : Tendsto Lk atTop (𝓝 L))
    (hTv : atTop.limsup (fun j => (α j).totalVariation univ) ≤ μ.totalVariation univ)
    (hEq : ∀ (j : ℕ) (φ : (Fin n → ℝ) → ℝ), P.IsSmoothTest Ω φ →
      let m := volume.restrict (Ω : Set (Fin n → ℝ))
      let Dφ := fun x i => fderiv ℝ φ x (Pi.single i 1)
      ∃ η : ↥(P.testSubmodule Ω p), (η : SobolevSpace Ω p).value =ᵐ[m] φ ∧
        Integrable (fun x => dot (B x (WithLp.ofLp ((w j).grad x))) (Dφ x)) m ∧
        (∫ x, dot (B x (WithLp.ofLp ((w j).grad x))) (Dφ x) ∂m) =
          (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(α j)) + Lk (k j) η) :
    let m := volume.restrict (Ω : Set (Fin n → ℝ))
    let c := fun j => ⨍ x, (w j).value x ∂m
    Selects Ω hΩb p hp hpn B w u ∧
      (P = .neumann → Tendsto c atTop (𝓝 0) ∧
        ∀ W : ℕ → SobolevSpace Ω p, (∀ j, (W j).value =ᵐ[m] (fun x => (w j).value x - c j)) →
          Selects Ω hΩb p hp hpn B W u) ∧
      IsStrictlyConvergent P Ω hΩb α μ ∧ Tendsto (fun j => Lk (k j)) atTop (𝓝 L) ∧
      (P = .dirichlet → ∀ (g : TraceSpace Ω hΩb hΩL p) (G : SobolevSpace Ω p),
        Submodule.Quotient.mk G = g → ∀ W : ℕ → SobolevSpace Ω p,
        (∀ j, (W j).value =ᵐ[m] (fun x => trunc (k j) (hk j) (G.value x))) →
        Tendsto (fun j => (Submodule.Quotient.mk (W j) : TraceSpace Ω hΩb hΩL p)) atTop (𝓝 g)) := by
  intro m c
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hDu1 := hDu 1 le_rfl (one_lt_sstar hp hpn)
  have hg (j : ℕ) := sharp_grad_ae hDu1 (hk j) (hw j)
  have hL := hLk.comp hkT
  refine ⟨selects_sharp hΩb hp hpn hν hνΛ hB hgrowth hDu k hk hkT (fun _ => 0)
    tendsto_const_nhds w (fun j => by simpa only [sub_zero] using hw j) hg,
    ?_, strict_of_smooth P Ω hΩb α μ hTv ?_, hL, ?_⟩
  · intro hn
    have hc := mean_truncations_tendsto (hDu1.1.integrable (by simp)) (hmean hn) k hk hkT w hw
    refine ⟨hc, fun W hW => selects_sharp hΩb hp hpn hν hνΛ hB hgrowth hDu k hk hkT c hc W ?_ ?_⟩
    · intro j
      exact (hW j).trans ((hw j).mono (fun x hx => congrArg (· - c j) hx))
    · intro j
      exact (gradient_of_centered_value Ω hΩb (w j) (W j) (c j) (hW j)).trans (hg j)
  · intro φ hφ
    have hφ₁ : IsC1OnClosure Ω φ := by
      have hh : ContDiff ℝ ∞ φ := by
        cases P
        · exact hφ.1
        · exact hφ
      exact ⟨univ, isOpen_univ, subset_univ _, (hh.of_le (by simp)).contDiffOn⟩
    have ht := (lem_tail P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth μ L u hsol).2.2.1
      Du hDu1 ut hut μd μp μm hdec φ (by cases P; exacts [hφ, hφ₁])
    obtain ⟨hi, ⟨η, hη⟩, hηEq⟩ := ht.2.1
    exact measure_test_limit P Ω hΩb hp hpn hν hνΛ hB hgrowth hDu k hkT w hg μ α L
      (fun j => Lk (k j)) hL φ hφ₁ ⟨hi, η, hη, hηEq η hη⟩ (fun j => hEq j φ hφ)
  · intro _ g G hG W hW
    rw [← hG]
    exact trace_of_truncations_tendsto k hk hkT G W hW

end PLaplace.Paper.lemSharp

end
