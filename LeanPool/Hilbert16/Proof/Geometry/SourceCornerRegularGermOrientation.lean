/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SourceCornerRegularGerms
public import LeanPool.Hilbert16.Proof.Geometry.SourceCornerNominalSides
public import LeanPool.Hilbert16.Proof.Geometry.NominalDomainInvariance
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Nominal orientation of regular germs on supplied corner faces

Source: manuscript §2.4, lines 269–274.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16
open HostSourceFamily HostSectionGaps HostCyclicPassage

/-- Source-domain preservation and the three local interior sides imply positive
slopes for both regular germs. Only the nominal parameter is used.

Source: manuscript §2.4, lines 269–274. DAG: G11_SourceCornerRegularGermOrientation.
Proof: restrict smoothness to the nominal parameter slice. Incoming positive section
inputs are interior by hypothesis, and remain interior until they reach the chart
face, where the incoming-side lemma gives positive output. Positive outgoing face
inputs are interior by the outgoing-side lemma; domain preservation puts their
section endpoints in the interior, so the section-side lemma gives positive output.
Both maps vanish at zero. Their right slopes are thus nonnegative in the limit.
The supplied nonzero derivatives make both inequalities strict. -/
theorem sourceCornerRegularGermOrientation {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (hinward : ∀ j, ∀ t ∈ Ioo (0 : ℝ) (D₀.localData j).crossSection.radius,
      finTwoArrowEquiv ℝ ((D₀.localData j).crossSection.parametrization t) ∈
        ChebyshevData.domain s) (k : Edge s)
    (C : HostNominalSaddleChartData D₀ k)
    (hin : ∀ a ∈ Ioo 0 C.radius, C.H 0 (a, 0) ∈
      edgePoint d (previous k) '' Ioo (D₀.incomingCut (previous k)) 1)
    (hout : ∀ b ∈ Ioo 0 C.radius, C.H 0 (0, b) ∈
      edgePoint d k '' Ioo 0 (D₀.outgoingCut k))
    (u v : ℝ) (hu : u ∈ Ioo 0 C.radius) (hv : v ∈ Ioo 0 C.radius)
    (P : SourceCornerRegularGerms D₀ k C u v) :
    0 < deriv (P.incoming 0) 0 ∧ 0 < deriv (P.outgoing 0) 0 := by
  obtain ⟨hins, houts, hsecs⟩ :=
    sourceCornerNominalSides d T hT D₀ hinward k C hin hout u v hu hv
  have hinDiff : DifferentiableAt ℝ (P.incoming 0) 0 :=
    ((P.incoming_smooth.contDiffAt (P.open_A.mem_nhds P.zero_A)).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have houtDiff : DifferentiableAt ℝ (P.outgoing 0) 0 :=
    ((P.outgoing_smooth.contDiffAt (P.open_B.mem_nhds P.zero_B)).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hA : ∀ᶠ x in 𝓝 (0 : ℝ), ((0 : Parameters s), x) ∈ P.A :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually
      (P.open_A.mem_nhds P.zero_A)
  have hB : ∀ᶠ y in 𝓝 (0 : ℝ), ((0 : Parameters s), y) ∈ P.B :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually
      (P.open_B.mem_nhds P.zero_B)
  have hinSide : ∀ᶠ x in 𝓝 (0 : ℝ),
      finTwoArrowEquiv ℝ (C.H 0 (u, P.incoming 0 x)) ∈ ChebyshevData.domain s →
        0 < P.incoming 0 x :=
    hinDiff.continuousAt.eventually (by simpa only [P.incoming_zero] using hins)
  have houtSide : ∀ᶠ y in 𝓝 (0 : ℝ),
      finTwoArrowEquiv ℝ ((D₀.localData k).crossSection.parametrization
        (P.outgoing 0 y)) ∈ ChebyshevData.domain s → 0 < P.outgoing 0 y :=
    houtDiff.continuousAt.eventually (by simpa only [P.outgoing_zero] using hsecs)
  have hinPos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < P.incoming 0 x := by
    filter_upwards [hA.filter_mono nhdsWithin_le_nhds,
      hinSide.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      (eventually_lt_nhds (D₀.localData (previous k)).crossSection.radius_pos).filter_mono
        nhdsWithin_le_nhds] with x hx hside hxpos hxr
    obtain ⟨_, ha, α, hα, hstart, hend⟩ := P.incoming_path 0 P.zero_W x hx
    have hinit : finTwoArrowEquiv ℝ (α 0) ∈ ChebyshevData.domain s := by
      rw [hstart]
      simpa only [centeredParametrization, movingCenter, (D₀.localData _).stable_zero,
        zero_add] using hinward (previous k) x ⟨hxpos, hxr⟩
    have hfinish := nominalDomainInvariance d T hα hinit _ ⟨ha.le, le_rfl⟩
    rw [hend] at hfinish
    exact hside hfinish
  have houtPos : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < P.outgoing 0 y := by
    filter_upwards [hB.filter_mono nhdsWithin_le_nhds,
      houtSide.filter_mono nhdsWithin_le_nhds, houts] with y hy hside hinit
    obtain ⟨_, hc, γ, hγ, hstart, hend⟩ := P.outgoing_path 0 P.zero_W y hy
    have hinit' : finTwoArrowEquiv ℝ (γ 0) ∈ ChebyshevData.domain s := by
      rw [hstart]
      exact hinit
    have hfinish := nominalDomainInvariance d T hγ hinit' _ ⟨hc.le, le_rfl⟩
    rw [hend] at hfinish
    apply hside
    simpa only [centeredParametrization, movingCenter, (D₀.localData _).stable_zero,
      zero_add] using hfinish
  constructor
  · have hnonneg : 0 ≤ deriv (P.incoming 0) 0 := by
      apply ge_of_tendsto hinDiff.hasDerivAt.tendsto_slope_zero_right
      filter_upwards [hinPos, self_mem_nhdsWithin] with x hx hxpos
      simp only [zero_add, P.incoming_zero, sub_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hxpos)) hx.le
    exact lt_of_le_of_ne hnonneg P.incoming_regular.symm
  · have hnonneg : 0 ≤ deriv (P.outgoing 0) 0 := by
      apply ge_of_tendsto houtDiff.hasDerivAt.tendsto_slope_zero_right
      filter_upwards [houtPos, self_mem_nhdsWithin] with y hy hypos
      simp only [zero_add, P.outgoing_zero, sub_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hypos)) hy.le
    exact lt_of_le_of_ne hnonneg P.outgoing_regular.symm

end Hilbert16
