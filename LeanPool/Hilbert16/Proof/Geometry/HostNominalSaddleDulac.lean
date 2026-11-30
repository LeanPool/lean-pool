/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostChartCoordinatePassage
public import LeanPool.Hilbert16.Paper.ForwardDulac
public import LeanPool.Hilbert16.Proof.Analysis.WeightedExpansionRestriction

/-! # Host Nominal Saddle Dulac -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps ForwardDulac

/-- Apply the existing Dulac estimate to an arbitrary supplied source chart.
Source: §2.4, corrected draft Lemma 2.3 (published as Lemma 7.1). DAG: G11_HostNominalSaddleDulac.
Proof: identify the finite parameter space with real coordinates. Put mu=A(p,0),
lam=B(p,0), f=mu-A, g=B-lam. Smoothness and the positive speed bounds verify every
hypothesis of factorized_dulac_existence. Choose a closed parameter ball inside the
chart neighborhood and restrict its uniform estimates to the open ball. The ratio
is exactly the prescribed source ratio by the chart validity field. -/
theorem HostNominalSaddleChartData.dulac
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ} {D₀ : HostSectionGaps.Data d T}
    {k : Edge s} (C : HostNominalSaddleChartData D₀ k) :
    ∃ (U : Set (Parameters s)), IsOpen U ∧ (0 : Parameters s) ∈ U ∧ U ⊆ C.W ∧
      ∃ (m : ℕ) (E : Parameters s ≃L[ℝ] (Fin m → ℝ))
        (nu coeff : (Fin m → ℝ) → ℝ) (corner : (Fin m → ℝ) → ℝ → ℝ)
        (u v t₀ nu_min eta K : ℝ),
        0 < u ∧ u < C.radius ∧ 0 < v ∧ v < C.radius ∧ t₀ < v ∧
        ContinuousOn nu (E '' U) ∧ 0 < nu_min ∧ (∀ p ∈ E '' U, nu_min ≤ nu p) ∧
        eta < 1 ∧ eta < nu_min ∧
        HasWeightedExpansion (E '' U) nu (fun _ ↦ 0) coeff corner t₀ eta K ∧
        (∀ p ∈ U, nu (E p) = perturbedRatio d p.2 k) ∧
        (∀ p ∈ U, ∀ t ∈ Ioo 0 t₀, ∃ S path,
          C.IsCoordinatePassage p u v t (corner (E p) t) S path) := by
  let E := (Module.finBasis ℝ (Parameters s)).equivFun.toContinuousLinearEquiv
  let V := E.symm ⁻¹' C.W
  obtain ⟨hW, h0W, _, hr, hc, _, _, _, hA, hB, hconj, _⟩ := C.valid
  have hV : IsOpen V := hW.preimage E.symm.continuous
  have h0V : (0 : Fin (Module.finrank ℝ (Parameters s)) → ℝ) ∈ V := by
    simpa [V] using h0W
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hV 0 h0V
  let P := Metric.closedBall (0 : Fin (Module.finrank ℝ (Parameters s)) → ℝ) (ε / 2)
  have hPV : P ⊆ V := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεV
  let box := Ioo (-C.radius) C.radius ×ˢ Ioo (-C.radius) C.radius
  have h0box : (0 : ℝ × ℝ) ∈ box :=
    ⟨⟨neg_lt_zero.mpr hr, hr⟩, ⟨neg_lt_zero.mpr hr, hr⟩⟩
  let mu := fun p ↦ C.A (E.symm p) 0
  let lam := fun p ↦ C.B (E.symm p) 0
  let f := fun p z ↦ mu p - C.A (E.symm p) z
  let g := fun p z ↦ C.B (E.symm p) z - lam p
  have hmu : ContDiffOn ℝ ∞ mu V := hA.comp
    (E.symm.contDiff.contDiffOn.prodMk contDiffOn_const) (fun p hp ↦ ⟨hp, h0box⟩)
  have hlam : ContDiffOn ℝ ∞ lam V := hB.comp
    (E.symm.contDiff.contDiffOn.prodMk contDiffOn_const) (fun p hp ↦ ⟨hp, h0box⟩)
  have hpos (p) (hp : p ∈ V) : 0 < mu p ∧ 0 < lam p :=
    ⟨hc.trans_le ((hconj _ hp).2 0 h0box).1,
      hc.trans_le ((hconj _ hp).2 0 h0box).2.1⟩
  have hf : ContDiffOn ℝ ∞ (fun z ↦ f z.1 z.2) (V ×ˢ box) :=
    (hmu.comp (s := V ×ˢ box) contDiffOn_fst (fun _ hz ↦ hz.1)).sub (hA.comp
      ((E.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun _ hz ↦ hz))
  have hg : ContDiffOn ℝ ∞ (fun z ↦ g z.1 z.2) (V ×ˢ box) :=
    (hB.comp ((E.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun _ hz ↦ hz)).sub (hlam.comp (s := V ×ˢ box) contDiffOn_fst (fun _ hz ↦ hz.1))
  obtain ⟨u, v, t₀, nu_min, eta, K, coeff, corner, hu, hv, hur, hvr, htv,
    hmin, hbound, heta1, hetamin, hexp, hpass⟩ :=
    factorized_dulac_existence V P hV (isCompact_closedBall _ _) hPV
      C.radius C.c hr hc mu lam hmu hlam hpos f g hf hg
      (by intro p hp; exact ⟨sub_self _, sub_self _⟩)
      (by intro p hp z hz; simpa [f, g] using
        ⟨((hconj _ hp).2 z hz).1, ((hconj _ hp).2 z hz).2.1⟩)
  let U := E ⁻¹' Metric.ball (0 : Fin (Module.finrank ℝ (Parameters s)) → ℝ) (ε / 2)
  have hUP (p : Parameters s) (hp : p ∈ U) : E p ∈ P := Metric.ball_subset_closedBall hp
  have hUW : U ⊆ C.W := fun p hp ↦ by simpa [V] using hPV (hUP p hp)
  have hEP : E '' U ⊆ P := by rintro _ ⟨p, hp, rfl⟩; exact hUP p hp
  have H : HasWeightedExpansion P (fun p ↦ mu p / lam p) (fun _ ↦ 0)
      coeff corner t₀ eta K := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩ := hexp
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩
  refine ⟨U, Metric.isOpen_ball.preimage E.continuous, ?_, hUW, _, E,
    (fun p ↦ mu p / lam p), coeff, corner, u, v, t₀, nu_min, eta, K,
    hu, hur, hv, hvr, htv, ?_, hmin, (fun p hp ↦ hbound p (hEP hp)),
    heta1, hetamin, H.mono hEP, ?_, ?_⟩
  · simpa [U] using Metric.mem_ball_self (x := (0 : Fin (Module.finrank ℝ (Parameters s)) →
    ℝ)) (half_pos hε)
  · exact ((hmu.continuousOn.div hlam.continuousOn
      (fun p hp ↦ (hpos p hp).2.ne')).mono hPV).mono hEP
  · intro p hp
    simpa [mu, lam] using (hconj p (hUW hp)).1
  · intro p hp t ht
    obtain ⟨S, path, hS, hs, he, hd, hdu, hb, hode⟩ := hpass (E p) (hUP p hp) t ht
    refine ⟨S, path, hS, hs, he, hd, hdu, hb, ?_⟩
    intro r hrS
    convert hode r hrS using 1
    simp [f, g]
    ring

end Hilbert16.HostCyclicPassage
