/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Paper.ForwardDulac
public import LeanPool.Hilbert16.Proof.Analysis.ScalarFiberDerivative

/-! # Compact parameter control for two positive regular germs

Source: manuscript §2.4, lines 269–280. This is the elementary restriction step
after the geometric regular passages have been centered and oriented.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff

namespace Hilbert16.ForwardDulac

/-- Two smooth scalar germs with positive derivatives at the nominal origin give
regular section changes on a compact parameter set containing an open neighborhood.
The scalar functions are unchanged after the specified linear parameter conversion.

Source: manuscript §2.4, lines 269–280; DAG: G11_RegularSectionChangesOfGerms.
Proof: joint smoothness makes each scalar derivative continuous. Positivity at the
origin therefore persists on an open parameter neighborhood. Intersect the two
neighborhoods with U, transfer this open set through E, and choose a closed ball
of half an available radius inside it. Its open ball pulls back to W. Finite
dimensionality of the coordinate space makes the closed ball compact. Compose
the original functions with E.symm and restrict their smoothness to this ball.
The incoming zero and both derivative signs restrict directly. No bound on the
outgoing value at zero, nor any trajectory or corner passage, is assumed. -/
theorem regularSectionChangesOfGerms
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {m : ℕ}
    (E : Q ≃L[ℝ] (Fin m → ℝ)) (U : Set Q) (R : ℝ) (f g : Q → ℝ → ℝ)
    (hU : IsOpen U) (h0U : (0 : Q) ∈ U) (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ f z.1 z.2) (U ×ˢ Ioo (-R) R))
    (hg : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ g z.1 z.2) (U ×ˢ Ioo (-R) R))
    (hf0 : ∀ p ∈ U, f p 0 = 0)
    (hfpos : 0 < deriv (f 0) 0) (hgpos : 0 < deriv (g 0) 0) :
    ∃ (W : Set Q) (P : Set (Fin m → ℝ)) (S : RegularSectionChanges P),
      IsOpen W ∧ (0 : Q) ∈ W ∧ W ⊆ U ∧ IsCompact P ∧
      E '' W ⊆ P ∧ P ⊆ E '' U ∧ S.radius = R ∧
      (∀ p x, S.incoming (E p) x = f p x) ∧
      (∀ p x, S.outgoing (E p) x = g p x) := by
  have hbase : ((0 : Q), (0 : ℝ)) ∈ U ×ˢ Ioo (-R) R :=
    ⟨h0U, neg_neg_of_pos hR, hR⟩
  have hΩ : IsOpen (U ×ˢ Ioo (-R) R) := hU.prod isOpen_Ioo
  have hj : ContinuousAt (fun p : Q ↦ (p, (0 : ℝ))) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have hfc : ContinuousAt (fun p : Q ↦ deriv (f p) 0) 0 :=
    ((scalarFiberDerivative _ _ hΩ (hf.of_le (by simp))).2.continuousAt
      (hΩ.mem_nhds hbase)).comp_of_eq hj rfl
  have hgc : ContinuousAt (fun p : Q ↦ deriv (g p) 0) 0 :=
    ((scalarFiberDerivative _ _ hΩ (hg.of_le (by simp))).2.continuousAt
      (hΩ.mem_nhds hbase)).comp_of_eq hj rfl
  have hnear : U ∩ {p : Q | 0 < deriv (f p) 0} ∩
      {p : Q | 0 < deriv (g p) 0} ∈ nhds (0 : Q) :=
    Filter.inter_mem
      (Filter.inter_mem (hU.mem_nhds h0U)
        (hfc.preimage_mem_nhds (isOpen_Ioi.mem_nhds hfpos)))
      (hgc.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgpos))
  obtain ⟨V, hVsub, hV, h0V⟩ := mem_nhds_iff.mp hnear
  have hEV : IsOpen (E.symm ⁻¹' V) := hV.preimage E.symm.continuous
  have h0EV : (0 : Fin m → ℝ) ∈ E.symm ⁻¹' V := by simpa using h0V
  obtain ⟨a, ha, haball⟩ := Metric.isOpen_iff.mp hEV 0 h0EV
  let P := Metric.closedBall (0 : Fin m → ℝ) (a / 2)
  let W := E ⁻¹' Metric.ball (0 : Fin m → ℝ) (a / 2)
  have hPV : ∀ q ∈ P, E.symm q ∈ V :=
    fun q hq ↦ haball (Metric.closedBall_subset_ball (half_lt_self ha) hq)
  have hPU : ∀ q ∈ P, E.symm q ∈ U := fun q hq ↦ (hVsub (hPV q hq)).1.1
  let S : RegularSectionChanges P := {
    radius := R
    radius_pos := hR
    incoming := fun q x ↦ f (E.symm q) x
    outgoing := fun q x ↦ g (E.symm q) x
    incoming_smooth := hf.comp
      ((E.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun z hz ↦ ⟨hPU z.1 hz.1, hz.2⟩)
    outgoing_smooth := hg.comp
      ((E.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun z hz ↦ ⟨hPU z.1 hz.1, hz.2⟩)
    incoming_zero := fun q hq ↦ hf0 _ (hPU q hq)
    incoming_deriv_pos := fun q hq ↦ (hVsub (hPV q hq)).1.2
    outgoing_deriv_pos := fun q hq ↦ (hVsub (hPV q hq)).2 }
  have hWP : ∀ p ∈ W, E p ∈ P := fun p hp ↦ Metric.ball_subset_closedBall hp
  refine ⟨W, P, S, Metric.isOpen_ball.preimage E.continuous, ?_, ?_,
    isCompact_closedBall _ _, ?_, ?_, rfl, ?_, ?_⟩
  · simpa [W] using Metric.mem_ball_self (x := (0 : Fin m → ℝ)) (half_pos ha)
  · intro p hp
    simpa using hPU (E p) (hWP p hp)
  · rintro q ⟨p, hp, rfl⟩
    exact hWP p hp
  · intro q hq
    exact ⟨E.symm q, hPU q hq, E.apply_symm_apply q⟩
  · intro p x
    simp only [S, E.symm_apply_apply]
  · intro p x
    simp only [S, E.symm_apply_apply]

end Hilbert16.ForwardDulac
