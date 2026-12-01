/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149RateLayerContinuity
public import LeanPool.C149.C149DRE41NativeYIntegral
public import LeanPool.C149.C149FiniteSortYBridge

/-! Continuity of the literal two-label Y on a fixed combined-rate sorted
chamber. The chamber may contain collisions, zero rates and empty cuts. -/

@[expose] public section


noncomputable section
open Matrix Filter MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.GeneralNativeYContinuity
open C003B.BlockGap C149.DRE43ThresholdSupport
open C149.DRE41.OutputLog C149.DRE41.RateLayerIntegral
open C149.DRE41.SortedOutputLog C149.DRE41.NativeSupport
open C149.DRE41.NativeYIntegral C149.DRE41.TwoLabelFixedModel
open C149.DRE44.RateLayerContinuity

variable {H : Type*} [Fintype H] [DecidableEq H] {n : ℕ}

/-- Every fixed sorting of the full two-label rate list gives precisely the
literal native Y, provided that sorting is antitone. This permits a different
sorting on different closed chambers without assuming spectral simplicity. -/
theorem sortedLayer_trace_eq_nativeY
    (e : (H ⊕ H) ≃ Fin (n + 1)) (C₀ C₁ : Matrix H H ℂ)
    (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F₀ F₁ : Matrix.unitaryGroup H ℂ) (gamma₀ gamma₁ : H → ℝ)
    (hlo₀ : ∀ i, 0 ≤ gamma₀ i) (hlo₁ : ∀ i, 0 ≤ gamma₁ i)
    (hhi₀ : ∀ i, gamma₀ i ≤ beta) (hhi₁ : ∀ i, gamma₁ i ≤ beta)
    (hsort : Antitone (Sum.elim gamma₀ gamma₁ ∘ e.symm)) :
    let V := C149.PhysicalHS.cqVectors (k:=H) c
    let R := V * C149.PhysicalHS.reference C₀ C₁ * Vᴴ
    rTr (Matrix.reindex e e R * rateLayerOperator
      (Sum.elim gamma₀ gamma₁ ∘ e.symm)
      (reindexUnitary e (blockUnitary F₀ F₁)) (Matrix.reindex e e V)) =
      physicalRateOutput C₀ C₁ c beta F₀ F₁ gamma₀ gamma₁ := by
  dsimp only
  let V := C149.PhysicalHS.cqVectors (k:=H) c
  let R := V * C149.PhysicalHS.reference C₀ C₁ * Vᴴ
  have hV : IsUnit (Matrix.reindex e e V) :=
    (C149.PhysicalHS.cqVectors_isUnit hc hc1).map (Matrix.reindexAlgEquiv ℂ ℂ e)
  rw [rateLayer_trace_integral _ hsort beta
    (fun i => by cases h : e.symm i <;> simp [h, hlo₀, hlo₁])
    (fun i => by cases h : e.symm i <;> simp [h, hhi₀, hhi₁])
    _ _ _ hV]
  unfold physicalRateOutput
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [V]
  rw [cutoff_trace_reindex]
  rw [block_cutoff_support _ (C149.PhysicalHS.cqVectors_isUnit hc hc1)]

/-- Joint sequential continuity of literal Y when one combined ordering works
throughout the sequence and at its limit. No continuity of eigenbasis selection
is assumed: complete unitary frames are ordinary convergent parameters. -/
theorem nativeY_tendsto_of_fixed_sort
    (e : (H ⊕ H) ≃ Fin (n + 1))
    (C₀ C₁ : ℕ → Matrix H H ℂ) (C₀lim C₁lim : Matrix H H ℂ)
    (F₀ F₁ : ℕ → Matrix.unitaryGroup H ℂ)
    (F₀lim F₁lim : Matrix.unitaryGroup H ℂ)
    (gamma₀ gamma₁ : ℕ → H → ℝ) (gamma₀lim gamma₁lim : H → ℝ)
    (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (hlo₀ : ∀ k i, 0 ≤ gamma₀ k i) (hlo₁ : ∀ k i, 0 ≤ gamma₁ k i)
    (hhi₀ : ∀ k i, gamma₀ k i ≤ beta) (hhi₁ : ∀ k i, gamma₁ k i ≤ beta)
    (hlo₀lim : ∀ i, 0 ≤ gamma₀lim i) (hlo₁lim : ∀ i, 0 ≤ gamma₁lim i)
    (hhi₀lim : ∀ i, gamma₀lim i ≤ beta) (hhi₁lim : ∀ i, gamma₁lim i ≤ beta)
    (hsort : ∀ k, Antitone (Sum.elim (gamma₀ k) (gamma₁ k) ∘ e.symm))
    (hsortlim : Antitone (Sum.elim gamma₀lim gamma₁lim ∘ e.symm))
    (hC₀ : Tendsto C₀ atTop (𝓝 C₀lim)) (hC₁ : Tendsto C₁ atTop (𝓝 C₁lim))
    (hF₀ : Tendsto (fun k => (F₀ k : Matrix H H ℂ)) atTop
      (𝓝 (F₀lim : Matrix H H ℂ)))
    (hF₁ : Tendsto (fun k => (F₁ k : Matrix H H ℂ)) atTop
      (𝓝 (F₁lim : Matrix H H ℂ)))
    (hgamma₀ : Tendsto gamma₀ atTop (𝓝 gamma₀lim))
    (hgamma₁ : Tendsto gamma₁ atTop (𝓝 gamma₁lim)) :
    Tendsto (fun k => physicalRateOutput (C₀ k) (C₁ k) c beta
      (F₀ k) (F₁ k) (gamma₀ k) (gamma₁ k)) atTop
      (𝓝 (physicalRateOutput C₀lim C₁lim c beta
        F₀lim F₁lim gamma₀lim gamma₁lim)) := by
  let V := C149.PhysicalHS.cqVectors (k:=H) c
  let W := Matrix.reindex e e V
  let rho k := Sum.elim (gamma₀ k) (gamma₁ k) ∘ e.symm
  let rhoLim := Sum.elim gamma₀lim gamma₁lim ∘ e.symm
  let E k := reindexUnitary e (blockUnitary (F₀ k) (F₁ k))
  let ELim := reindexUnitary e (blockUnitary F₀lim F₁lim)
  have hraw : Tendsto (fun k => Sum.elim (gamma₀ k) (gamma₁ k)) atTop
      (𝓝 (Sum.elim gamma₀lim gamma₁lim)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    cases i with
    | inl i => exact ((continuous_apply i).tendsto _).comp hgamma₀
    | inr i => exact ((continuous_apply i).tendsto _).comp hgamma₁
  have hrho : Tendsto rho atTop (𝓝 rhoLim) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact ((continuous_apply (e.symm i)).tendsto _).comp hraw
  have hblock : Tendsto
      (fun k => (blockUnitary (F₀ k) (F₁ k) : Matrix (H ⊕ H) (H ⊕ H) ℂ))
      atTop (𝓝 (blockUnitary F₀lim F₁lim : Matrix (H ⊕ H) (H ⊕ H) ℂ)) := by
    have hcont : Continuous (fun p : Matrix H H ℂ × Matrix H H ℂ =>
      Matrix.fromBlocks p.1 (0 : Matrix H H ℂ) (0 : Matrix H H ℂ) p.2) :=
      continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd
    exact (hcont.tendsto _).comp (hF₀.prodMk_nhds hF₁)
  have hE : Tendsto (fun k => (E k : Matrix (Fin (n+1)) (Fin (n+1)) ℂ))
      atTop (𝓝 (ELim : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)) := by
    exact ((continuous_id.matrix_submatrix e.symm e.symm).tendsto _).comp hblock
  have hW : IsUnit W := (C149.PhysicalHS.cqVectors_isUnit hc hc1).map
    (Matrix.reindexAlgEquiv ℂ ℂ e)
  have hlayer := rateLayerOperator_tendsto rho rhoLim E ELim (fun _ => W) W
    hsort hsortlim (fun _ => hW) hW hrho hE tendsto_const_nhds
  have hreference : Tendsto (fun k => C149.PhysicalHS.reference (C₀ k) (C₁ k))
      atTop (𝓝 (C149.PhysicalHS.reference C₀lim C₁lim)) := by
    have hcont : Continuous (fun p : Matrix H H ℂ × Matrix H H ℂ =>
      Matrix.fromBlocks p.1 (0 : Matrix H H ℂ) (0 : Matrix H H ℂ) p.2) :=
      continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd
    exact (hcont.tendsto _).comp (hC₀.prodMk_nhds hC₁)
  have hR : Tendsto (fun k => V * C149.PhysicalHS.reference (C₀ k) (C₁ k) * Vᴴ)
      atTop (𝓝 (V * C149.PhysicalHS.reference C₀lim C₁lim * Vᴴ)) :=
    ((tendsto_const_nhds.mul hreference).mul tendsto_const_nhds)
  have hR' := ((continuous_id.matrix_submatrix e.symm e.symm).tendsto _).comp hR
  have htr : Continuous (rTr : Matrix (Fin (n+1)) (Fin (n+1)) ℂ → ℝ) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  have hout := (htr.tendsto _).comp (hR'.mul hlayer)
  change Tendsto (fun k => rTr
    (Matrix.reindex e e (V * C149.PhysicalHS.reference (C₀ k) (C₁ k) * Vᴴ) *
      rateLayerOperator (rho k) (E k) W)) atTop
      (𝓝 (rTr (Matrix.reindex e e (V * C149.PhysicalHS.reference C₀lim C₁lim * Vᴴ) *
        rateLayerOperator rhoLim ELim W))) at hout
  have heq (k : ℕ) := sortedLayer_trace_eq_nativeY e (C₀ k) (C₁ k) c beta hc hc1
    (F₀ k) (F₁ k) (gamma₀ k) (gamma₁ k)
    (hlo₀ k) (hlo₁ k) (hhi₀ k) (hhi₁ k) (hsort k)
  have heqlim := sortedLayer_trace_eq_nativeY e C₀lim C₁lim c beta hc hc1
    F₀lim F₁lim gamma₀lim gamma₁lim hlo₀lim hlo₁lim hhi₀lim hhi₁lim hsortlim
  simpa only [rho, rhoLim, E, ELim, W, V, heq, heqlim] using hout

end C149.GeneralNativeYContinuity
