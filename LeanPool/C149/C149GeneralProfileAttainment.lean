/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralRateProfile
public import LeanPool.C149.C149GeneralNativeYContinuity
public import Mathlib.Topology.Order.Compact

/-! Compact attainment for the literal arbitrary-helper compatible-rate
optimization. Frames are compact parameters; they are not continuously selected
eigenbases. A finite sorting is stabilized only after subsequence extraction. -/

@[expose] public section
noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.GeneralProfileAttainment
open C003B.BlockGap C149.DRE43ThresholdSupport C149.GeneralRateProfile
open C149.DRE41.SortedOutputLog C149.GeneralNativeYContinuity
open C149.DRE44.FiniteSortYBridge

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

omit [Nonempty H] in
theorem rateMatrix_tendsto
    (F : ℕ → Matrix.unitaryGroup H ℂ) (Flim : Matrix.unitaryGroup H ℂ)
    (gamma : ℕ → H → ℝ) (gammaLim : H → ℝ)
    (hF : Tendsto (fun k => (F k : Matrix H H ℂ)) atTop (𝓝 (Flim : Matrix H H ℂ)))
    (hgamma : Tendsto gamma atTop (𝓝 gammaLim)) :
    Tendsto (fun k => rateMatrix (F k) (gamma k)) atTop
      (𝓝 (rateMatrix Flim gammaLim)) := by
  have hc : Continuous (fun g : H → ℝ => Matrix.diagonal (fun i => (g i : ℂ))) :=
    (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)).matrix_diagonal
  have hd := (hc.tendsto _).comp hgamma
  have hs := (continuous_id.matrix_conjTranspose.tendsto _).comp hF
  exact (hF.mul hd).mul hs

omit [Nonempty H] in
/-- Feasibility is closed under ordinary joint convergence of comparison,
full unitary frames and bounded rates. In particular compatibility and the
actual input budget are derived at the limit, not inserted as assumptions. -/
theorem feasible_limit
    (tau : Matrix H H ℂ) (alpha beta xi : ℝ)
    (C : ℕ → Matrix H H ℂ) (Clim : Matrix H H ℂ)
    (F₀ F₁ : ℕ → Matrix.unitaryGroup H ℂ)
    (F₀lim F₁lim : Matrix.unitaryGroup H ℂ)
    (gamma₀ gamma₁ : ℕ → H → ℝ) (gamma₀lim gamma₁lim : H → ℝ)
    (hfeas : ∀ k, Feasible tau alpha beta xi (C k) (F₀ k) (F₁ k) (gamma₀ k) (gamma₁ k))
    (hC : Tendsto C atTop (𝓝 Clim))
    (hF₀ : Tendsto (fun k => (F₀ k : Matrix H H ℂ)) atTop (𝓝 (F₀lim : Matrix H H ℂ)))
    (hF₁ : Tendsto (fun k => (F₁ k : Matrix H H ℂ)) atTop (𝓝 (F₁lim : Matrix H H ℂ)))
    (hgamma₀ : Tendsto gamma₀ atTop (𝓝 gamma₀lim))
    (hgamma₁ : Tendsto gamma₁ atTop (𝓝 gamma₁lim)) :
    Feasible tau alpha beta xi Clim F₀lim F₁lim gamma₀lim gamma₁lim := by
  have hD : Tendsto (fun k => tau-C k) atTop (𝓝 (tau-Clim)) := tendsto_const_nhds.sub hC
  have hG₀ := rateMatrix_tendsto F₀ F₀lim gamma₀ gamma₀lim hF₀ hgamma₀
  have hG₁ := rateMatrix_tendsto F₁ F₁lim gamma₁ gamma₁lim hF₁ hgamma₁
  have ht : Continuous (rTr : Matrix H H ℂ → ℝ) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  have hbudget := ((ht.tendsto _).comp (hC.mul hG₀)).add
    ((ht.tendsto _).comp (hD.mul hG₁))
  constructor
  · exact (le_of_tendsto_of_tendsto' tendsto_const_nhds hC
      (fun k => (hfeas k).c0_pos.nonneg)).posSemidef
  · exact (le_of_tendsto_of_tendsto' tendsto_const_nhds hD
      (fun k => (hfeas k).c1_pos.nonneg)).posSemidef
  · intro i
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds
      (((continuous_apply i).tendsto _).comp hgamma₀) (fun k => (hfeas k).gamma0_nonneg i)
  · intro i
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds
      (((continuous_apply i).tendsto _).comp hgamma₁) (fun k => (hfeas k).gamma1_nonneg i)
  · intro i
    exact le_of_tendsto_of_tendsto' (((continuous_apply i).tendsto _).comp hgamma₀)
      tendsto_const_nhds (fun k => (hfeas k).gamma0_cap i)
  · intro i
    exact le_of_tendsto_of_tendsto' (((continuous_apply i).tendsto _).comp hgamma₁)
      tendsto_const_nhds (fun k => (hfeas k).gamma1_cap i)
  · exact tendsto_nhds_unique ((hG₀.mul tendsto_const_nhds).mul hG₁)
      (by simpa only [funext fun k => (hfeas k).compatible] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Matrix H H ℂ)) atTop (𝓝 0)))
  · exact le_of_tendsto_of_tendsto' hbudget tendsto_const_nhds (fun k => (hfeas k).budget)

/-- Compactness of complete unitary frames in finite matrix space. -/
theorem isCompact_unitarySet :
    IsCompact (Matrix.unitaryGroup H ℂ : Set (Matrix H H ℂ)) := by
  have hclosed : IsClosed (Matrix.unitaryGroup H ℂ : Set (Matrix H H ℂ)) := isClosed_unitary
  apply (ProperSpace.isCompact_closedBall (0 : Matrix H H ℂ) 1).of_isClosed_subset hclosed
  intro M hM
  let U : Matrix.unitaryGroup H ℂ := ⟨M,hM⟩
  have hn : ‖M‖=1 := CStarRing.norm_coe_unitary U
  simp [Metric.mem_closedBall, dist_zero_right, hn]

/-- Every sequence of feasible literal rate tuples has a jointly convergent
subsequence with a feasible limiting tuple. No spectral simplicity is needed. -/
theorem feasible_subsequence
    (tau : Matrix H H ℂ) (alpha beta xi : ℝ)
    (C : ℕ → Matrix H H ℂ) (F₀ F₁ : ℕ → Matrix.unitaryGroup H ℂ)
    (gamma₀ gamma₁ : ℕ → H → ℝ)
    (hfeas : ∀ k, Feasible tau alpha beta xi (C k) (F₀ k) (F₁ k) (gamma₀ k) (gamma₁ k)) :
    ∃ (φ : ℕ → ℕ) (Clim : Matrix H H ℂ)
      (F₀lim F₁lim : Matrix.unitaryGroup H ℂ) (gamma₀lim gamma₁lim : H → ℝ),
      StrictMono φ ∧
      Tendsto (C ∘ φ) atTop (𝓝 Clim) ∧
      Tendsto (fun k => (F₀ (φ k) : Matrix H H ℂ)) atTop (𝓝 (F₀lim : Matrix H H ℂ)) ∧
      Tendsto (fun k => (F₁ (φ k) : Matrix H H ℂ)) atTop (𝓝 (F₁lim : Matrix H H ℂ)) ∧
      Tendsto (gamma₀ ∘ φ) atTop (𝓝 gamma₀lim) ∧
      Tendsto (gamma₁ ∘ φ) atTop (𝓝 gamma₁lim) ∧
      Feasible tau alpha beta xi Clim F₀lim F₁lim gamma₀lim gamma₁lim := by
  let U : Set (Matrix H H ℂ) := Matrix.unitaryGroup H ℂ
  let R (b : ℝ) : Set (H → ℝ) := Set.pi Set.univ (fun _ => Set.Icc 0 b)
  let S := Metric.closedBall (0 : Matrix H H ℂ) ‖tau‖ ×ˢ
    (U ×ˢ (U ×ˢ (R beta ×ˢ R alpha)))
  have hR (b : ℝ) : IsCompact (R b) := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hS : IsCompact S := (ProperSpace.isCompact_closedBall 0 ‖tau‖).prod
    (isCompact_unitarySet.prod (isCompact_unitarySet.prod ((hR beta).prod (hR alpha))))
  let P (k : ℕ) := (C k, ((F₀ k : Matrix H H ℂ),
    ((F₁ k : Matrix H H ℂ), (gamma₀ k, gamma₁ k))))
  have hP (k : ℕ) : P k ∈ S := by
    have hle : C k ≤ tau := sub_nonneg.mp (hfeas k).c1_pos.nonneg
    have hn : ‖C k‖ ≤ ‖tau‖ := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (hfeas k).c0_pos.nonneg
    refine ⟨?_,SetLike.coe_mem (F₀ k),SetLike.coe_mem (F₁ k),?_,?_⟩
    · simpa [Metric.mem_closedBall,dist_zero_right] using hn
    · intro i _; exact ⟨(hfeas k).gamma0_nonneg i,(hfeas k).gamma0_cap i⟩
    · intro i _; exact ⟨(hfeas k).gamma1_nonneg i,(hfeas k).gamma1_cap i⟩
  obtain ⟨q,hq,φ,hφ,hlim⟩ := hS.tendsto_subseq hP
  let F₀lim : Matrix.unitaryGroup H ℂ := ⟨q.2.1,hq.2.1⟩
  let F₁lim : Matrix.unitaryGroup H ℂ := ⟨q.2.2.1,hq.2.2.1⟩
  have hC : Tendsto (C ∘ φ) atTop (𝓝 q.1) := by
    simpa only [P,Function.comp_def] using hlim.fst_nhds
  have hF₀ : Tendsto (fun k => (F₀ (φ k) : Matrix H H ℂ)) atTop (𝓝 (F₀lim : Matrix H H ℂ)) := by
    simpa only [P,F₀lim,Function.comp_def] using hlim.snd_nhds.fst_nhds
  have hF₁ : Tendsto (fun k => (F₁ (φ k) : Matrix H H ℂ)) atTop (𝓝 (F₁lim : Matrix H H ℂ)) := by
    simpa only [P,F₁lim,Function.comp_def] using hlim.snd_nhds.snd_nhds.fst_nhds
  have hg₀ : Tendsto (gamma₀ ∘ φ) atTop (𝓝 q.2.2.2.1) := by
    simpa only [P,Function.comp_def] using hlim.snd_nhds.snd_nhds.snd_nhds.fst_nhds
  have hg₁ : Tendsto (gamma₁ ∘ φ) atTop (𝓝 q.2.2.2.2) := by
    simpa only [P,Function.comp_def] using hlim.snd_nhds.snd_nhds.snd_nhds.snd_nhds
  refine ⟨φ,q.1,F₀lim,F₁lim,q.2.2.2.1,q.2.2.2.2,hφ,hC,hF₀,hF₁,hg₀,hg₁,?_⟩
  exact feasible_limit tau alpha beta xi (C ∘ φ) q.1 (F₀ ∘ φ) (F₁ ∘ φ) F₀lim F₁lim
    (gamma₀ ∘ φ) (gamma₁ ∘ φ) _ _ (fun k => hfeas (φ k)) hC hF₀ hF₁ hg₀ hg₁

/-- The actual achievable native-Y set is compact. This derives continuity
along the extracted maximizing parameters from the accepted finite layer
operator, after one finite sort stabilizes. Neither a maximum nor output
continuity is a premise, and arbitrary helper spectra are allowed. -/
theorem rateValues_isCompact
    (tau : Matrix H H ℂ) (c alpha beta xi : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1) (halphabeta : alpha ≤ beta) :
    IsCompact (rateValues tau c alpha beta xi) := by
  apply IsSeqCompact.isCompact
  intro y hy
  choose C F₀ F₁ gamma₀ gamma₁ hfeas heq using hy
  obtain ⟨φ,Clim,F₀lim,F₁lim,gamma₀lim,gamma₁lim,hφ,hC,hF₀,hF₁,hg₀,hg₁,hlimfeas⟩ :=
    feasible_subsequence tau alpha beta xi C F₀ F₁ gamma₀ gamma₁ hfeas
  let e₀ := fullCoordinateEquiv (H:=H)
  let e (k : ℕ) := sortedIndexEquiv e₀ (Sum.elim (gamma₀ (φ k)) (gamma₁ (φ k)))
  obtain ⟨eInf,ψ,hψ,he⟩ := finite_sort_constant_subsequence e
  let g₀ := gamma₀ ∘ φ ∘ ψ
  let g₁ := gamma₁ ∘ φ ∘ ψ
  have hg₀' : Tendsto g₀ atTop (𝓝 gamma₀lim) := hg₀.comp hψ.tendsto_atTop
  have hg₁' : Tendsto g₁ atTop (𝓝 gamma₁lim) := hg₁.comp hψ.tendsto_atTop
  have hsort (k : ℕ) : Antitone (Sum.elim (g₀ k) (g₁ k) ∘ eInf.symm) := by
    have hs := sortedRates_antitone e₀ (Sum.elim (gamma₀ (φ (ψ k))) (gamma₁ (φ (ψ k))))
    change Antitone (Sum.elim (g₀ k) (g₁ k) ∘ (e (ψ k)).symm) at hs
    simpa only [he k] using hs
  have hrho : Tendsto (fun k => Sum.elim (g₀ k) (g₁ k) ∘ eInf.symm) atTop
      (𝓝 (Sum.elim gamma₀lim gamma₁lim ∘ eInf.symm)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    cases h : eInf.symm i with
    | inl j =>
      simpa only [Function.comp_def,h,Sum.elim_inl] using
        ((continuous_apply j).tendsto _).comp hg₀'
    | inr j =>
      simpa only [Function.comp_def,h,Sum.elim_inr] using
        ((continuous_apply j).tendsto _).comp hg₁'
  have hsortlim := C149.DRE44.PhysicalSortedModelJoin.antitone_limit_of_sorted_rates
    _ _ hsort hrho
  have hC' := hC.comp hψ.tendsto_atTop
  have hF₀' := hF₀.comp hψ.tendsto_atTop
  have hF₁' := hF₁.comp hψ.tendsto_atTop
  have hout := nativeY_tendsto_of_fixed_sort eInf
    (C ∘ φ ∘ ψ) (fun k => tau-C (φ (ψ k))) Clim (tau-Clim)
    (F₀ ∘ φ ∘ ψ) (F₁ ∘ φ ∘ ψ) F₀lim F₁lim
    g₀ g₁ gamma₀lim gamma₁lim c beta hc hc1
    (fun k => (hfeas (φ (ψ k))).gamma0_nonneg)
    (fun k => (hfeas (φ (ψ k))).gamma1_nonneg)
    (fun k => (hfeas (φ (ψ k))).gamma0_cap)
    (fun k i => ((hfeas (φ (ψ k))).gamma1_cap i).trans halphabeta)
    hlimfeas.gamma0_nonneg hlimfeas.gamma1_nonneg hlimfeas.gamma0_cap
    (fun i => (hlimfeas.gamma1_cap i).trans halphabeta)
    hsort hsortlim hC' (tendsto_const_nhds.sub hC') hF₀' hF₁' hg₀' hg₁'
  refine ⟨physicalRateOutput Clim (tau-Clim) c beta F₀lim F₁lim gamma₀lim gamma₁lim,
    ⟨Clim,F₀lim,F₁lim,gamma₀lim,gamma₁lim,hlimfeas,rfl⟩,
    φ ∘ ψ,hφ.comp hψ,?_⟩
  have hyeq : (y ∘ (φ ∘ ψ)) = (fun k => physicalRateOutput
      (C (φ (ψ k))) (tau-C (φ (ψ k))) c beta
      (F₀ (φ (ψ k))) (F₁ (φ (ψ k))) (g₀ k) (g₁ k)) := by
    funext k
    exact heq (φ (ψ k))
  rw [hyeq]
  exact hout

/-- Literal compatible-rate maximum for an arbitrary finite positive helper
and arbitrary crossed noise caps. In fact only PSD of the helper is needed.
This upgrades the defined supremum to an attained achievable native output. -/
theorem profile_mem_rateValues
    (tau : Matrix H H ℂ) (c alpha beta xi : ℝ) (htau : tau.PosSemidef)
    (hc : 0 ≤ c) (hc1 : c < 1) (halpha : 0 ≤ alpha)
    (halphabeta : alpha ≤ beta) (hxi : 0 ≤ xi) :
    profile tau c alpha beta xi ∈ rateValues tau c alpha beta xi := by
  have hne := rateValues_nonempty tau c alpha beta xi htau hc hc1 halpha
    (halpha.trans halphabeta) hxi
  obtain ⟨m, hm⟩ :=
    (rateValues_isCompact tau c alpha beta xi hc hc1 halphabeta).exists_isGreatest hne
  have hs : profile tau c alpha beta xi = m := hm.isLUB.csSup_eq hne
  rw [hs]
  exact hm.1

/-- An actual feasible tuple realizes the literal source profile. All full
spectral frames, compatibility and input budget are supplied by the conclusion. -/
theorem exists_profile_maximizer
    (tau : Matrix H H ℂ) (c alpha beta xi : ℝ) (htau : tau.PosSemidef)
    (hc : 0 ≤ c) (hc1 : c < 1) (halpha : 0 ≤ alpha)
    (halphabeta : alpha ≤ beta) (hxi : 0 ≤ xi) :
    ∃ (C0 : Matrix H H ℂ) (F0 F1 : Matrix.unitaryGroup H ℂ) (gamma0 gamma1 : H → ℝ),
      Feasible tau alpha beta xi C0 F0 F1 gamma0 gamma1 ∧
      profile tau c alpha beta xi =
        physicalRateOutput C0 (tau-C0) c beta F0 F1 gamma0 gamma1 :=
  profile_mem_rateValues tau c alpha beta xi htau hc hc1 halpha halphabeta hxi

end C149.GeneralProfileAttainment
