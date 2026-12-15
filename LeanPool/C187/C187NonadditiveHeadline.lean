/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalNonzeroSeamWitness
public import LeanPool.C187.C187Eq11ExactDerivative
public import LeanPool.C187.C187TaylorToPaths

/-! # Nonadditive headline -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace C187.PassB

noncomputable section

variable {n m : ℕ}
local notation "N" => (n + 1)
local notation "M" => (m + 1)
local notation "X" => Configuration N M

private theorem exists_reference_wedge_point : ∃ x : X,
    x ∈ longitudinalWedge (1 : SpeciesPermutations N M) := by
  let A (i : Fin N) : KatoPlane := ((i.val : ℝ), 0)
  let B (i : Fin M) : KatoPlane := ((i.val : ℝ), 0)
  let x := (configurationPopulationEquiv N M).symm (A,B)
  have h := (configurationPopulationEquiv N M).apply_symm_apply (A,B)
  change configurationPopulationEquiv N M x = (A,B) at h
  rw [configurationPopulationEquiv_apply] at h
  have hX (i : Fin N) : longitudinalFirst x i = (i.val : ℝ) :=
    congrArg (fun ab : (Fin N → KatoPlane) × (Fin M → KatoPlane) => (ab.1 i).1) h
  have hY (i : Fin M) : longitudinalSecond x i = (i.val : ℝ) :=
    congrArg (fun ab : (Fin N → KatoPlane) × (Fin M → KatoPlane) => (ab.2 i).1) h
  refine ⟨x, ?_⟩
  change StrictMono (longitudinalFirst x ∘ _) ∧ StrictMono (longitudinalSecond x ∘ _)
  constructor
  · intro i j hij
    simp only [Function.comp_apply, Prod.fst_one, Equiv.Perm.one_apply, hX]
    exact_mod_cast (show i.val < j.val from hij)
  · intro i j hij
    simp only [Function.comp_apply, Prod.snd_one, Equiv.Perm.one_apply, hY]
    exact_mod_cast (show i.val < j.val from hij)

attribute [local irreducible] oscillatorHilbertState in
/-- The nonadditive branch of the printed classification for real inversion-even
Kato interactions. It concerns the actual simple ground-state ray on the
physical form and its continuous representative for both coupling signs. -/
theorem exists_nonadditive_two_domain_physical_groundBranch {ωx ωy : ℝ}
    (hN : 2 ≤ N) (hM : 2 ≤ M) (hx : 0 < ωx)
    (hy : ((max N M - 1 : ℕ) : ℝ) * ωx < ωy)
    {w : KatoPlane → ℝ} (hw : Measurable w) (heven : ∀ᵐ z ∂volume, w (-z) = w z)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hNon : ¬ ∃ f h : ℝ → ℝ, LocallyIntegrable f volume ∧ LocallyIntegrable h volume ∧
      ∀ᵐ z ∂volume, w z = f z.1 + h z.2) :
    ∃ rep : ℝ → X → ℝ,
      rep 0 = zeroCouplingWavefunction ωx ωy ∧
      IsContinuousPhysicalGroundBranch ωx ωy w rep ∧
      ∀ᶠ g in 𝓝 (0 : ℝ), g ≠ 0 → Nonempty (NodalDomains (rep g) ≃ Fin 2) := by
  obtain ⟨z,x₁,rep,drep,f,h0,_,_,hdAE,hd,_,_,_,hComp,hEq,_,hBranch⟩ :=
    @exists_physical_reduced_derivative_of_uncut_mehler_and_branch N M ωx ωy w
      hw heven hKato hN hM hx hy
  have hy₀ : 0 < ωy := lt_of_le_of_lt (mul_nonneg (by positivity) hx.le) hy
  let J := oscillatorHilbertState N M ωx ωy
  have hrel : PhysicalRelativePairBound N M w := physicalRelativePairBound_of_kato hw hKato
  have hdL2 : MemLp drep 2 volume := (Lp.memLp (J x₁)).ae_eq hdAE.symm
  have hdToLp : hdL2.toLp drep = J x₁ :=
    Lp.ext (hdL2.coeFn_toLp.trans hdAE)
  have hdAnti : SeparatelyAntisymmetric drep :=
    separatelyAntisymmetric_of_mem_formDomain hd hdL2
      (hdToLp.symm ▸ oscillatorHilbertState_mem_formDomain hrel x₁)
  have hT : HasCompactUniformTaylor rep (zeroCouplingWavefunction ωx ωy) drep := by
    rw [← h0]
    apply compactUniformTaylor_of_compactMaps
    intro K hK
    obtain ⟨repK,dK,hR,hD,hR'⟩ := hComp K hK
    exact ⟨repK,repK 0,dK,hR,hR 0,hD,hR'⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin m := ⟨0, by omega⟩
  have hSeam (i : Fin n) (j : Fin m) :
      ∃ x : X, IsSingleTie i (longitudinalFirst x) ∧ IsSingleTie j (longitudinalSecond x) ∧
        drep x ≠ 0 := by
    apply exists_physical_nonzero_seam_of_nonadditive hN hM hx hy hw hKato hNon (f z) drep _ i j
    simpa only [h0] using hEq
  obtain ⟨base, hbase⟩ := exists_reference_wedge_point (n := n) (m := m)
  have hNodal := eventually_two_nodalDomains_of_finite_star_seams i₀ j₀ hx hy₀ w hd hdAnti hT
    hbase (fun i => hSeam i j₀) (fun j => hSeam i₀ j)
  refine ⟨rep, h0, hBranch, ?_⟩
  filter_upwards [hNodal, hBranch] with g h₂ hGround hg
  obtain ⟨E,ψ,hCont,hRep,hψ⟩ := hGround
  have hL2 : MemLp (rep g) 2 volume := (Lp.memLp ψ).ae_eq hRep.symm
  have hLp : hL2.toLp (rep g) = ψ := Lp.ext (hL2.coeFn_toLp.trans hRep)
  apply h₂ hg E hCont hL2
  · exact hLp.symm ▸ hψ.1
  · simpa only [hLp] using hψ.2.2.1
  · simpa only [hLp] using fun v hv h => (hψ.2.2.2.2.1 v hv).mp h


/-- The literal a.e.-measurable input, with the printed zero-coupling count
and the nonadditive small-coupling conclusion on its own physical form. -/
theorem nonadditive_headline_with_zeroCoupling {ωx ωy : ℝ}
    (hN : 2 ≤ N) (hM : 2 ≤ M) (hx : 0 < ωx)
    (hy : ((max N M - 1 : ℕ) : ℝ) * ωx < ωy)
    {w : KatoPlane → ℝ} (hw : AEMeasurable w volume) (heven : ∀ᵐ z ∂volume, w (-z) = w z)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hNon : ¬ ∃ f h : ℝ → ℝ, LocallyIntegrable f volume ∧ LocallyIntegrable h volume ∧
      ∀ᵐ z ∂volume, w z = f z.1 + h z.2) :
    ∃ rep : ℝ → X → ℝ,
      rep 0 = zeroCouplingWavefunction ωx ωy ∧
      Nat.card (NodalDomains (rep 0)) = (n + 1).factorial * (m + 1).factorial ∧
      IsContinuousPhysicalGroundBranch ωx ωy w rep ∧
      ∀ᶠ g in 𝓝 (0 : ℝ), g ≠ 0 → Nonempty (NodalDomains (rep g) ≃ Fin 2) := by
  let W := hw.mk w
  have hKW : Tendsto (planarKato W) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    change Tendsto (planarKato (hw.mk w)) _ _
    rwa [← planarKato_congr_ae hw.ae_eq_mk]
  have hWE : ∀ᵐ z ∂volume, W (-z) = W z := by
    have hflip := (Measure.measurePreserving_neg (volume : Measure
        KatoPlane)).quasiMeasurePreserving.ae hw.ae_eq_mk
    filter_upwards [heven, hw.ae_eq_mk, hflip] with z h₀ h₁ h₂
    exact h₂.symm.trans (h₀.trans h₁)
  have hWN : ¬ ∃ f h : ℝ → ℝ, LocallyIntegrable f volume ∧ LocallyIntegrable h volume ∧
      ∀ᵐ z ∂volume, W z = f z.1 + h z.2 := by
    rintro ⟨f,h,hf,hh,hW⟩
    exact hNon ⟨f,h,hf,hh,hw.ae_eq_mk.trans hW⟩
  obtain ⟨rep,h₀,hNear,hCount⟩ :=
    exists_nonadditive_two_domain_physical_groundBranch hN hM hx hy hw.measurable_mk hWE hKW hWN
  have hy₀ : 0 < ωy := lt_of_le_of_lt (mul_nonneg (by positivity) hx.le) hy
  refine ⟨rep,h₀,h₀.symm ▸ zeroCouplingWavefunction_nodalCount hx hy₀,?_,hCount⟩
  filter_upwards [hNear] with g hg
  obtain ⟨E,ψ,hcont,hae,hGround⟩ := hg
  have hDom := @physicalFormDomain_congr_ae N M w W hw.ae_eq_mk ωx ωy
  have hForm : @physicalForm N M ωx ωy g w = physicalForm ωx ωy g W :=
    funext fun v₁ => funext fun v₂ => physicalForm_congr_ae hw.ae_eq_mk ωx ωy g v₁ v₂
  refine ⟨E,ψ,hcont,hae,?_⟩
  unfold IsGappedPhysicalGroundState at hGround ⊢
  rwa [hDom, hForm]

end

end C187.PassB
