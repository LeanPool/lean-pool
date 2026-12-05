/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalKatoEstimate
public import LeanPool.C187.C187ClosedPhysicalForm
public import LeanPool.C187.C187CoordinateReindex
public import LeanPool.C187.C187ShiftedFourierEnergy

/-! The infinitesimal many-body estimate in the physical real weak-gradient form. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal FourierTransform Topology

namespace C187.PassB

variable {N M : ℕ}

private theorem integral_mul_self_configurationL2 (d : ConfigurationL2 N M) :
    (∫ x, d x * d x) = ‖d‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [pow_two]

private theorem half_sum_norm_sq_eq_physicalKinetic
    {u : ConfigurationL2 N M} {D : Fin (N + M) × Fin 2 → Configuration N M → ℝ}
    (hD : HasWeakPartials u D) (hDL2 : ∀ i, MemLp (D i) 2 volume) :
    (1 / 2) * ∑ i, ‖(hDL2 i).toLp (D i)‖ ^ 2 = physicalKinetic u := by
  unfold physicalKinetic
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_mul_self_configurationL2 ((hDL2 i).toLp (D i))]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (hDL2 i), formPartials_ae_eq (ae_eq_refl _) hD hDL2 i]
    with x hd hform
  rw [hd, hform]

/-- The manuscript's many-body Kato hypothesis gives infinitesimal form
boundedness on the actual real weak-gradient domain. -/
theorem physicalRelativePairBound_of_kato {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    PhysicalRelativePairBound N M w := by
  apply physicalRelativePairBound_of_lintegral hw
  intro ε hε
  obtain ⟨rate, hrate, hrow⟩ := exists_configFreeResolventKernel_row_le (L := N + M) hw hKato hε
  let c : ℝ≥0 := ⟨ε, hε.le⟩
  have hc : (c : ℝ≥0∞) = ENNReal.ofReal ε := ENNReal.ofReal_coe_nnreal.symm
  refine ⟨ε * rate, mul_pos hε hrate, fun u hu ↦ ?_⟩
  obtain ⟨D, hD, hDL2⟩ := hu
  let κ := Fin (N + M) ⊕ Fin (N + M)
  let j := particleAxisIndexEquiv (N + M)
  let E := particleAxisReindex (N + M)
  let X := Configuration N M
  let Y := KatoEuclideanConfiguration (N + M)
  let Z := KatoConfiguration (N + M)
  let e := katoEuclideanEquiv (N + M)
  have he : MeasurePreserving e := volume_preserving_katoEuclideanEquiv (N + M)
  let f : X → ℝ := u
  let hf : MemLp f 2 volume := Lp.memLp u
  let g : Y → ℝ := f ∘ E.symm
  let hg : MemLp g 2 volume := hf.comp_measurePreserving E.symm.measurePreserving
  let G (k : κ) : Y → ℝ := D (j.symm k) ∘ E.symm
  let hG (k : κ) : MemLp (G k) 2 volume :=
    (hDL2 (j.symm k)).comp_measurePreserving E.symm.measurePreserving
  have hW : HasWeakPartials g G := hD.reindex j
  let v : Lp (α := Y) ℂ 2 := complexifyL2 hg
  let a : Lp (α := Z) ℂ 2 := Lp.compMeasurePreserving e he v
  have ha : (a : Z → ℂ) =ᵐ[(volume : Measure Z)] (fun z ↦ v (e z)) :=
    Lp.coeFn_compMeasurePreserving v he
  have hA : configEuclideanL2 (N + M) a = v := by
    apply Lp.ext
    filter_upwards [coeFn_configEuclideanL2 a, he.symm.quasiMeasurePreserving.ae ha]
      with x hx hxa
    change configEuclideanL2 (N + M) a x = v x
    rw [hx]
    change a (e.symm x) = v x
    change a (e.symm x) = v (e (e.symm x)) at hxa
    rw [hxa, e.apply_symm_apply]
  have hb := hW.shifted_fourier_energy hg hG hrate.le
  have hMass : ‖hg.toLp g‖ = ‖u‖ :=
    (norm_toLp_comp_euclideanReindex j hf).trans (congrArg norm (Lp.toLp_coeFn u hf))
  have hKin : (1 / 2) * ∑ k, ‖(hG k).toLp (G k)‖ ^ 2 = physicalKinetic u := by
    rw [show (∑ k, ‖(hG k).toLp (G k)‖ ^ 2) = ∑ i, ‖(hDL2 i).toLp (D i)‖ ^ 2
      from sum_sq_norm_toLp_comp_euclideanReindex j hDL2]
    exact half_sum_norm_sq_eq_physicalKinetic hD hDL2
  have hrow' (z : Z) :
      (∫⁻ y, ENNReal.ofReal |pairPotential w y| * configFreeResolventKernel rate (z, y))
        ≤ (c : ℝ≥0∞) := by
    rw [hc]
    exact hrow z
  have hv : MemLp (freeKineticSqrtFrequency (E := Y) rate (configEuclideanL2 (N + M) a))
      2 (volume : Measure Y) := by
    rw [hA]
    exact hb.1
  have hd := physical_pair_bound_at_rate hw hrate hrow' a hv
  rw [hA] at hd
  have hEN : freeKineticShiftedEnergy (E := Y) rate v =
        ENNReal.ofReal (rate * ‖u‖ ^ 2 + physicalKinetic u) := by
    change (∫⁻ ξ, ENNReal.ofReal (rate + 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2) *
      ‖(𝓕 (complexifyL2 hg)) ξ‖ₑ ^ 2) = _
    rw [hb.2, hMass, hKin]
  rw [hEN] at hd
  let p : X ≃ᵐ Z := E.toMeasurableEquiv.trans e.symm
  have hp : MeasurePreserving p := he.symm.comp E.measurePreserving
  have hpos (x : X) : p x = labeledPositions x := by
    funext i
    apply Prod.ext
    · change ((e.symm (E x)) i).1 = x (i, 0)
      change (E x) (Sum.inl i) = x (i, 0)
      exact particleAxisReindex_inl x i
    · change ((e.symm (E x)) i).2 = x (i, 1)
      change (E x) (Sum.inr i) = x (i, 1)
      exact particleAxisReindex_inr x i
  have hcomp : (fun x : X ↦ a (p x)) =ᵐ[(volume : Measure X)] (fun x ↦ (u x : ℂ)) := by
    filter_upwards [hp.quasiMeasurePreserving.ae ha,
      E.measurePreserving.quasiMeasurePreserving.ae (ae_complexifyL2 hg)] with x hx hx'
    change a (e.symm (E x)) = (u x : ℂ)
    change a (e.symm (E x)) = v (e (e.symm (E x))) at hx
    change v (E x) = (f (E.symm (E x)) : ℂ) at hx'
    rw [hx, e.apply_symm_apply, hx', E.symm_apply_apply]
  let F (z : Z) := ENNReal.ofReal |pairPotential w z| * ‖a z‖ₑ ^ 2
  calc
    (∫⁻ x, ENNReal.ofReal |configurationPairWeight w x| * ‖u x‖ₑ ^ 2) =
        ∫⁻ x, F (p x) := by
      apply lintegral_congr_ae
      filter_upwards [hcomp] with x hx
      unfold F
      rw [hx, hpos, configurationPairWeight]
      simp only [← ofReal_norm, Complex.norm_real]
    _ = ∫⁻ z, F z := hp.lintegral_comp_emb p.measurableEmbedding F
    _ ≤ (c : ℝ≥0∞) * ENNReal.ofReal (rate * ‖u‖ ^ 2 + physicalKinetic u) := hd
    _ = ENNReal.ofReal (ε * physicalKinetic u + (ε * rate) * ‖u‖ ^ 2) := by
      rw [hc, ← ENNReal.ofReal_mul hε.le]
      congr 1
      ring

end C187.PassB
