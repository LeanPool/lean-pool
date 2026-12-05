/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187AdditiveAxisKato
public import LeanPool.C187.C187AdditiveAxisEnergy
public import LeanPool.C187.C187KatoLocalMass

/-! # Additive physical separation -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace C187.PassB

noncomputable section

private def evenAxisRepresentative (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f x + f (-x)) / 2

private theorem measurable_evenAxisRepresentative {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (evenAxisRepresentative f) := by
  unfold evenAxisRepresentative
  fun_prop

private theorem locallyIntegrable_evenAxisRepresentative {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) : LocallyIntegrable (evenAxisRepresentative f) volume := by
  have hNeg : LocallyIntegrable (fun x : ℝ => f (-x)) volume := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    have hi := hf.integrableOn_isCompact (hK.image continuous_neg)
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_image
      (Homeomorph.neg ℝ).measurableEmbedding).mp hi
  have hsum := (hf.add hNeg).smul (1/2 : ℝ)
  apply hsum.congr
  exact ae_of_all _ fun x => by
    change (1/2 : ℝ) * (f x + f (-x)) = (f x + f (-x))/2
    ring

private theorem evenAxisRepresentative_even (f : ℝ → ℝ) (x : ℝ) :
    evenAxisRepresentative f (-x) = evenAxisRepresentative f x := by
  unfold evenAxisRepresentative
  rw [neg_neg, add_comm]

/-- On the original Kato and inversion hypotheses, the additive physical form
is exactly the sum of two admissible even axis energies on its native domain. -/
theorem exists_even_additive_physical_axisForms {w : KatoPlane → ℝ}
    (hw : Measurable w) (heven : ∀ᵐ z ∂volume, w (-z) = w z)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hAdd : ∃ f h : ℝ → ℝ, LocallyIntegrable f volume ∧ LocallyIntegrable h volume ∧
      ∀ᵐ z ∂volume, w z = f z.1 + h z.2) :
    ∃ F H : ℝ → ℝ, Measurable F ∧ Measurable H ∧
      (∀ x, F (-x) = F x) ∧ (∀ x, H (-x) = H x) ∧
      Tendsto (planarKato fun z => F z.1) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (planarKato fun z => H z.2) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      (∀ᵐ z ∂volume, w z = F z.1 + H z.2) ∧
      ∀ {N M : ℕ} (ωx ωy g : ℝ) (u v : ConfigurationL2 N M),
        u ∈ physicalFormDomain ωx ωy w → v ∈ physicalFormDomain ωx ωy w →
        physicalForm ωx ωy g w u v =
          physicalAxisForm 0 ωx g F u v + physicalAxisForm 1 ωy g H u v := by
  obtain ⟨f,h,hf,hh,hA⟩ := hAdd
  let fm := hf.aestronglyMeasurable.aemeasurable
  let hm := hh.aestronglyMeasurable.aemeasurable
  let f₀ := fm.mk f
  let h₀ := hm.mk h
  have hflocal : LocallyIntegrable f₀ volume := hf.congr fm.ae_eq_mk
  have hhlocal : LocallyIntegrable h₀ volume := hh.congr hm.ae_eq_mk
  have h0 : ∀ᵐ z ∂volume, w z = f₀ z.1 + h₀ z.2 := by
    rw [Measure.volume_eq_prod] at hA ⊢
    filter_upwards [hA,
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure
          ℝ))).ae fm.ae_eq_mk,
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure
          ℝ))).ae hm.ae_eq_mk]
      with z hz hz₁ hz₂
    rw [hz, hz₁, hz₂]
  let F := evenAxisRepresentative f₀
  let H := evenAxisRepresentative h₀
  have hF : Measurable F := measurable_evenAxisRepresentative fm.measurable_mk
  have hH : Measurable H := measurable_evenAxisRepresentative hm.measurable_mk
  have hFL := locallyIntegrable_evenAxisRepresentative hflocal
  have hHL := locallyIntegrable_evenAxisRepresentative hhlocal
  have h1 : ∀ᵐ z ∂volume, w z = F z.1 + H z.2 := by
    have hflip := (Measure.measurePreserving_neg (volume : Measure
        KatoPlane)).quasiMeasurePreserving.ae h0
    filter_upwards [h0,hflip,heven] with z hz hz' hE
    change w (-z) = f₀ (-z.1) + h₀ (-z.2) at hz'
    unfold F H evenAxisRepresentative
    linarith
  have hmass := locallyIntegrable_and_uniformUnitMass_of_planarKato hw hKato
  obtain ⟨⟨Bx,hBx⟩,⟨By,hBy⟩⟩ := uniformAxisMass_of_ae_additive hmass.1 hFL hHL h1 hmass.2
  have hKF := planarKato_fst_of_ae_additive hw hKato hF hH h1 hHL hBy
  have hKH := planarKato_snd_of_ae_additive hw hKato hF hH h1 hFL hBx
  refine ⟨F,H,hF,hH,evenAxisRepresentative_even _,evenAxisRepresentative_even _,hKF,hKH,h1,?_⟩
  exact fun _ _ _ _ _ hu hv => physicalForm_eq_axisForm_sum hw hKato hF hH hKF hKH h1 hu hv

end

end C187.PassB
