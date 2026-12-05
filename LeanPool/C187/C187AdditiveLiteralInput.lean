/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187AdditivePhysicalSeparation
public import LeanPool.C187.C187PhysicalSymmetry
public import LeanPool.C187.C187KatoMeasurableRepresentative

/-! # Additive literal input -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace C187.PassB

/-- The additive closed-form split for the literal a.e.-measurable paper input.
The scalar axis terms are genuinely even and Kato, and the form is evaluated
on the original interaction's physical domain. -/
theorem exists_even_additive_physical_axisForms_ae {w : KatoPlane → ℝ}
    (hw : AEMeasurable w volume) (heven : ∀ᵐ z ∂volume, w (-z) = w z)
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
  let W := hw.mk w
  have hKW : Tendsto (planarKato W) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    change Tendsto (planarKato (hw.mk w)) _ _
    rwa [← planarKato_congr_ae hw.ae_eq_mk]
  have hWE : ∀ᵐ z ∂volume, W (-z) = W z := by
    have hflip := (Measure.measurePreserving_neg (volume : Measure
        KatoPlane)).quasiMeasurePreserving.ae hw.ae_eq_mk
    filter_upwards [heven, hw.ae_eq_mk, hflip] with z h₀ h₁ h₂
    exact h₂.symm.trans (h₀.trans h₁)
  obtain ⟨f,h,hf,hh,hA⟩ := hAdd
  obtain ⟨F,H,hF,hH,hFe,hHe,hKF,hKH,hW,hForm⟩ :=
    exists_even_additive_physical_axisForms hw.measurable_mk hWE hKW
      ⟨f,h,hf,hh,hw.ae_eq_mk.symm.trans hA⟩
  refine ⟨F,H,hF,hH,hFe,hHe,hKF,hKH,hw.ae_eq_mk.trans hW,?_⟩
  intro N M ωx ωy g u v hu hv
  have hd := physicalFormDomain_congr_ae (N := N) (M := M) hw.ae_eq_mk ωx ωy
  rw [physicalForm_congr_ae hw.ae_eq_mk ωx ωy g u v]
  exact hForm ωx ωy g u v (hd ▸ hu) (hd ▸ hv)

end C187.PassB
