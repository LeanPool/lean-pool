/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalKatoAdapter
public import LeanPool.C187.C187PhysicalWeakResolvent
public import LeanPool.C187.C187PhysicalSymmetry
public import LeanPool.C187.C187KatoMeasurableRepresentative

/-! The physical weak resolvent with the interaction bound derived from planar Kato. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace C187.PassB

/-- For a global planar Kato potential, the actual many-body form has a
positive shift with a unique bounded weak resolvent in the antisymmetric sector. -/
theorem exists_physicalWeakResolvent_of_kato {N M : ℕ} {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (ωx ωy g : ℝ) :
    ∃ shift > (0 : ℝ), ∃ R : ConfigurationL2 N M →L[ℝ] ConfigurationL2 N M,
      IsSelfAdjoint R ∧ ∀ f, R f ∈ physicalFormDomain ωx ωy w ∧
        (∀ v ∈ physicalFormDomain ωx ωy w,
          physicalForm ωx ωy g w (R f) v + shift * ⟪R f, v⟫_ℝ = ⟪f, v⟫_ℝ) ∧
        (∀ u ∈ physicalFormDomain ωx ωy w,
          (∀ v ∈ physicalFormDomain ωx ωy w,
            physicalForm ωx ωy g w u v + shift * ⟪u, v⟫_ℝ = ⟪f, v⟫_ℝ) → u = R f) := by
  obtain ⟨shift, hshift, R, hR⟩ := exists_physicalWeakResolvent_of_relativePairBound hw
    (physicalRelativePairBound_of_kato hw hKato) ωx ωy g
  exact ⟨shift, hshift, R, physicalWeakResolvent_isSelfAdjoint
    (fun f => ⟨(hR f).1, (hR f).2.1⟩), hR⟩

/-- The result applies to a Lebesgue-measurable representative of the Kato class.
A.e. equality of planar representatives induces equality of both the many-body
form domain and its bilinear pairing. -/
theorem exists_physicalWeakResolvent_of_aeMeasurable_kato {N M : ℕ} {w : KatoPlane → ℝ}
    (hw : AEMeasurable w volume) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (ωx ωy g : ℝ) :
    ∃ shift > (0 : ℝ), ∃ R : ConfigurationL2 N M →L[ℝ] ConfigurationL2 N M,
      IsSelfAdjoint R ∧ ∀ f, R f ∈ physicalFormDomain ωx ωy w ∧
        (∀ v ∈ physicalFormDomain ωx ωy w,
          physicalForm ωx ωy g w (R f) v + shift * ⟪R f, v⟫_ℝ = ⟪f, v⟫_ℝ) ∧
        (∀ u ∈ physicalFormDomain ωx ωy w,
          (∀ v ∈ physicalFormDomain ωx ωy w,
            physicalForm ωx ωy g w u v + shift * ⟪u, v⟫_ℝ = ⟪f, v⟫_ℝ) → u = R f) := by
  let v := hw.mk w
  have hv : Tendsto (planarKato v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    change Tendsto (planarKato (hw.mk w)) (𝓝[>] (0 : ℝ)) (𝓝 0)
    rwa [← planarKato_congr_ae hw.ae_eq_mk]
  have hD := physicalFormDomain_congr_ae (N := N) (M := M) hw.ae_eq_mk ωx ωy
  have hQ : physicalForm (N := N) (M := M) ωx ωy g w =
      physicalForm ωx ωy g v := funext fun x => funext fun y =>
    physicalForm_congr_ae hw.ae_eq_mk ωx ωy g x y
  rw [hD, hQ]
  exact exists_physicalWeakResolvent_of_kato hw.measurable_mk hv ωx ωy g

end C187.PassB
