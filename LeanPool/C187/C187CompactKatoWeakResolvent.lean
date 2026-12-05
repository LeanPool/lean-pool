/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187CompactWeakResolvent
public import LeanPool.C187.C187KatoWeakResolvent

/-! Compact shifted weak resolvents for the full measurable planar Kato class. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace C187.PassB

/-- A common positive shift gives exact compact self-adjoint weak resolvents
for the full real Lebesgue-measurable planar Kato class on `|g| ≤ G`. -/
theorem exists_compact_physicalKatoWeakResolvent_on_interval {N M : ℕ} {w : KatoPlane → ℝ}
    (hw : AEMeasurable w volume) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) {G : ℝ} (hG : 0 ≤ G) :
    ∃ s > (0 : ℝ), ∀ g : ℝ, |g| ≤ G →
      ∃ R : ConfigurationL2 N M →L[ℝ] ConfigurationL2 N M,
        IsCompactOperator R ∧ IsSelfAdjoint R ∧
        ∀ f, R f ∈ physicalFormDomain ωx ωy w ∧
          (∀ v ∈ physicalFormDomain ωx ωy w,
            physicalForm ωx ωy g w (R f) v + s * ⟪R f, v⟫_ℝ = ⟪f, v⟫_ℝ) ∧
          (∀ u ∈ physicalFormDomain ωx ωy w,
            (∀ v ∈ physicalFormDomain ωx ωy w,
              physicalForm ωx ωy g w u v + s * ⟪u, v⟫_ℝ = ⟪f, v⟫_ℝ) → u = R f) := by
  let v := hw.mk w
  have hv : Tendsto (planarKato v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    change Tendsto (planarKato (hw.mk w)) (𝓝[>] (0 : ℝ)) (𝓝 0)
    rwa [← planarKato_congr_ae hw.ae_eq_mk]
  have hDom := physicalFormDomain_congr_ae (N := N) (M := M) hw.ae_eq_mk ωx ωy
  have hForm (g : ℝ) : physicalForm (N := N) (M := M) ωx ωy g w =
      physicalForm ωx ωy g v := funext fun u₁ => funext fun u₂ =>
    physicalForm_congr_ae hw.ae_eq_mk ωx ωy g u₁ u₂
  have hRel : PhysicalRelativePairBound N M v :=
    physicalRelativePairBound_of_kato hw.measurable_mk hv
  obtain ⟨s, hs, hR⟩ := exists_compact_physicalWeakResolvent_on_interval hw.measurable_mk hRel
      hx hy hG
  refine ⟨s, hs, fun g hg => ?_⟩
  rw [hDom, hForm g]
  exact hR g hg

end C187.PassB
