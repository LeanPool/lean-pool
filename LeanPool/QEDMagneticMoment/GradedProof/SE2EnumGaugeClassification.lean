/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.GradedProof.SE2EnumGaugePairingFirst
public import LeanPool.QEDMagneticMoment.GradedProof.SE2EnumGaugePairingSecond
public import LeanPool.QEDMagneticMoment.GradedProof.SE2EnumGaugePairingThird

/-! # Classification of four-gauge self-energy contractions -/

@[expose] public section

namespace QED.GradedProof.SE2

open QED.WickModel QED.TwoLoop.Enumeration

theorem classify_gggg : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsGggg),
    ∀ C ∈ withSigma0 involutionsGggg invs_gggg_invol σ, IsOnePI C ↔ ∃ D ∈ onePIGggg, D = C := by
  intro σ C hC
  obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hC
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp τ.property
  have hpairing : i < 3 := hi
  have hmem : ∀ j : Fin 3, IsOnePI (withGaugePairing j σ) ↔
      ∃ D ∈ onePIGggg, D = withGaugePairing j σ := by
    intro j
    fin_cases j
    · exact classifyGaugePairingFirst σ
    · exact classifyGaugePairingSecond σ
    · exact classifyGaugePairingThird σ
  have hcontraction :
      (⟨(σ, τ.val), fun b => invs_gggg_invol τ.val τ.property b⟩ : Contraction 1 0 kindsGggg) =
        withGaugePairing ⟨i, hi⟩ σ :=
    Subtype.ext (congrArg (fun pairing => (σ, pairing)) heq.symm)
  rw [hcontraction]
  exact hmem ⟨i, hpairing⟩

/-- A contraction of `gggg` is 1PI iff it is one of the 72 listed. -/
theorem isOnePI_iff_gggg (C : Contraction 1 0 kindsGggg) : IsOnePI C ↔ C ∈ onePIGggg :=
  (classify_gggg C.val.1 C (mem_withSigma0 _ invs_gggg_complete C)).trans (by simp)

end QED.GradedProof.SE2

end
