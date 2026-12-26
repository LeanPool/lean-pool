/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.TwoLoop.EnumerationCountertermBase

/-! # Photon counterterm in the second position in the order-five 1PI enumeration -/

@[expose] public section

namespace QED.TwoLoop.Enumeration

open QED.WickModel

/-! ### `gpgg` -/

/-- The kind sequence `gpgg`. -/
def kindsGpgg : Fin 4 → Wick.VertexKind := ![.gauge, .photonCt, .gauge, .gauge]

/-- The photon pairings of `gpgg`. -/
def involutionsGpgg : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsGpgg)) :=
  [photonPermK kindsGpgg (psK kindsGpgg 0 0)
        [(psK kindsGpgg 2 0, psK kindsGpgg 3 0), (psK kindsGpgg 1 0, psK kindsGpgg 1 1)],
    photonPermK kindsGpgg (psK kindsGpgg 0 0)
        [(psK kindsGpgg 1 1, psK kindsGpgg 3 0), (psK kindsGpgg 1 0, psK kindsGpgg 2 0)],
    photonPermK kindsGpgg (psK kindsGpgg 0 0)
        [(psK kindsGpgg 1 1, psK kindsGpgg 2 0), (psK kindsGpgg 1 0, psK kindsGpgg 3 0)],
    photonPermK kindsGpgg (psK kindsGpgg 1 0)
        [(psK kindsGpgg 2 0, psK kindsGpgg 3 0), (psK kindsGpgg 0 0, psK kindsGpgg 1 1)],
    photonPermK kindsGpgg (psK kindsGpgg 1 0)
        [(psK kindsGpgg 1 1, psK kindsGpgg 3 0), (psK kindsGpgg 0 0, psK kindsGpgg 2 0)],
    photonPermK kindsGpgg (psK kindsGpgg 1 0)
        [(psK kindsGpgg 1 1, psK kindsGpgg 2 0), (psK kindsGpgg 0 0, psK kindsGpgg 3 0)],
    photonPermK kindsGpgg (psK kindsGpgg 1 1)
        [(psK kindsGpgg 2 0, psK kindsGpgg 3 0), (psK kindsGpgg 0 0, psK kindsGpgg 1 0)],
    photonPermK kindsGpgg (psK kindsGpgg 1 1)
        [(psK kindsGpgg 1 0, psK kindsGpgg 3 0), (psK kindsGpgg 0 0, psK kindsGpgg 2 0)],
    photonPermK kindsGpgg (psK kindsGpgg 1 1)
        [(psK kindsGpgg 1 0, psK kindsGpgg 2 0), (psK kindsGpgg 0 0, psK kindsGpgg 3 0)],
    photonPermK kindsGpgg (psK kindsGpgg 2 0)
        [(psK kindsGpgg 1 1, psK kindsGpgg 3 0), (psK kindsGpgg 0 0, psK kindsGpgg 1 0)],
    photonPermK kindsGpgg (psK kindsGpgg 2 0)
        [(psK kindsGpgg 1 0, psK kindsGpgg 3 0), (psK kindsGpgg 0 0, psK kindsGpgg 1 1)],
    photonPermK kindsGpgg (psK kindsGpgg 2 0)
        [(psK kindsGpgg 1 0, psK kindsGpgg 1 1), (psK kindsGpgg 0 0, psK kindsGpgg 3 0)],
    photonPermK kindsGpgg (psK kindsGpgg 3 0)
        [(psK kindsGpgg 1 1, psK kindsGpgg 2 0), (psK kindsGpgg 0 0, psK kindsGpgg 1 0)],
    photonPermK kindsGpgg (psK kindsGpgg 3 0)
        [(psK kindsGpgg 1 0, psK kindsGpgg 2 0), (psK kindsGpgg 0 0, psK kindsGpgg 1 1)],
    photonPermK kindsGpgg (psK kindsGpgg 3 0)
        [(psK kindsGpgg 1 0, psK kindsGpgg 1 1), (psK kindsGpgg 0 0, psK kindsGpgg 2 0)]]

theorem invs_gpgg_invol : ∀ τ ∈ involutionsGpgg, IsInvolK τ := by decide +kernel

theorem invs_gpgg_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsGpgg),
    IsInvolK τ → τ ∈ involutionsGpgg := by decide +kernel

/-- The 1PI contractions of `gpgg`. -/
def onePIGpgg : List (Contraction 1 1 kindsGpgg) :=
  [⟨(fermionPermK kindsGpgg [fvK kindsGpgg 3, fvK kindsGpgg 2, fvK kindsGpgg 0],
      photonPermK kindsGpgg (psK kindsGpgg 2 0)
        [(psK kindsGpgg 1 1, psK kindsGpgg 3 0), (psK kindsGpgg 0 0, psK kindsGpgg 1 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGpgg [fvK kindsGpgg 3, fvK kindsGpgg 2, fvK kindsGpgg 0],
      photonPermK kindsGpgg (psK kindsGpgg 2 0)
        [(psK kindsGpgg 1 0, psK kindsGpgg 3 0), (psK kindsGpgg 0 0, psK kindsGpgg 1 1)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGpgg [fvK kindsGpgg 2, fvK kindsGpgg 3, fvK kindsGpgg 0],
      photonPermK kindsGpgg (psK kindsGpgg 3 0)
        [(psK kindsGpgg 1 1, psK kindsGpgg 2 0), (psK kindsGpgg 0 0, psK kindsGpgg 1 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGpgg [fvK kindsGpgg 2, fvK kindsGpgg 3, fvK kindsGpgg 0],
      photonPermK kindsGpgg (psK kindsGpgg 3 0)
        [(psK kindsGpgg 1 0, psK kindsGpgg 2 0), (psK kindsGpgg 0 0, psK kindsGpgg 1 1)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGpgg [fvK kindsGpgg 0, fvK kindsGpgg 3, fvK kindsGpgg 2],
      photonPermK kindsGpgg (psK kindsGpgg 3 0)
        [(psK kindsGpgg 1 1, psK kindsGpgg 2 0), (psK kindsGpgg 0 0, psK kindsGpgg 1 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGpgg [fvK kindsGpgg 0, fvK kindsGpgg 3, fvK kindsGpgg 2],
      photonPermK kindsGpgg (psK kindsGpgg 3 0)
        [(psK kindsGpgg 1 0, psK kindsGpgg 2 0), (psK kindsGpgg 0 0, psK kindsGpgg 1 1)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGpgg [fvK kindsGpgg 3, fvK kindsGpgg 0, fvK kindsGpgg 2],
      photonPermK kindsGpgg (psK kindsGpgg 0 0)
        [(psK kindsGpgg 1 1, psK kindsGpgg 3 0), (psK kindsGpgg 1 0, psK kindsGpgg 2 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGpgg [fvK kindsGpgg 3, fvK kindsGpgg 0, fvK kindsGpgg 2],
      photonPermK kindsGpgg (psK kindsGpgg 0 0)
        [(psK kindsGpgg 1 1, psK kindsGpgg 2 0), (psK kindsGpgg 1 0, psK kindsGpgg 3 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGpgg [fvK kindsGpgg 0, fvK kindsGpgg 2, fvK kindsGpgg 3],
      photonPermK kindsGpgg (psK kindsGpgg 2 0)
        [(psK kindsGpgg 1 1, psK kindsGpgg 3 0), (psK kindsGpgg 0 0, psK kindsGpgg 1 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGpgg [fvK kindsGpgg 0, fvK kindsGpgg 2, fvK kindsGpgg 3],
      photonPermK kindsGpgg (psK kindsGpgg 2 0)
        [(psK kindsGpgg 1 0, psK kindsGpgg 3 0), (psK kindsGpgg 0 0, psK kindsGpgg 1 1)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGpgg [fvK kindsGpgg 2, fvK kindsGpgg 0, fvK kindsGpgg 3],
      photonPermK kindsGpgg (psK kindsGpgg 0 0)
        [(psK kindsGpgg 1 1, psK kindsGpgg 3 0), (psK kindsGpgg 1 0, psK kindsGpgg 2 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGpgg [fvK kindsGpgg 2, fvK kindsGpgg 0, fvK kindsGpgg 3],
      photonPermK kindsGpgg (psK kindsGpgg 0 0)
        [(psK kindsGpgg 1 1, psK kindsGpgg 2 0), (psK kindsGpgg 1 0, psK kindsGpgg 3 0)]), by
          decide +kernel⟩]

theorem onePI_gpgg_nodup : (onePIGpgg).Nodup := by decide +kernel

theorem sign_gpgg : ∀ C ∈ onePIGpgg, fermionSign C = 1 := by decide +kernel

theorem classify_gpgg : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsGpgg),
    ∀ C ∈ withSigmaK involutionsGpgg invs_gpgg_invol σ, IsOnePI C ↔ ∃ D ∈ onePIGpgg, D = C := by
  decide +kernel

/-- A contraction of `gpgg` is 1PI iff it is one of the 12 listed. -/
theorem isOnePI_iff_gpgg (C : Contraction 1 1 kindsGpgg) : IsOnePI C ↔ C ∈ onePIGpgg :=
  (classify_gpgg C.val.1 C (mem_withSigmaK _ invs_gpgg_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `gpgg`, for any instances. -/
theorem sum_isOnePI_gpgg {instF : Fintype (Contraction 1 1 kindsGpgg)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsGpgg))}
    (G : Contraction 1 1 kindsGpgg → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsGpgg)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePIGpgg).map G).sum :=
  sum_isOnePI_of_list _ onePI_gpgg_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_gpgg C)
    sign_gpgg G

end QED.TwoLoop.Enumeration

end
