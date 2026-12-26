/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.TwoLoop.EnumerationCountertermBase

/-! # Photon counterterm in the first position in the order-five 1PI enumeration -/

@[expose] public section

namespace QED.TwoLoop.Enumeration

open QED.WickModel

/-! ### `pggg` -/

/-- The kind sequence `pggg`. -/
def kindsPggg : Fin 4 → Wick.VertexKind := ![.photonCt, .gauge, .gauge, .gauge]

/-- The photon pairings of `pggg`. -/
def involutionsPggg : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsPggg)) :=
  [photonPermK kindsPggg (psK kindsPggg 0 0)
        [(psK kindsPggg 2 0, psK kindsPggg 3 0), (psK kindsPggg 0 1, psK kindsPggg 1 0)],
    photonPermK kindsPggg (psK kindsPggg 0 0)
        [(psK kindsPggg 1 0, psK kindsPggg 3 0), (psK kindsPggg 0 1, psK kindsPggg 2 0)],
    photonPermK kindsPggg (psK kindsPggg 0 0)
        [(psK kindsPggg 1 0, psK kindsPggg 2 0), (psK kindsPggg 0 1, psK kindsPggg 3 0)],
    photonPermK kindsPggg (psK kindsPggg 0 1)
        [(psK kindsPggg 2 0, psK kindsPggg 3 0), (psK kindsPggg 0 0, psK kindsPggg 1 0)],
    photonPermK kindsPggg (psK kindsPggg 0 1)
        [(psK kindsPggg 1 0, psK kindsPggg 3 0), (psK kindsPggg 0 0, psK kindsPggg 2 0)],
    photonPermK kindsPggg (psK kindsPggg 0 1)
        [(psK kindsPggg 1 0, psK kindsPggg 2 0), (psK kindsPggg 0 0, psK kindsPggg 3 0)],
    photonPermK kindsPggg (psK kindsPggg 1 0)
        [(psK kindsPggg 2 0, psK kindsPggg 3 0), (psK kindsPggg 0 0, psK kindsPggg 0 1)],
    photonPermK kindsPggg (psK kindsPggg 1 0)
        [(psK kindsPggg 0 1, psK kindsPggg 3 0), (psK kindsPggg 0 0, psK kindsPggg 2 0)],
    photonPermK kindsPggg (psK kindsPggg 1 0)
        [(psK kindsPggg 0 1, psK kindsPggg 2 0), (psK kindsPggg 0 0, psK kindsPggg 3 0)],
    photonPermK kindsPggg (psK kindsPggg 2 0)
        [(psK kindsPggg 1 0, psK kindsPggg 3 0), (psK kindsPggg 0 0, psK kindsPggg 0 1)],
    photonPermK kindsPggg (psK kindsPggg 2 0)
        [(psK kindsPggg 0 1, psK kindsPggg 3 0), (psK kindsPggg 0 0, psK kindsPggg 1 0)],
    photonPermK kindsPggg (psK kindsPggg 2 0)
        [(psK kindsPggg 0 1, psK kindsPggg 1 0), (psK kindsPggg 0 0, psK kindsPggg 3 0)],
    photonPermK kindsPggg (psK kindsPggg 3 0)
        [(psK kindsPggg 1 0, psK kindsPggg 2 0), (psK kindsPggg 0 0, psK kindsPggg 0 1)],
    photonPermK kindsPggg (psK kindsPggg 3 0)
        [(psK kindsPggg 0 1, psK kindsPggg 2 0), (psK kindsPggg 0 0, psK kindsPggg 1 0)],
    photonPermK kindsPggg (psK kindsPggg 3 0)
        [(psK kindsPggg 0 1, psK kindsPggg 1 0), (psK kindsPggg 0 0, psK kindsPggg 2 0)]]

theorem invs_pggg_invol : ∀ τ ∈ involutionsPggg, IsInvolK τ := by decide +kernel

theorem invs_pggg_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsPggg),
    IsInvolK τ → τ ∈ involutionsPggg := by decide +kernel

/-- The 1PI contractions of `pggg`. -/
def onePIPggg : List (Contraction 1 1 kindsPggg) :=
  [⟨(fermionPermK kindsPggg [fvK kindsPggg 3, fvK kindsPggg 2, fvK kindsPggg 1],
      photonPermK kindsPggg (psK kindsPggg 2 0)
        [(psK kindsPggg 0 1, psK kindsPggg 3 0), (psK kindsPggg 0 0, psK kindsPggg 1 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsPggg [fvK kindsPggg 3, fvK kindsPggg 2, fvK kindsPggg 1],
      photonPermK kindsPggg (psK kindsPggg 2 0)
        [(psK kindsPggg 0 1, psK kindsPggg 1 0), (psK kindsPggg 0 0, psK kindsPggg 3 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsPggg [fvK kindsPggg 2, fvK kindsPggg 3, fvK kindsPggg 1],
      photonPermK kindsPggg (psK kindsPggg 3 0)
        [(psK kindsPggg 0 1, psK kindsPggg 2 0), (psK kindsPggg 0 0, psK kindsPggg 1 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsPggg [fvK kindsPggg 2, fvK kindsPggg 3, fvK kindsPggg 1],
      photonPermK kindsPggg (psK kindsPggg 3 0)
        [(psK kindsPggg 0 1, psK kindsPggg 1 0), (psK kindsPggg 0 0, psK kindsPggg 2 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsPggg [fvK kindsPggg 1, fvK kindsPggg 3, fvK kindsPggg 2],
      photonPermK kindsPggg (psK kindsPggg 3 0)
        [(psK kindsPggg 0 1, psK kindsPggg 2 0), (psK kindsPggg 0 0, psK kindsPggg 1 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsPggg [fvK kindsPggg 1, fvK kindsPggg 3, fvK kindsPggg 2],
      photonPermK kindsPggg (psK kindsPggg 3 0)
        [(psK kindsPggg 0 1, psK kindsPggg 1 0), (psK kindsPggg 0 0, psK kindsPggg 2 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsPggg [fvK kindsPggg 3, fvK kindsPggg 1, fvK kindsPggg 2],
      photonPermK kindsPggg (psK kindsPggg 1 0)
        [(psK kindsPggg 0 1, psK kindsPggg 3 0), (psK kindsPggg 0 0, psK kindsPggg 2 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsPggg [fvK kindsPggg 3, fvK kindsPggg 1, fvK kindsPggg 2],
      photonPermK kindsPggg (psK kindsPggg 1 0)
        [(psK kindsPggg 0 1, psK kindsPggg 2 0), (psK kindsPggg 0 0, psK kindsPggg 3 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsPggg [fvK kindsPggg 1, fvK kindsPggg 2, fvK kindsPggg 3],
      photonPermK kindsPggg (psK kindsPggg 2 0)
        [(psK kindsPggg 0 1, psK kindsPggg 3 0), (psK kindsPggg 0 0, psK kindsPggg 1 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsPggg [fvK kindsPggg 1, fvK kindsPggg 2, fvK kindsPggg 3],
      photonPermK kindsPggg (psK kindsPggg 2 0)
        [(psK kindsPggg 0 1, psK kindsPggg 1 0), (psK kindsPggg 0 0, psK kindsPggg 3 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsPggg [fvK kindsPggg 2, fvK kindsPggg 1, fvK kindsPggg 3],
      photonPermK kindsPggg (psK kindsPggg 1 0)
        [(psK kindsPggg 0 1, psK kindsPggg 3 0), (psK kindsPggg 0 0, psK kindsPggg 2 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsPggg [fvK kindsPggg 2, fvK kindsPggg 1, fvK kindsPggg 3],
      photonPermK kindsPggg (psK kindsPggg 1 0)
        [(psK kindsPggg 0 1, psK kindsPggg 2 0), (psK kindsPggg 0 0, psK kindsPggg 3 0)]), by
          decide +kernel⟩]

theorem onePI_pggg_nodup : (onePIPggg).Nodup := by decide +kernel

theorem sign_pggg : ∀ C ∈ onePIPggg, fermionSign C = 1 := by decide +kernel

theorem classify_pggg : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsPggg),
    ∀ C ∈ withSigmaK involutionsPggg invs_pggg_invol σ, IsOnePI C ↔ ∃ D ∈ onePIPggg, D = C := by
  decide +kernel

/-- A contraction of `pggg` is 1PI iff it is one of the 12 listed. -/
theorem isOnePI_iff_pggg (C : Contraction 1 1 kindsPggg) : IsOnePI C ↔ C ∈ onePIPggg :=
  (classify_pggg C.val.1 C (mem_withSigmaK _ invs_pggg_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `pggg`, for any instances. -/
theorem sum_isOnePI_pggg {instF : Fintype (Contraction 1 1 kindsPggg)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsPggg))}
    (G : Contraction 1 1 kindsPggg → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsPggg)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePIPggg).map G).sum :=
  sum_isOnePI_of_list _ onePI_pggg_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_pggg C)
    sign_pggg G

end QED.TwoLoop.Enumeration

end
