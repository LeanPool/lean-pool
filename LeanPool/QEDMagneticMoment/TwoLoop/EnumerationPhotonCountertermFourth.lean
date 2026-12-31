/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.TwoLoop.EnumerationCountertermBase

/-! # Photon counterterm in the fourth position in the order-five 1PI enumeration -/

@[expose] public section

namespace QED.TwoLoop.Enumeration

open QED.WickModel

/-! ### `gggp` -/

/-- The kind sequence `gggp`. -/
def kindsGggp : Fin 4 → Wick.VertexKind := ![.gauge, .gauge, .gauge, .photonCt]

/-- The photon pairings of `gggp`. -/
def involutionsGggp : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsGggp)) :=
  [photonPermK kindsGggp (psK kindsGggp 0 0)
        [(psK kindsGggp 3 0, psK kindsGggp 3 1), (psK kindsGggp 1 0, psK kindsGggp 2 0)],
    photonPermK kindsGggp (psK kindsGggp 0 0)
        [(psK kindsGggp 2 0, psK kindsGggp 3 1), (psK kindsGggp 1 0, psK kindsGggp 3 0)],
    photonPermK kindsGggp (psK kindsGggp 0 0)
        [(psK kindsGggp 2 0, psK kindsGggp 3 0), (psK kindsGggp 1 0, psK kindsGggp 3 1)],
    photonPermK kindsGggp (psK kindsGggp 1 0)
        [(psK kindsGggp 3 0, psK kindsGggp 3 1), (psK kindsGggp 0 0, psK kindsGggp 2 0)],
    photonPermK kindsGggp (psK kindsGggp 1 0)
        [(psK kindsGggp 2 0, psK kindsGggp 3 1), (psK kindsGggp 0 0, psK kindsGggp 3 0)],
    photonPermK kindsGggp (psK kindsGggp 1 0)
        [(psK kindsGggp 2 0, psK kindsGggp 3 0), (psK kindsGggp 0 0, psK kindsGggp 3 1)],
    photonPermK kindsGggp (psK kindsGggp 2 0)
        [(psK kindsGggp 3 0, psK kindsGggp 3 1), (psK kindsGggp 0 0, psK kindsGggp 1 0)],
    photonPermK kindsGggp (psK kindsGggp 2 0)
        [(psK kindsGggp 1 0, psK kindsGggp 3 1), (psK kindsGggp 0 0, psK kindsGggp 3 0)],
    photonPermK kindsGggp (psK kindsGggp 2 0)
        [(psK kindsGggp 1 0, psK kindsGggp 3 0), (psK kindsGggp 0 0, psK kindsGggp 3 1)],
    photonPermK kindsGggp (psK kindsGggp 3 0)
        [(psK kindsGggp 2 0, psK kindsGggp 3 1), (psK kindsGggp 0 0, psK kindsGggp 1 0)],
    photonPermK kindsGggp (psK kindsGggp 3 0)
        [(psK kindsGggp 1 0, psK kindsGggp 3 1), (psK kindsGggp 0 0, psK kindsGggp 2 0)],
    photonPermK kindsGggp (psK kindsGggp 3 0)
        [(psK kindsGggp 1 0, psK kindsGggp 2 0), (psK kindsGggp 0 0, psK kindsGggp 3 1)],
    photonPermK kindsGggp (psK kindsGggp 3 1)
        [(psK kindsGggp 2 0, psK kindsGggp 3 0), (psK kindsGggp 0 0, psK kindsGggp 1 0)],
    photonPermK kindsGggp (psK kindsGggp 3 1)
        [(psK kindsGggp 1 0, psK kindsGggp 3 0), (psK kindsGggp 0 0, psK kindsGggp 2 0)],
    photonPermK kindsGggp (psK kindsGggp 3 1)
        [(psK kindsGggp 1 0, psK kindsGggp 2 0), (psK kindsGggp 0 0, psK kindsGggp 3 0)]]

theorem invs_gggp_invol : ∀ τ ∈ involutionsGggp, IsInvolK τ := by decide +kernel

theorem invs_gggp_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsGggp),
    IsInvolK τ → τ ∈ involutionsGggp := by decide +kernel

/-- The 1PI contractions of `gggp`. -/
def onePIGggp : List (Contraction 1 1 kindsGggp) :=
  [⟨(fermionPermK kindsGggp [fvK kindsGggp 2, fvK kindsGggp 1, fvK kindsGggp 0],
      photonPermK kindsGggp (psK kindsGggp 1 0)
        [(psK kindsGggp 2 0, psK kindsGggp 3 1), (psK kindsGggp 0 0, psK kindsGggp 3 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGggp [fvK kindsGggp 2, fvK kindsGggp 1, fvK kindsGggp 0],
      photonPermK kindsGggp (psK kindsGggp 1 0)
        [(psK kindsGggp 2 0, psK kindsGggp 3 0), (psK kindsGggp 0 0, psK kindsGggp 3 1)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGggp [fvK kindsGggp 1, fvK kindsGggp 2, fvK kindsGggp 0],
      photonPermK kindsGggp (psK kindsGggp 2 0)
        [(psK kindsGggp 1 0, psK kindsGggp 3 1), (psK kindsGggp 0 0, psK kindsGggp 3 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGggp [fvK kindsGggp 1, fvK kindsGggp 2, fvK kindsGggp 0],
      photonPermK kindsGggp (psK kindsGggp 2 0)
        [(psK kindsGggp 1 0, psK kindsGggp 3 0), (psK kindsGggp 0 0, psK kindsGggp 3 1)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGggp [fvK kindsGggp 0, fvK kindsGggp 2, fvK kindsGggp 1],
      photonPermK kindsGggp (psK kindsGggp 2 0)
        [(psK kindsGggp 1 0, psK kindsGggp 3 1), (psK kindsGggp 0 0, psK kindsGggp 3 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGggp [fvK kindsGggp 0, fvK kindsGggp 2, fvK kindsGggp 1],
      photonPermK kindsGggp (psK kindsGggp 2 0)
        [(psK kindsGggp 1 0, psK kindsGggp 3 0), (psK kindsGggp 0 0, psK kindsGggp 3 1)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGggp [fvK kindsGggp 2, fvK kindsGggp 0, fvK kindsGggp 1],
      photonPermK kindsGggp (psK kindsGggp 0 0)
        [(psK kindsGggp 2 0, psK kindsGggp 3 1), (psK kindsGggp 1 0, psK kindsGggp 3 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGggp [fvK kindsGggp 2, fvK kindsGggp 0, fvK kindsGggp 1],
      photonPermK kindsGggp (psK kindsGggp 0 0)
        [(psK kindsGggp 2 0, psK kindsGggp 3 0), (psK kindsGggp 1 0, psK kindsGggp 3 1)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGggp [fvK kindsGggp 0, fvK kindsGggp 1, fvK kindsGggp 2],
      photonPermK kindsGggp (psK kindsGggp 1 0)
        [(psK kindsGggp 2 0, psK kindsGggp 3 1), (psK kindsGggp 0 0, psK kindsGggp 3 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGggp [fvK kindsGggp 0, fvK kindsGggp 1, fvK kindsGggp 2],
      photonPermK kindsGggp (psK kindsGggp 1 0)
        [(psK kindsGggp 2 0, psK kindsGggp 3 0), (psK kindsGggp 0 0, psK kindsGggp 3 1)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGggp [fvK kindsGggp 1, fvK kindsGggp 0, fvK kindsGggp 2],
      photonPermK kindsGggp (psK kindsGggp 0 0)
        [(psK kindsGggp 2 0, psK kindsGggp 3 1), (psK kindsGggp 1 0, psK kindsGggp 3 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGggp [fvK kindsGggp 1, fvK kindsGggp 0, fvK kindsGggp 2],
      photonPermK kindsGggp (psK kindsGggp 0 0)
        [(psK kindsGggp 2 0, psK kindsGggp 3 0), (psK kindsGggp 1 0, psK kindsGggp 3 1)]), by
          decide +kernel⟩]

theorem onePI_gggp_nodup : (onePIGggp).Nodup := by decide +kernel

theorem sign_gggp : ∀ C ∈ onePIGggp, fermionSign C = 1 := by decide +kernel

theorem classify_gggp : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsGggp),
    ∀ C ∈ withSigmaK involutionsGggp invs_gggp_invol σ, IsOnePI C ↔ ∃ D ∈ onePIGggp, D = C := by
  decide +kernel

/-- A contraction of `gggp` is 1PI iff it is one of the 12 listed. -/
theorem isOnePI_iff_gggp (C : Contraction 1 1 kindsGggp) : IsOnePI C ↔ C ∈ onePIGggp :=
  (classify_gggp C.val.1 C (mem_withSigmaK _ invs_gggp_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `gggp`, for any instances. -/
theorem sum_isOnePI_gggp {instF : Fintype (Contraction 1 1 kindsGggp)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsGggp))}
    (G : Contraction 1 1 kindsGggp → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsGggp)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePIGggp).map G).sum :=
  sum_isOnePI_of_list _ onePI_gggp_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_gggp C)
    sign_gggp G

end QED.TwoLoop.Enumeration

end
