/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.TwoLoop.EnumerationCountertermBase

/-! # Photon counterterm in the third position in the order-five 1PI enumeration -/

@[expose] public section

namespace QED.TwoLoop.Enumeration

open QED.WickModel

/-! ### `ggpg` -/

/-- The kind sequence `ggpg`. -/
def kindsGgpg : Fin 4 → Wick.VertexKind := ![.gauge, .gauge, .photonCt, .gauge]

/-- The photon pairings of `ggpg`. -/
def involutionsGgpg : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsGgpg)) :=
  [photonPermK kindsGgpg (psK kindsGgpg 0 0)
        [(psK kindsGgpg 2 1, psK kindsGgpg 3 0), (psK kindsGgpg 1 0, psK kindsGgpg 2 0)],
    photonPermK kindsGgpg (psK kindsGgpg 0 0)
        [(psK kindsGgpg 2 0, psK kindsGgpg 3 0), (psK kindsGgpg 1 0, psK kindsGgpg 2 1)],
    photonPermK kindsGgpg (psK kindsGgpg 0 0)
        [(psK kindsGgpg 2 0, psK kindsGgpg 2 1), (psK kindsGgpg 1 0, psK kindsGgpg 3 0)],
    photonPermK kindsGgpg (psK kindsGgpg 1 0)
        [(psK kindsGgpg 2 1, psK kindsGgpg 3 0), (psK kindsGgpg 0 0, psK kindsGgpg 2 0)],
    photonPermK kindsGgpg (psK kindsGgpg 1 0)
        [(psK kindsGgpg 2 0, psK kindsGgpg 3 0), (psK kindsGgpg 0 0, psK kindsGgpg 2 1)],
    photonPermK kindsGgpg (psK kindsGgpg 1 0)
        [(psK kindsGgpg 2 0, psK kindsGgpg 2 1), (psK kindsGgpg 0 0, psK kindsGgpg 3 0)],
    photonPermK kindsGgpg (psK kindsGgpg 2 0)
        [(psK kindsGgpg 2 1, psK kindsGgpg 3 0), (psK kindsGgpg 0 0, psK kindsGgpg 1 0)],
    photonPermK kindsGgpg (psK kindsGgpg 2 0)
        [(psK kindsGgpg 1 0, psK kindsGgpg 3 0), (psK kindsGgpg 0 0, psK kindsGgpg 2 1)],
    photonPermK kindsGgpg (psK kindsGgpg 2 0)
        [(psK kindsGgpg 1 0, psK kindsGgpg 2 1), (psK kindsGgpg 0 0, psK kindsGgpg 3 0)],
    photonPermK kindsGgpg (psK kindsGgpg 2 1)
        [(psK kindsGgpg 2 0, psK kindsGgpg 3 0), (psK kindsGgpg 0 0, psK kindsGgpg 1 0)],
    photonPermK kindsGgpg (psK kindsGgpg 2 1)
        [(psK kindsGgpg 1 0, psK kindsGgpg 3 0), (psK kindsGgpg 0 0, psK kindsGgpg 2 0)],
    photonPermK kindsGgpg (psK kindsGgpg 2 1)
        [(psK kindsGgpg 1 0, psK kindsGgpg 2 0), (psK kindsGgpg 0 0, psK kindsGgpg 3 0)],
    photonPermK kindsGgpg (psK kindsGgpg 3 0)
        [(psK kindsGgpg 2 0, psK kindsGgpg 2 1), (psK kindsGgpg 0 0, psK kindsGgpg 1 0)],
    photonPermK kindsGgpg (psK kindsGgpg 3 0)
        [(psK kindsGgpg 1 0, psK kindsGgpg 2 1), (psK kindsGgpg 0 0, psK kindsGgpg 2 0)],
    photonPermK kindsGgpg (psK kindsGgpg 3 0)
        [(psK kindsGgpg 1 0, psK kindsGgpg 2 0), (psK kindsGgpg 0 0, psK kindsGgpg 2 1)]]

theorem invs_ggpg_invol : ∀ τ ∈ involutionsGgpg, IsInvolK τ := by decide +kernel

theorem invs_ggpg_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsGgpg),
    IsInvolK τ → τ ∈ involutionsGgpg := by decide +kernel

/-- The 1PI contractions of `ggpg`. -/
def onePIGgpg : List (Contraction 1 1 kindsGgpg) :=
  [⟨(fermionPermK kindsGgpg [fvK kindsGgpg 3, fvK kindsGgpg 1, fvK kindsGgpg 0],
      photonPermK kindsGgpg (psK kindsGgpg 1 0)
        [(psK kindsGgpg 2 1, psK kindsGgpg 3 0), (psK kindsGgpg 0 0, psK kindsGgpg 2 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGgpg [fvK kindsGgpg 3, fvK kindsGgpg 1, fvK kindsGgpg 0],
      photonPermK kindsGgpg (psK kindsGgpg 1 0)
        [(psK kindsGgpg 2 0, psK kindsGgpg 3 0), (psK kindsGgpg 0 0, psK kindsGgpg 2 1)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGgpg [fvK kindsGgpg 1, fvK kindsGgpg 3, fvK kindsGgpg 0],
      photonPermK kindsGgpg (psK kindsGgpg 3 0)
        [(psK kindsGgpg 1 0, psK kindsGgpg 2 1), (psK kindsGgpg 0 0, psK kindsGgpg 2 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGgpg [fvK kindsGgpg 1, fvK kindsGgpg 3, fvK kindsGgpg 0],
      photonPermK kindsGgpg (psK kindsGgpg 3 0)
        [(psK kindsGgpg 1 0, psK kindsGgpg 2 0), (psK kindsGgpg 0 0, psK kindsGgpg 2 1)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGgpg [fvK kindsGgpg 0, fvK kindsGgpg 3, fvK kindsGgpg 1],
      photonPermK kindsGgpg (psK kindsGgpg 3 0)
        [(psK kindsGgpg 1 0, psK kindsGgpg 2 1), (psK kindsGgpg 0 0, psK kindsGgpg 2 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGgpg [fvK kindsGgpg 0, fvK kindsGgpg 3, fvK kindsGgpg 1],
      photonPermK kindsGgpg (psK kindsGgpg 3 0)
        [(psK kindsGgpg 1 0, psK kindsGgpg 2 0), (psK kindsGgpg 0 0, psK kindsGgpg 2 1)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGgpg [fvK kindsGgpg 3, fvK kindsGgpg 0, fvK kindsGgpg 1],
      photonPermK kindsGgpg (psK kindsGgpg 0 0)
        [(psK kindsGgpg 2 1, psK kindsGgpg 3 0), (psK kindsGgpg 1 0, psK kindsGgpg 2 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGgpg [fvK kindsGgpg 3, fvK kindsGgpg 0, fvK kindsGgpg 1],
      photonPermK kindsGgpg (psK kindsGgpg 0 0)
        [(psK kindsGgpg 2 0, psK kindsGgpg 3 0), (psK kindsGgpg 1 0, psK kindsGgpg 2 1)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGgpg [fvK kindsGgpg 0, fvK kindsGgpg 1, fvK kindsGgpg 3],
      photonPermK kindsGgpg (psK kindsGgpg 1 0)
        [(psK kindsGgpg 2 1, psK kindsGgpg 3 0), (psK kindsGgpg 0 0, psK kindsGgpg 2 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGgpg [fvK kindsGgpg 0, fvK kindsGgpg 1, fvK kindsGgpg 3],
      photonPermK kindsGgpg (psK kindsGgpg 1 0)
        [(psK kindsGgpg 2 0, psK kindsGgpg 3 0), (psK kindsGgpg 0 0, psK kindsGgpg 2 1)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGgpg [fvK kindsGgpg 1, fvK kindsGgpg 0, fvK kindsGgpg 3],
      photonPermK kindsGgpg (psK kindsGgpg 0 0)
        [(psK kindsGgpg 2 1, psK kindsGgpg 3 0), (psK kindsGgpg 1 0, psK kindsGgpg 2 0)]), by
          decide +kernel⟩,
    ⟨(fermionPermK kindsGgpg [fvK kindsGgpg 1, fvK kindsGgpg 0, fvK kindsGgpg 3],
      photonPermK kindsGgpg (psK kindsGgpg 0 0)
        [(psK kindsGgpg 2 0, psK kindsGgpg 3 0), (psK kindsGgpg 1 0, psK kindsGgpg 2 1)]), by
          decide +kernel⟩]

theorem onePI_ggpg_nodup : (onePIGgpg).Nodup := by decide +kernel

theorem sign_ggpg : ∀ C ∈ onePIGgpg, fermionSign C = 1 := by decide +kernel

theorem classify_ggpg : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsGgpg),
    ∀ C ∈ withSigmaK involutionsGgpg invs_ggpg_invol σ, IsOnePI C ↔ ∃ D ∈ onePIGgpg, D = C := by
  decide +kernel

/-- A contraction of `ggpg` is 1PI iff it is one of the 12 listed. -/
theorem isOnePI_iff_ggpg (C : Contraction 1 1 kindsGgpg) : IsOnePI C ↔ C ∈ onePIGgpg :=
  (classify_ggpg C.val.1 C (mem_withSigmaK _ invs_ggpg_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `ggpg`, for any instances. -/
theorem sum_isOnePI_ggpg {instF : Fintype (Contraction 1 1 kindsGgpg)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsGgpg))}
    (G : Contraction 1 1 kindsGgpg → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsGgpg)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePIGgpg).map G).sum :=
  sum_isOnePI_of_list _ onePI_ggpg_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_ggpg C)
    sign_ggpg G

end QED.TwoLoop.Enumeration

end
