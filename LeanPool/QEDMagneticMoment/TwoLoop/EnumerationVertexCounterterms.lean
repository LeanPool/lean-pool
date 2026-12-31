/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.TwoLoop.EnumerationCountertermBase

/-! # Vertex counterterms in the order-five 1PI enumeration -/

@[expose] public section

namespace QED.TwoLoop.Enumeration

open QED.WickModel

/-! ### `ggC` -/

/-- The kind sequence `ggC`. -/
def kindsGgC : Fin 3 → Wick.VertexKind := ![.gauge, .gauge, .gaugeCt]

/-- The photon pairings of `ggC`. -/
def involutionsGgC : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsGgC)) :=
  [photonPermK kindsGgC (psK kindsGgC 0 0)
        [(psK kindsGgC 1 0, psK kindsGgC 2 0)],
    photonPermK kindsGgC (psK kindsGgC 1 0)
        [(psK kindsGgC 0 0, psK kindsGgC 2 0)],
    photonPermK kindsGgC (psK kindsGgC 2 0)
        [(psK kindsGgC 0 0, psK kindsGgC 1 0)]]

theorem invs_ggC_invol : ∀ τ ∈ involutionsGgC, IsInvolK τ := by decide +kernel

theorem invs_ggC_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsGgC),
    IsInvolK τ → τ ∈ involutionsGgC := by decide +kernel

/-- The 1PI contractions of `ggC`. -/
def onePIGgC : List (Contraction 1 1 kindsGgC) :=
  [⟨(fermionPermK kindsGgC [fvK kindsGgC 2, fvK kindsGgC 1, fvK kindsGgC 0],
      photonPermK kindsGgC (psK kindsGgC 1 0)
        [(psK kindsGgC 0 0, psK kindsGgC 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGgC [fvK kindsGgC 1, fvK kindsGgC 2, fvK kindsGgC 0],
      photonPermK kindsGgC (psK kindsGgC 2 0)
        [(psK kindsGgC 0 0, psK kindsGgC 1 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGgC [fvK kindsGgC 0, fvK kindsGgC 2, fvK kindsGgC 1],
      photonPermK kindsGgC (psK kindsGgC 2 0)
        [(psK kindsGgC 0 0, psK kindsGgC 1 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGgC [fvK kindsGgC 2, fvK kindsGgC 0, fvK kindsGgC 1],
      photonPermK kindsGgC (psK kindsGgC 0 0)
        [(psK kindsGgC 1 0, psK kindsGgC 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGgC [fvK kindsGgC 0, fvK kindsGgC 1, fvK kindsGgC 2],
      photonPermK kindsGgC (psK kindsGgC 1 0)
        [(psK kindsGgC 0 0, psK kindsGgC 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGgC [fvK kindsGgC 1, fvK kindsGgC 0, fvK kindsGgC 2],
      photonPermK kindsGgC (psK kindsGgC 0 0)
        [(psK kindsGgC 1 0, psK kindsGgC 2 0)]), by decide +kernel⟩]

theorem onePI_ggC_nodup : (onePIGgC).Nodup := by decide +kernel

theorem sign_ggC : ∀ C ∈ onePIGgC, fermionSign C = 1 := by decide +kernel

theorem classify_ggC : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsGgC),
    ∀ C ∈ withSigmaK involutionsGgC invs_ggC_invol σ, IsOnePI C ↔ ∃ D ∈ onePIGgC, D = C := by
  decide +kernel

/-- A contraction of `ggC` is 1PI iff it is one of the 6 listed. -/
theorem isOnePI_iff_ggC (C : Contraction 1 1 kindsGgC) : IsOnePI C ↔ C ∈ onePIGgC :=
  (classify_ggC C.val.1 C (mem_withSigmaK _ invs_ggC_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `ggC`, for any instances. -/
theorem sum_isOnePI_ggC {instF : Fintype (Contraction 1 1 kindsGgC)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsGgC))}
    (G : Contraction 1 1 kindsGgC → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsGgC)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePIGgC).map G).sum :=
  sum_isOnePI_of_list _ onePI_ggC_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_ggC C)
    sign_ggC G

/-! ### `gCg` -/

/-- The kind sequence `gCg`. -/
def kindsGCg : Fin 3 → Wick.VertexKind := ![.gauge, .gaugeCt, .gauge]

/-- The photon pairings of `gCg`. -/
def involutionsGCg : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsGCg)) :=
  [photonPermK kindsGCg (psK kindsGCg 0 0)
        [(psK kindsGCg 1 0, psK kindsGCg 2 0)],
    photonPermK kindsGCg (psK kindsGCg 1 0)
        [(psK kindsGCg 0 0, psK kindsGCg 2 0)],
    photonPermK kindsGCg (psK kindsGCg 2 0)
        [(psK kindsGCg 0 0, psK kindsGCg 1 0)]]

theorem invs_gCg_invol : ∀ τ ∈ involutionsGCg, IsInvolK τ := by decide +kernel

theorem invs_gCg_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsGCg),
    IsInvolK τ → τ ∈ involutionsGCg := by decide +kernel

/-- The 1PI contractions of `gCg`. -/
def onePIGCg : List (Contraction 1 1 kindsGCg) :=
  [⟨(fermionPermK kindsGCg [fvK kindsGCg 2, fvK kindsGCg 1, fvK kindsGCg 0],
      photonPermK kindsGCg (psK kindsGCg 1 0)
        [(psK kindsGCg 0 0, psK kindsGCg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGCg [fvK kindsGCg 1, fvK kindsGCg 2, fvK kindsGCg 0],
      photonPermK kindsGCg (psK kindsGCg 2 0)
        [(psK kindsGCg 0 0, psK kindsGCg 1 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGCg [fvK kindsGCg 0, fvK kindsGCg 2, fvK kindsGCg 1],
      photonPermK kindsGCg (psK kindsGCg 2 0)
        [(psK kindsGCg 0 0, psK kindsGCg 1 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGCg [fvK kindsGCg 2, fvK kindsGCg 0, fvK kindsGCg 1],
      photonPermK kindsGCg (psK kindsGCg 0 0)
        [(psK kindsGCg 1 0, psK kindsGCg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGCg [fvK kindsGCg 0, fvK kindsGCg 1, fvK kindsGCg 2],
      photonPermK kindsGCg (psK kindsGCg 1 0)
        [(psK kindsGCg 0 0, psK kindsGCg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGCg [fvK kindsGCg 1, fvK kindsGCg 0, fvK kindsGCg 2],
      photonPermK kindsGCg (psK kindsGCg 0 0)
        [(psK kindsGCg 1 0, psK kindsGCg 2 0)]), by decide +kernel⟩]

theorem onePI_gCg_nodup : (onePIGCg).Nodup := by decide +kernel

theorem sign_gCg : ∀ C ∈ onePIGCg, fermionSign C = 1 := by decide +kernel

theorem classify_gCg : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsGCg),
    ∀ C ∈ withSigmaK involutionsGCg invs_gCg_invol σ, IsOnePI C ↔ ∃ D ∈ onePIGCg, D = C := by
  decide +kernel

/-- A contraction of `gCg` is 1PI iff it is one of the 6 listed. -/
theorem isOnePI_iff_gCg (C : Contraction 1 1 kindsGCg) : IsOnePI C ↔ C ∈ onePIGCg :=
  (classify_gCg C.val.1 C (mem_withSigmaK _ invs_gCg_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `gCg`, for any instances. -/
theorem sum_isOnePI_gCg {instF : Fintype (Contraction 1 1 kindsGCg)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsGCg))}
    (G : Contraction 1 1 kindsGCg → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsGCg)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePIGCg).map G).sum :=
  sum_isOnePI_of_list _ onePI_gCg_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_gCg C)
    sign_gCg G

/-! ### `Cgg` -/

/-- The kind sequence `Cgg`. -/
def kindsCgg : Fin 3 → Wick.VertexKind := ![.gaugeCt, .gauge, .gauge]

/-- The photon pairings of `Cgg`. -/
def involutionsCgg : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsCgg)) :=
  [photonPermK kindsCgg (psK kindsCgg 0 0)
        [(psK kindsCgg 1 0, psK kindsCgg 2 0)],
    photonPermK kindsCgg (psK kindsCgg 1 0)
        [(psK kindsCgg 0 0, psK kindsCgg 2 0)],
    photonPermK kindsCgg (psK kindsCgg 2 0)
        [(psK kindsCgg 0 0, psK kindsCgg 1 0)]]

theorem invs_Cgg_invol : ∀ τ ∈ involutionsCgg, IsInvolK τ := by decide +kernel

theorem invs_Cgg_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsCgg),
    IsInvolK τ → τ ∈ involutionsCgg := by decide +kernel

/-- The 1PI contractions of `Cgg`. -/
def onePICgg : List (Contraction 1 1 kindsCgg) :=
  [⟨(fermionPermK kindsCgg [fvK kindsCgg 2, fvK kindsCgg 1, fvK kindsCgg 0],
      photonPermK kindsCgg (psK kindsCgg 1 0)
        [(psK kindsCgg 0 0, psK kindsCgg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsCgg [fvK kindsCgg 1, fvK kindsCgg 2, fvK kindsCgg 0],
      photonPermK kindsCgg (psK kindsCgg 2 0)
        [(psK kindsCgg 0 0, psK kindsCgg 1 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsCgg [fvK kindsCgg 0, fvK kindsCgg 2, fvK kindsCgg 1],
      photonPermK kindsCgg (psK kindsCgg 2 0)
        [(psK kindsCgg 0 0, psK kindsCgg 1 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsCgg [fvK kindsCgg 2, fvK kindsCgg 0, fvK kindsCgg 1],
      photonPermK kindsCgg (psK kindsCgg 0 0)
        [(psK kindsCgg 1 0, psK kindsCgg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsCgg [fvK kindsCgg 0, fvK kindsCgg 1, fvK kindsCgg 2],
      photonPermK kindsCgg (psK kindsCgg 1 0)
        [(psK kindsCgg 0 0, psK kindsCgg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsCgg [fvK kindsCgg 1, fvK kindsCgg 0, fvK kindsCgg 2],
      photonPermK kindsCgg (psK kindsCgg 0 0)
        [(psK kindsCgg 1 0, psK kindsCgg 2 0)]), by decide +kernel⟩]

theorem onePI_Cgg_nodup : (onePICgg).Nodup := by decide +kernel

theorem sign_Cgg : ∀ C ∈ onePICgg, fermionSign C = 1 := by decide +kernel

theorem classify_Cgg : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsCgg),
    ∀ C ∈ withSigmaK involutionsCgg invs_Cgg_invol σ, IsOnePI C ↔ ∃ D ∈ onePICgg, D = C := by
  decide +kernel

/-- A contraction of `Cgg` is 1PI iff it is one of the 6 listed. -/
theorem isOnePI_iff_Cgg (C : Contraction 1 1 kindsCgg) : IsOnePI C ↔ C ∈ onePICgg :=
  (classify_Cgg C.val.1 C (mem_withSigmaK _ invs_Cgg_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `Cgg`, for any instances. -/
theorem sum_isOnePI_Cgg {instF : Fintype (Contraction 1 1 kindsCgg)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsCgg))}
    (G : Contraction 1 1 kindsCgg → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsCgg)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePICgg).map G).sum :=
  sum_isOnePI_of_list _ onePI_Cgg_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_Cgg C)
    sign_Cgg G

end QED.TwoLoop.Enumeration

end
