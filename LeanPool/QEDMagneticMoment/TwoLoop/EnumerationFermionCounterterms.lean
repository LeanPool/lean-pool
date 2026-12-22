/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.TwoLoop.EnumerationCountertermBase

/-! # Fermion counterterms in the order-five 1PI enumeration -/

@[expose] public section

namespace QED.TwoLoop.Enumeration

open QED.WickModel

/-! ### `gggf` -/

/-- The kind sequence `gggf`. -/
def kindsGggf : Fin 4 → Wick.VertexKind := ![.gauge, .gauge, .gauge, .fermionCt]

/-- The photon pairings of `gggf`. -/
def involutionsGggf : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsGggf)) :=
  [photonPermK kindsGggf (psK kindsGggf 0 0)
        [(psK kindsGggf 1 0, psK kindsGggf 2 0)],
    photonPermK kindsGggf (psK kindsGggf 1 0)
        [(psK kindsGggf 0 0, psK kindsGggf 2 0)],
    photonPermK kindsGggf (psK kindsGggf 2 0)
        [(psK kindsGggf 0 0, psK kindsGggf 1 0)]]

theorem invs_gggf_invol : ∀ τ ∈ involutionsGggf, IsInvolK τ := by decide +kernel

theorem invs_gggf_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsGggf),
    IsInvolK τ → τ ∈ involutionsGggf := by decide +kernel

/-- The 1PI contractions of `gggf`. -/
def onePIGggf : List (Contraction 1 1 kindsGggf) :=
  [⟨(fermionPermK kindsGggf [fvK kindsGggf 2, fvK kindsGggf 3, fvK kindsGggf 1, fvK kindsGggf 0],
      photonPermK kindsGggf (psK kindsGggf 1 0)
        [(psK kindsGggf 0 0, psK kindsGggf 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGggf [fvK kindsGggf 1, fvK kindsGggf 3, fvK kindsGggf 2, fvK kindsGggf 0],
      photonPermK kindsGggf (psK kindsGggf 2 0)
        [(psK kindsGggf 0 0, psK kindsGggf 1 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGggf [fvK kindsGggf 1, fvK kindsGggf 2, fvK kindsGggf 3, fvK kindsGggf 0],
      photonPermK kindsGggf (psK kindsGggf 2 0)
        [(psK kindsGggf 0 0, psK kindsGggf 1 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGggf [fvK kindsGggf 2, fvK kindsGggf 1, fvK kindsGggf 3, fvK kindsGggf 0],
      photonPermK kindsGggf (psK kindsGggf 1 0)
        [(psK kindsGggf 0 0, psK kindsGggf 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGggf [fvK kindsGggf 0, fvK kindsGggf 3, fvK kindsGggf 2, fvK kindsGggf 1],
      photonPermK kindsGggf (psK kindsGggf 2 0)
        [(psK kindsGggf 0 0, psK kindsGggf 1 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGggf [fvK kindsGggf 0, fvK kindsGggf 2, fvK kindsGggf 3, fvK kindsGggf 1],
      photonPermK kindsGggf (psK kindsGggf 2 0)
        [(psK kindsGggf 0 0, psK kindsGggf 1 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGggf [fvK kindsGggf 2, fvK kindsGggf 0, fvK kindsGggf 3, fvK kindsGggf 1],
      photonPermK kindsGggf (psK kindsGggf 0 0)
        [(psK kindsGggf 1 0, psK kindsGggf 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGggf [fvK kindsGggf 2, fvK kindsGggf 3, fvK kindsGggf 0, fvK kindsGggf 1],
      photonPermK kindsGggf (psK kindsGggf 0 0)
        [(psK kindsGggf 1 0, psK kindsGggf 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGggf [fvK kindsGggf 0, fvK kindsGggf 1, fvK kindsGggf 3, fvK kindsGggf 2],
      photonPermK kindsGggf (psK kindsGggf 1 0)
        [(psK kindsGggf 0 0, psK kindsGggf 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGggf [fvK kindsGggf 0, fvK kindsGggf 3, fvK kindsGggf 1, fvK kindsGggf 2],
      photonPermK kindsGggf (psK kindsGggf 1 0)
        [(psK kindsGggf 0 0, psK kindsGggf 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGggf [fvK kindsGggf 1, fvK kindsGggf 0, fvK kindsGggf 3, fvK kindsGggf 2],
      photonPermK kindsGggf (psK kindsGggf 0 0)
        [(psK kindsGggf 1 0, psK kindsGggf 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGggf [fvK kindsGggf 1, fvK kindsGggf 3, fvK kindsGggf 0, fvK kindsGggf 2],
      photonPermK kindsGggf (psK kindsGggf 0 0)
        [(psK kindsGggf 1 0, psK kindsGggf 2 0)]), by decide +kernel⟩]

theorem onePI_gggf_nodup : (onePIGggf).Nodup := by decide +kernel

theorem sign_gggf : ∀ C ∈ onePIGggf, fermionSign C = 1 := by decide +kernel

theorem classify_gggf : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsGggf),
    ∀ C ∈ withSigmaK involutionsGggf invs_gggf_invol σ, IsOnePI C ↔ ∃ D ∈ onePIGggf, D = C := by
  decide +kernel

/-- A contraction of `gggf` is 1PI iff it is one of the 12 listed. -/
theorem isOnePI_iff_gggf (C : Contraction 1 1 kindsGggf) : IsOnePI C ↔ C ∈ onePIGggf :=
  (classify_gggf C.val.1 C (mem_withSigmaK _ invs_gggf_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `gggf`, for any instances. -/
theorem sum_isOnePI_gggf {instF : Fintype (Contraction 1 1 kindsGggf)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsGggf))}
    (G : Contraction 1 1 kindsGggf → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsGggf)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePIGggf).map G).sum :=
  sum_isOnePI_of_list _ onePI_gggf_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_gggf C)
    sign_gggf G

/-! ### `ggfg` -/

/-- The kind sequence `ggfg`. -/
def kindsGgfg : Fin 4 → Wick.VertexKind := ![.gauge, .gauge, .fermionCt, .gauge]

/-- The photon pairings of `ggfg`. -/
def involutionsGgfg : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsGgfg)) :=
  [photonPermK kindsGgfg (psK kindsGgfg 0 0)
        [(psK kindsGgfg 1 0, psK kindsGgfg 3 0)],
    photonPermK kindsGgfg (psK kindsGgfg 1 0)
        [(psK kindsGgfg 0 0, psK kindsGgfg 3 0)],
    photonPermK kindsGgfg (psK kindsGgfg 3 0)
        [(psK kindsGgfg 0 0, psK kindsGgfg 1 0)]]

theorem invs_ggfg_invol : ∀ τ ∈ involutionsGgfg, IsInvolK τ := by decide +kernel

theorem invs_ggfg_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsGgfg),
    IsInvolK τ → τ ∈ involutionsGgfg := by decide +kernel

/-- The 1PI contractions of `ggfg`. -/
def onePIGgfg : List (Contraction 1 1 kindsGgfg) :=
  [⟨(fermionPermK kindsGgfg [fvK kindsGgfg 3, fvK kindsGgfg 2, fvK kindsGgfg 1, fvK kindsGgfg 0],
      photonPermK kindsGgfg (psK kindsGgfg 1 0)
        [(psK kindsGgfg 0 0, psK kindsGgfg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGgfg [fvK kindsGgfg 1, fvK kindsGgfg 3, fvK kindsGgfg 2, fvK kindsGgfg 0],
      photonPermK kindsGgfg (psK kindsGgfg 3 0)
        [(psK kindsGgfg 0 0, psK kindsGgfg 1 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGgfg [fvK kindsGgfg 3, fvK kindsGgfg 1, fvK kindsGgfg 2, fvK kindsGgfg 0],
      photonPermK kindsGgfg (psK kindsGgfg 1 0)
        [(psK kindsGgfg 0 0, psK kindsGgfg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGgfg [fvK kindsGgfg 1, fvK kindsGgfg 2, fvK kindsGgfg 3, fvK kindsGgfg 0],
      photonPermK kindsGgfg (psK kindsGgfg 3 0)
        [(psK kindsGgfg 0 0, psK kindsGgfg 1 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGgfg [fvK kindsGgfg 0, fvK kindsGgfg 3, fvK kindsGgfg 2, fvK kindsGgfg 1],
      photonPermK kindsGgfg (psK kindsGgfg 3 0)
        [(psK kindsGgfg 0 0, psK kindsGgfg 1 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGgfg [fvK kindsGgfg 0, fvK kindsGgfg 2, fvK kindsGgfg 3, fvK kindsGgfg 1],
      photonPermK kindsGgfg (psK kindsGgfg 3 0)
        [(psK kindsGgfg 0 0, psK kindsGgfg 1 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGgfg [fvK kindsGgfg 3, fvK kindsGgfg 2, fvK kindsGgfg 0, fvK kindsGgfg 1],
      photonPermK kindsGgfg (psK kindsGgfg 0 0)
        [(psK kindsGgfg 1 0, psK kindsGgfg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGgfg [fvK kindsGgfg 3, fvK kindsGgfg 0, fvK kindsGgfg 2, fvK kindsGgfg 1],
      photonPermK kindsGgfg (psK kindsGgfg 0 0)
        [(psK kindsGgfg 1 0, psK kindsGgfg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGgfg [fvK kindsGgfg 0, fvK kindsGgfg 1, fvK kindsGgfg 2, fvK kindsGgfg 3],
      photonPermK kindsGgfg (psK kindsGgfg 1 0)
        [(psK kindsGgfg 0 0, psK kindsGgfg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGgfg [fvK kindsGgfg 0, fvK kindsGgfg 2, fvK kindsGgfg 1, fvK kindsGgfg 3],
      photonPermK kindsGgfg (psK kindsGgfg 1 0)
        [(psK kindsGgfg 0 0, psK kindsGgfg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGgfg [fvK kindsGgfg 1, fvK kindsGgfg 0, fvK kindsGgfg 2, fvK kindsGgfg 3],
      photonPermK kindsGgfg (psK kindsGgfg 0 0)
        [(psK kindsGgfg 1 0, psK kindsGgfg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGgfg [fvK kindsGgfg 1, fvK kindsGgfg 2, fvK kindsGgfg 0, fvK kindsGgfg 3],
      photonPermK kindsGgfg (psK kindsGgfg 0 0)
        [(psK kindsGgfg 1 0, psK kindsGgfg 3 0)]), by decide +kernel⟩]

theorem onePI_ggfg_nodup : (onePIGgfg).Nodup := by decide +kernel

theorem sign_ggfg : ∀ C ∈ onePIGgfg, fermionSign C = 1 := by decide +kernel

theorem classify_ggfg : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsGgfg),
    ∀ C ∈ withSigmaK involutionsGgfg invs_ggfg_invol σ, IsOnePI C ↔ ∃ D ∈ onePIGgfg, D = C := by
  decide +kernel

/-- A contraction of `ggfg` is 1PI iff it is one of the 12 listed. -/
theorem isOnePI_iff_ggfg (C : Contraction 1 1 kindsGgfg) : IsOnePI C ↔ C ∈ onePIGgfg :=
  (classify_ggfg C.val.1 C (mem_withSigmaK _ invs_ggfg_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `ggfg`, for any instances. -/
theorem sum_isOnePI_ggfg {instF : Fintype (Contraction 1 1 kindsGgfg)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsGgfg))}
    (G : Contraction 1 1 kindsGgfg → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsGgfg)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePIGgfg).map G).sum :=
  sum_isOnePI_of_list _ onePI_ggfg_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_ggfg C)
    sign_ggfg G

/-! ### `gfgg` -/

/-- The kind sequence `gfgg`. -/
def kindsGfgg : Fin 4 → Wick.VertexKind := ![.gauge, .fermionCt, .gauge, .gauge]

/-- The photon pairings of `gfgg`. -/
def involutionsGfgg : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsGfgg)) :=
  [photonPermK kindsGfgg (psK kindsGfgg 0 0)
        [(psK kindsGfgg 2 0, psK kindsGfgg 3 0)],
    photonPermK kindsGfgg (psK kindsGfgg 2 0)
        [(psK kindsGfgg 0 0, psK kindsGfgg 3 0)],
    photonPermK kindsGfgg (psK kindsGfgg 3 0)
        [(psK kindsGfgg 0 0, psK kindsGfgg 2 0)]]

theorem invs_gfgg_invol : ∀ τ ∈ involutionsGfgg, IsInvolK τ := by decide +kernel

theorem invs_gfgg_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsGfgg),
    IsInvolK τ → τ ∈ involutionsGfgg := by decide +kernel

/-- The 1PI contractions of `gfgg`. -/
def onePIGfgg : List (Contraction 1 1 kindsGfgg) :=
  [⟨(fermionPermK kindsGfgg [fvK kindsGfgg 3, fvK kindsGfgg 2, fvK kindsGfgg 1, fvK kindsGfgg 0],
      photonPermK kindsGfgg (psK kindsGfgg 2 0)
        [(psK kindsGfgg 0 0, psK kindsGfgg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGfgg [fvK kindsGfgg 2, fvK kindsGfgg 3, fvK kindsGfgg 1, fvK kindsGfgg 0],
      photonPermK kindsGfgg (psK kindsGfgg 3 0)
        [(psK kindsGfgg 0 0, psK kindsGfgg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGfgg [fvK kindsGfgg 3, fvK kindsGfgg 1, fvK kindsGfgg 2, fvK kindsGfgg 0],
      photonPermK kindsGfgg (psK kindsGfgg 2 0)
        [(psK kindsGfgg 0 0, psK kindsGfgg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGfgg [fvK kindsGfgg 2, fvK kindsGfgg 1, fvK kindsGfgg 3, fvK kindsGfgg 0],
      photonPermK kindsGfgg (psK kindsGfgg 3 0)
        [(psK kindsGfgg 0 0, psK kindsGfgg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGfgg [fvK kindsGfgg 0, fvK kindsGfgg 1, fvK kindsGfgg 3, fvK kindsGfgg 2],
      photonPermK kindsGfgg (psK kindsGfgg 3 0)
        [(psK kindsGfgg 0 0, psK kindsGfgg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGfgg [fvK kindsGfgg 0, fvK kindsGfgg 3, fvK kindsGfgg 1, fvK kindsGfgg 2],
      photonPermK kindsGfgg (psK kindsGfgg 3 0)
        [(psK kindsGfgg 0 0, psK kindsGfgg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGfgg [fvK kindsGfgg 3, fvK kindsGfgg 1, fvK kindsGfgg 0, fvK kindsGfgg 2],
      photonPermK kindsGfgg (psK kindsGfgg 0 0)
        [(psK kindsGfgg 2 0, psK kindsGfgg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGfgg [fvK kindsGfgg 3, fvK kindsGfgg 0, fvK kindsGfgg 1, fvK kindsGfgg 2],
      photonPermK kindsGfgg (psK kindsGfgg 0 0)
        [(psK kindsGfgg 2 0, psK kindsGfgg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGfgg [fvK kindsGfgg 0, fvK kindsGfgg 1, fvK kindsGfgg 2, fvK kindsGfgg 3],
      photonPermK kindsGfgg (psK kindsGfgg 2 0)
        [(psK kindsGfgg 0 0, psK kindsGfgg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGfgg [fvK kindsGfgg 0, fvK kindsGfgg 2, fvK kindsGfgg 1, fvK kindsGfgg 3],
      photonPermK kindsGfgg (psK kindsGfgg 2 0)
        [(psK kindsGfgg 0 0, psK kindsGfgg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGfgg [fvK kindsGfgg 2, fvK kindsGfgg 1, fvK kindsGfgg 0, fvK kindsGfgg 3],
      photonPermK kindsGfgg (psK kindsGfgg 0 0)
        [(psK kindsGfgg 2 0, psK kindsGfgg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsGfgg [fvK kindsGfgg 2, fvK kindsGfgg 0, fvK kindsGfgg 1, fvK kindsGfgg 3],
      photonPermK kindsGfgg (psK kindsGfgg 0 0)
        [(psK kindsGfgg 2 0, psK kindsGfgg 3 0)]), by decide +kernel⟩]

theorem onePI_gfgg_nodup : (onePIGfgg).Nodup := by decide +kernel

theorem sign_gfgg : ∀ C ∈ onePIGfgg, fermionSign C = 1 := by decide +kernel

theorem classify_gfgg : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsGfgg),
    ∀ C ∈ withSigmaK involutionsGfgg invs_gfgg_invol σ, IsOnePI C ↔ ∃ D ∈ onePIGfgg, D = C := by
  decide +kernel

/-- A contraction of `gfgg` is 1PI iff it is one of the 12 listed. -/
theorem isOnePI_iff_gfgg (C : Contraction 1 1 kindsGfgg) : IsOnePI C ↔ C ∈ onePIGfgg :=
  (classify_gfgg C.val.1 C (mem_withSigmaK _ invs_gfgg_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `gfgg`, for any instances. -/
theorem sum_isOnePI_gfgg {instF : Fintype (Contraction 1 1 kindsGfgg)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsGfgg))}
    (G : Contraction 1 1 kindsGfgg → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsGfgg)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePIGfgg).map G).sum :=
  sum_isOnePI_of_list _ onePI_gfgg_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_gfgg C)
    sign_gfgg G

/-! ### `fggg` -/

/-- The kind sequence `fggg`. -/
def kindsFggg : Fin 4 → Wick.VertexKind := ![.fermionCt, .gauge, .gauge, .gauge]

/-- The photon pairings of `fggg`. -/
def involutionsFggg : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsFggg)) :=
  [photonPermK kindsFggg (psK kindsFggg 1 0)
        [(psK kindsFggg 2 0, psK kindsFggg 3 0)],
    photonPermK kindsFggg (psK kindsFggg 2 0)
        [(psK kindsFggg 1 0, psK kindsFggg 3 0)],
    photonPermK kindsFggg (psK kindsFggg 3 0)
        [(psK kindsFggg 1 0, psK kindsFggg 2 0)]]

theorem invs_fggg_invol : ∀ τ ∈ involutionsFggg, IsInvolK τ := by decide +kernel

theorem invs_fggg_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsFggg),
    IsInvolK τ → τ ∈ involutionsFggg := by decide +kernel

/-- The 1PI contractions of `fggg`. -/
def onePIFggg : List (Contraction 1 1 kindsFggg) :=
  [⟨(fermionPermK kindsFggg [fvK kindsFggg 3, fvK kindsFggg 2, fvK kindsFggg 0, fvK kindsFggg 1],
      photonPermK kindsFggg (psK kindsFggg 2 0)
        [(psK kindsFggg 1 0, psK kindsFggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsFggg [fvK kindsFggg 2, fvK kindsFggg 0, fvK kindsFggg 3, fvK kindsFggg 1],
      photonPermK kindsFggg (psK kindsFggg 3 0)
        [(psK kindsFggg 1 0, psK kindsFggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsFggg [fvK kindsFggg 2, fvK kindsFggg 3, fvK kindsFggg 0, fvK kindsFggg 1],
      photonPermK kindsFggg (psK kindsFggg 3 0)
        [(psK kindsFggg 1 0, psK kindsFggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsFggg [fvK kindsFggg 3, fvK kindsFggg 0, fvK kindsFggg 2, fvK kindsFggg 1],
      photonPermK kindsFggg (psK kindsFggg 2 0)
        [(psK kindsFggg 1 0, psK kindsFggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsFggg [fvK kindsFggg 1, fvK kindsFggg 0, fvK kindsFggg 3, fvK kindsFggg 2],
      photonPermK kindsFggg (psK kindsFggg 3 0)
        [(psK kindsFggg 1 0, psK kindsFggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsFggg [fvK kindsFggg 3, fvK kindsFggg 1, fvK kindsFggg 0, fvK kindsFggg 2],
      photonPermK kindsFggg (psK kindsFggg 1 0)
        [(psK kindsFggg 2 0, psK kindsFggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsFggg [fvK kindsFggg 1, fvK kindsFggg 3, fvK kindsFggg 0, fvK kindsFggg 2],
      photonPermK kindsFggg (psK kindsFggg 3 0)
        [(psK kindsFggg 1 0, psK kindsFggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsFggg [fvK kindsFggg 3, fvK kindsFggg 0, fvK kindsFggg 1, fvK kindsFggg 2],
      photonPermK kindsFggg (psK kindsFggg 1 0)
        [(psK kindsFggg 2 0, psK kindsFggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsFggg [fvK kindsFggg 1, fvK kindsFggg 0, fvK kindsFggg 2, fvK kindsFggg 3],
      photonPermK kindsFggg (psK kindsFggg 2 0)
        [(psK kindsFggg 1 0, psK kindsFggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsFggg [fvK kindsFggg 2, fvK kindsFggg 1, fvK kindsFggg 0, fvK kindsFggg 3],
      photonPermK kindsFggg (psK kindsFggg 1 0)
        [(psK kindsFggg 2 0, psK kindsFggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsFggg [fvK kindsFggg 1, fvK kindsFggg 2, fvK kindsFggg 0, fvK kindsFggg 3],
      photonPermK kindsFggg (psK kindsFggg 2 0)
        [(psK kindsFggg 1 0, psK kindsFggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermK kindsFggg [fvK kindsFggg 2, fvK kindsFggg 0, fvK kindsFggg 1, fvK kindsFggg 3],
      photonPermK kindsFggg (psK kindsFggg 1 0)
        [(psK kindsFggg 2 0, psK kindsFggg 3 0)]), by decide +kernel⟩]

theorem onePI_fggg_nodup : (onePIFggg).Nodup := by decide +kernel

theorem sign_fggg : ∀ C ∈ onePIFggg, fermionSign C = 1 := by decide +kernel

theorem classify_fggg : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsFggg),
    ∀ C ∈ withSigmaK involutionsFggg invs_fggg_invol σ, IsOnePI C ↔ ∃ D ∈ onePIFggg, D = C := by
  decide +kernel

/-- A contraction of `fggg` is 1PI iff it is one of the 12 listed. -/
theorem isOnePI_iff_fggg (C : Contraction 1 1 kindsFggg) : IsOnePI C ↔ C ∈ onePIFggg :=
  (classify_fggg C.val.1 C (mem_withSigmaK _ invs_fggg_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `fggg`, for any instances. -/
theorem sum_isOnePI_fggg {instF : Fintype (Contraction 1 1 kindsFggg)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsFggg))}
    (G : Contraction 1 1 kindsFggg → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsFggg)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePIFggg).map G).sum :=
  sum_isOnePI_of_list _ onePI_fggg_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_fggg C)
    sign_fggg G

end QED.TwoLoop.Enumeration

end
