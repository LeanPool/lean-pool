/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.TwoLoop.EnumerationCountertermBase

/-! # Counterterm trees in the order-five 1PI enumeration -/

@[expose] public section

namespace QED.TwoLoop.Enumeration

open QED.WickModel

/-! ### `Cf` -/

/-- The kind sequence `Cf`. -/
def kindsCf : Fin 2 → Wick.VertexKind := ![.gaugeCt, .fermionCt]

/-- The photon pairings of `Cf`. -/
def involutionsCf : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsCf)) :=
  [photonPermK kindsCf (psK kindsCf 0 0)
        []]

theorem invs_Cf_invol : ∀ τ ∈ involutionsCf, IsInvolK τ := by decide +kernel

theorem invs_Cf_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsCf),
    IsInvolK τ → τ ∈ involutionsCf := by decide +kernel

/-- The 1PI contractions of `Cf`. -/
def onePICf : List (Contraction 1 1 kindsCf) :=
  []

theorem onePI_Cf_nodup : (onePICf).Nodup := by decide +kernel

theorem sign_Cf : ∀ C ∈ onePICf, fermionSign C = 1 := by decide +kernel

theorem classify_Cf : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsCf),
    ∀ C ∈ withSigmaK involutionsCf invs_Cf_invol σ, IsOnePI C ↔ ∃ D ∈ onePICf, D = C := by
  decide +kernel

/-- A contraction of `Cf` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI_iff_Cf (C : Contraction 1 1 kindsCf) : IsOnePI C ↔ C ∈ onePICf :=
  (classify_Cf C.val.1 C (mem_withSigmaK _ invs_Cf_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `Cf`, for any instances. -/
theorem sum_isOnePI_Cf {instF : Fintype (Contraction 1 1 kindsCf)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsCf))}
    (G : Contraction 1 1 kindsCf → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsCf)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePICf).map G).sum :=
  sum_isOnePI_of_list _ onePI_Cf_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_Cf C)
    sign_Cf G

/-! ### `Cp` -/

/-- The kind sequence `Cp`. -/
def kindsCp : Fin 2 → Wick.VertexKind := ![.gaugeCt, .photonCt]

/-- The photon pairings of `Cp`. -/
def involutionsCp : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsCp)) :=
  [photonPermK kindsCp (psK kindsCp 0 0)
        [(psK kindsCp 1 0, psK kindsCp 1 1)],
    photonPermK kindsCp (psK kindsCp 1 0)
        [(psK kindsCp 0 0, psK kindsCp 1 1)],
    photonPermK kindsCp (psK kindsCp 1 1)
        [(psK kindsCp 0 0, psK kindsCp 1 0)]]

theorem invs_Cp_invol : ∀ τ ∈ involutionsCp, IsInvolK τ := by decide +kernel

theorem invs_Cp_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsCp),
    IsInvolK τ → τ ∈ involutionsCp := by decide +kernel

/-- The 1PI contractions of `Cp`. -/
def onePICp : List (Contraction 1 1 kindsCp) :=
  []

theorem onePI_Cp_nodup : (onePICp).Nodup := by decide +kernel

theorem sign_Cp : ∀ C ∈ onePICp, fermionSign C = 1 := by decide +kernel

theorem classify_Cp : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsCp),
    ∀ C ∈ withSigmaK involutionsCp invs_Cp_invol σ, IsOnePI C ↔ ∃ D ∈ onePICp, D = C := by
  decide +kernel

/-- A contraction of `Cp` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI_iff_Cp (C : Contraction 1 1 kindsCp) : IsOnePI C ↔ C ∈ onePICp :=
  (classify_Cp C.val.1 C (mem_withSigmaK _ invs_Cp_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `Cp`, for any instances. -/
theorem sum_isOnePI_Cp {instF : Fintype (Contraction 1 1 kindsCp)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsCp))}
    (G : Contraction 1 1 kindsCp → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsCp)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePICp).map G).sum :=
  sum_isOnePI_of_list _ onePI_Cp_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_Cp C)
    sign_Cp G

/-! ### `fC` -/

/-- The kind sequence `fC`. -/
def kindsFC : Fin 2 → Wick.VertexKind := ![.fermionCt, .gaugeCt]

/-- The photon pairings of `fC`. -/
def involutionsFC : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsFC)) :=
  [photonPermK kindsFC (psK kindsFC 1 0)
        []]

theorem invs_fC_invol : ∀ τ ∈ involutionsFC, IsInvolK τ := by decide +kernel

theorem invs_fC_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsFC),
    IsInvolK τ → τ ∈ involutionsFC := by decide +kernel

/-- The 1PI contractions of `fC`. -/
def onePIFC : List (Contraction 1 1 kindsFC) :=
  []

theorem onePI_fC_nodup : (onePIFC).Nodup := by decide +kernel

theorem sign_fC : ∀ C ∈ onePIFC, fermionSign C = 1 := by decide +kernel

theorem classify_fC : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsFC),
    ∀ C ∈ withSigmaK involutionsFC invs_fC_invol σ, IsOnePI C ↔ ∃ D ∈ onePIFC, D = C := by
  decide +kernel

/-- A contraction of `fC` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI_iff_fC (C : Contraction 1 1 kindsFC) : IsOnePI C ↔ C ∈ onePIFC :=
  (classify_fC C.val.1 C (mem_withSigmaK _ invs_fC_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `fC`, for any instances. -/
theorem sum_isOnePI_fC {instF : Fintype (Contraction 1 1 kindsFC)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsFC))}
    (G : Contraction 1 1 kindsFC → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsFC)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePIFC).map G).sum :=
  sum_isOnePI_of_list _ onePI_fC_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_fC C)
    sign_fC G

/-! ### `pC` -/

/-- The kind sequence `pC`. -/
def kindsPC : Fin 2 → Wick.VertexKind := ![.photonCt, .gaugeCt]

/-- The photon pairings of `pC`. -/
def involutionsPC : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsPC)) :=
  [photonPermK kindsPC (psK kindsPC 0 0)
        [(psK kindsPC 0 1, psK kindsPC 1 0)],
    photonPermK kindsPC (psK kindsPC 0 1)
        [(psK kindsPC 0 0, psK kindsPC 1 0)],
    photonPermK kindsPC (psK kindsPC 1 0)
        [(psK kindsPC 0 0, psK kindsPC 0 1)]]

theorem invs_pC_invol : ∀ τ ∈ involutionsPC, IsInvolK τ := by decide +kernel

theorem invs_pC_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsPC),
    IsInvolK τ → τ ∈ involutionsPC := by decide +kernel

/-- The 1PI contractions of `pC`. -/
def onePIPC : List (Contraction 1 1 kindsPC) :=
  []

theorem onePI_pC_nodup : (onePIPC).Nodup := by decide +kernel

theorem sign_pC : ∀ C ∈ onePIPC, fermionSign C = 1 := by decide +kernel

theorem classify_pC : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsPC),
    ∀ C ∈ withSigmaK involutionsPC invs_pC_invol σ, IsOnePI C ↔ ∃ D ∈ onePIPC, D = C := by
  decide +kernel

/-- A contraction of `pC` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI_iff_pC (C : Contraction 1 1 kindsPC) : IsOnePI C ↔ C ∈ onePIPC :=
  (classify_pC C.val.1 C (mem_withSigmaK _ invs_pC_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `pC`, for any instances. -/
theorem sum_isOnePI_pC {instF : Fintype (Contraction 1 1 kindsPC)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsPC))}
    (G : Contraction 1 1 kindsPC → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsPC)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePIPC).map G).sum :=
  sum_isOnePI_of_list _ onePI_pC_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_pC C)
    sign_pC G

/-! ### `gff` -/

/-- The kind sequence `gff`. -/
def kindsGff : Fin 3 → Wick.VertexKind := ![.gauge, .fermionCt, .fermionCt]

/-- The photon pairings of `gff`. -/
def involutionsGff : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsGff)) :=
  [photonPermK kindsGff (psK kindsGff 0 0)
        []]

theorem invs_gff_invol : ∀ τ ∈ involutionsGff, IsInvolK τ := by decide +kernel

theorem invs_gff_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsGff),
    IsInvolK τ → τ ∈ involutionsGff := by decide +kernel

/-- The 1PI contractions of `gff`. -/
def onePIGff : List (Contraction 1 1 kindsGff) :=
  []

theorem onePI_gff_nodup : (onePIGff).Nodup := by decide +kernel

theorem sign_gff : ∀ C ∈ onePIGff, fermionSign C = 1 := by decide +kernel

theorem classify_gff : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsGff),
    ∀ C ∈ withSigmaK involutionsGff invs_gff_invol σ, IsOnePI C ↔ ∃ D ∈ onePIGff, D = C := by
  decide +kernel

/-- A contraction of `gff` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI_iff_gff (C : Contraction 1 1 kindsGff) : IsOnePI C ↔ C ∈ onePIGff :=
  (classify_gff C.val.1 C (mem_withSigmaK _ invs_gff_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `gff`, for any instances. -/
theorem sum_isOnePI_gff {instF : Fintype (Contraction 1 1 kindsGff)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsGff))}
    (G : Contraction 1 1 kindsGff → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsGff)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePIGff).map G).sum :=
  sum_isOnePI_of_list _ onePI_gff_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_gff C)
    sign_gff G

/-! ### `gfp` -/

/-- The kind sequence `gfp`. -/
def kindsGfp : Fin 3 → Wick.VertexKind := ![.gauge, .fermionCt, .photonCt]

/-- The photon pairings of `gfp`. -/
def involutionsGfp : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsGfp)) :=
  [photonPermK kindsGfp (psK kindsGfp 0 0)
        [(psK kindsGfp 2 0, psK kindsGfp 2 1)],
    photonPermK kindsGfp (psK kindsGfp 2 0)
        [(psK kindsGfp 0 0, psK kindsGfp 2 1)],
    photonPermK kindsGfp (psK kindsGfp 2 1)
        [(psK kindsGfp 0 0, psK kindsGfp 2 0)]]

theorem invs_gfp_invol : ∀ τ ∈ involutionsGfp, IsInvolK τ := by decide +kernel

theorem invs_gfp_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsGfp),
    IsInvolK τ → τ ∈ involutionsGfp := by decide +kernel

/-- The 1PI contractions of `gfp`. -/
def onePIGfp : List (Contraction 1 1 kindsGfp) :=
  []

theorem onePI_gfp_nodup : (onePIGfp).Nodup := by decide +kernel

theorem sign_gfp : ∀ C ∈ onePIGfp, fermionSign C = 1 := by decide +kernel

theorem classify_gfp : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsGfp),
    ∀ C ∈ withSigmaK involutionsGfp invs_gfp_invol σ, IsOnePI C ↔ ∃ D ∈ onePIGfp, D = C := by
  decide +kernel

/-- A contraction of `gfp` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI_iff_gfp (C : Contraction 1 1 kindsGfp) : IsOnePI C ↔ C ∈ onePIGfp :=
  (classify_gfp C.val.1 C (mem_withSigmaK _ invs_gfp_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `gfp`, for any instances. -/
theorem sum_isOnePI_gfp {instF : Fintype (Contraction 1 1 kindsGfp)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsGfp))}
    (G : Contraction 1 1 kindsGfp → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsGfp)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePIGfp).map G).sum :=
  sum_isOnePI_of_list _ onePI_gfp_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_gfp C)
    sign_gfp G

/-! ### `gpf` -/

/-- The kind sequence `gpf`. -/
def kindsGpf : Fin 3 → Wick.VertexKind := ![.gauge, .photonCt, .fermionCt]

/-- The photon pairings of `gpf`. -/
def involutionsGpf : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsGpf)) :=
  [photonPermK kindsGpf (psK kindsGpf 0 0)
        [(psK kindsGpf 1 0, psK kindsGpf 1 1)],
    photonPermK kindsGpf (psK kindsGpf 1 0)
        [(psK kindsGpf 0 0, psK kindsGpf 1 1)],
    photonPermK kindsGpf (psK kindsGpf 1 1)
        [(psK kindsGpf 0 0, psK kindsGpf 1 0)]]

theorem invs_gpf_invol : ∀ τ ∈ involutionsGpf, IsInvolK τ := by decide +kernel

theorem invs_gpf_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsGpf),
    IsInvolK τ → τ ∈ involutionsGpf := by decide +kernel

/-- The 1PI contractions of `gpf`. -/
def onePIGpf : List (Contraction 1 1 kindsGpf) :=
  []

theorem onePI_gpf_nodup : (onePIGpf).Nodup := by decide +kernel

theorem sign_gpf : ∀ C ∈ onePIGpf, fermionSign C = 1 := by decide +kernel

theorem classify_gpf : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsGpf),
    ∀ C ∈ withSigmaK involutionsGpf invs_gpf_invol σ, IsOnePI C ↔ ∃ D ∈ onePIGpf, D = C := by
  decide +kernel

/-- A contraction of `gpf` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI_iff_gpf (C : Contraction 1 1 kindsGpf) : IsOnePI C ↔ C ∈ onePIGpf :=
  (classify_gpf C.val.1 C (mem_withSigmaK _ invs_gpf_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `gpf`, for any instances. -/
theorem sum_isOnePI_gpf {instF : Fintype (Contraction 1 1 kindsGpf)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsGpf))}
    (G : Contraction 1 1 kindsGpf → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsGpf)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePIGpf).map G).sum :=
  sum_isOnePI_of_list _ onePI_gpf_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_gpf C)
    sign_gpf G

/-! ### `gpp` -/

/-- The kind sequence `gpp`. -/
def kindsGpp : Fin 3 → Wick.VertexKind := ![.gauge, .photonCt, .photonCt]

/-- The photon pairings of `gpp`. -/
def involutionsGpp : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsGpp)) :=
  [photonPermK kindsGpp (psK kindsGpp 0 0)
        [(psK kindsGpp 2 0, psK kindsGpp 2 1), (psK kindsGpp 1 0, psK kindsGpp 1 1)],
    photonPermK kindsGpp (psK kindsGpp 0 0)
        [(psK kindsGpp 1 1, psK kindsGpp 2 1), (psK kindsGpp 1 0, psK kindsGpp 2 0)],
    photonPermK kindsGpp (psK kindsGpp 0 0)
        [(psK kindsGpp 1 1, psK kindsGpp 2 0), (psK kindsGpp 1 0, psK kindsGpp 2 1)],
    photonPermK kindsGpp (psK kindsGpp 1 0)
        [(psK kindsGpp 2 0, psK kindsGpp 2 1), (psK kindsGpp 0 0, psK kindsGpp 1 1)],
    photonPermK kindsGpp (psK kindsGpp 1 0)
        [(psK kindsGpp 1 1, psK kindsGpp 2 1), (psK kindsGpp 0 0, psK kindsGpp 2 0)],
    photonPermK kindsGpp (psK kindsGpp 1 0)
        [(psK kindsGpp 1 1, psK kindsGpp 2 0), (psK kindsGpp 0 0, psK kindsGpp 2 1)],
    photonPermK kindsGpp (psK kindsGpp 1 1)
        [(psK kindsGpp 2 0, psK kindsGpp 2 1), (psK kindsGpp 0 0, psK kindsGpp 1 0)],
    photonPermK kindsGpp (psK kindsGpp 1 1)
        [(psK kindsGpp 1 0, psK kindsGpp 2 1), (psK kindsGpp 0 0, psK kindsGpp 2 0)],
    photonPermK kindsGpp (psK kindsGpp 1 1)
        [(psK kindsGpp 1 0, psK kindsGpp 2 0), (psK kindsGpp 0 0, psK kindsGpp 2 1)],
    photonPermK kindsGpp (psK kindsGpp 2 0)
        [(psK kindsGpp 1 1, psK kindsGpp 2 1), (psK kindsGpp 0 0, psK kindsGpp 1 0)],
    photonPermK kindsGpp (psK kindsGpp 2 0)
        [(psK kindsGpp 1 0, psK kindsGpp 2 1), (psK kindsGpp 0 0, psK kindsGpp 1 1)],
    photonPermK kindsGpp (psK kindsGpp 2 0)
        [(psK kindsGpp 1 0, psK kindsGpp 1 1), (psK kindsGpp 0 0, psK kindsGpp 2 1)],
    photonPermK kindsGpp (psK kindsGpp 2 1)
        [(psK kindsGpp 1 1, psK kindsGpp 2 0), (psK kindsGpp 0 0, psK kindsGpp 1 0)],
    photonPermK kindsGpp (psK kindsGpp 2 1)
        [(psK kindsGpp 1 0, psK kindsGpp 2 0), (psK kindsGpp 0 0, psK kindsGpp 1 1)],
    photonPermK kindsGpp (psK kindsGpp 2 1)
        [(psK kindsGpp 1 0, psK kindsGpp 1 1), (psK kindsGpp 0 0, psK kindsGpp 2 0)]]

theorem invs_gpp_invol : ∀ τ ∈ involutionsGpp, IsInvolK τ := by decide +kernel

theorem invs_gpp_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsGpp),
    IsInvolK τ → τ ∈ involutionsGpp := by decide +kernel

/-- The 1PI contractions of `gpp`. -/
def onePIGpp : List (Contraction 1 1 kindsGpp) :=
  []

theorem onePI_gpp_nodup : (onePIGpp).Nodup := by decide +kernel

theorem sign_gpp : ∀ C ∈ onePIGpp, fermionSign C = 1 := by decide +kernel

theorem classify_gpp : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsGpp),
    ∀ C ∈ withSigmaK involutionsGpp invs_gpp_invol σ, IsOnePI C ↔ ∃ D ∈ onePIGpp, D = C := by
  decide +kernel

/-- A contraction of `gpp` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI_iff_gpp (C : Contraction 1 1 kindsGpp) : IsOnePI C ↔ C ∈ onePIGpp :=
  (classify_gpp C.val.1 C (mem_withSigmaK _ invs_gpp_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `gpp`, for any instances. -/
theorem sum_isOnePI_gpp {instF : Fintype (Contraction 1 1 kindsGpp)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsGpp))}
    (G : Contraction 1 1 kindsGpp → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsGpp)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePIGpp).map G).sum :=
  sum_isOnePI_of_list _ onePI_gpp_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_gpp C)
    sign_gpp G

/-! ### `fgf` -/

/-- The kind sequence `fgf`. -/
def kindsFgf : Fin 3 → Wick.VertexKind := ![.fermionCt, .gauge, .fermionCt]

/-- The photon pairings of `fgf`. -/
def involutionsFgf : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsFgf)) :=
  [photonPermK kindsFgf (psK kindsFgf 1 0)
        []]

theorem invs_fgf_invol : ∀ τ ∈ involutionsFgf, IsInvolK τ := by decide +kernel

theorem invs_fgf_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsFgf),
    IsInvolK τ → τ ∈ involutionsFgf := by decide +kernel

/-- The 1PI contractions of `fgf`. -/
def onePIFgf : List (Contraction 1 1 kindsFgf) :=
  []

theorem onePI_fgf_nodup : (onePIFgf).Nodup := by decide +kernel

theorem sign_fgf : ∀ C ∈ onePIFgf, fermionSign C = 1 := by decide +kernel

theorem classify_fgf : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsFgf),
    ∀ C ∈ withSigmaK involutionsFgf invs_fgf_invol σ, IsOnePI C ↔ ∃ D ∈ onePIFgf, D = C := by
  decide +kernel

/-- A contraction of `fgf` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI_iff_fgf (C : Contraction 1 1 kindsFgf) : IsOnePI C ↔ C ∈ onePIFgf :=
  (classify_fgf C.val.1 C (mem_withSigmaK _ invs_fgf_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `fgf`, for any instances. -/
theorem sum_isOnePI_fgf {instF : Fintype (Contraction 1 1 kindsFgf)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsFgf))}
    (G : Contraction 1 1 kindsFgf → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsFgf)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePIFgf).map G).sum :=
  sum_isOnePI_of_list _ onePI_fgf_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_fgf C)
    sign_fgf G

/-! ### `fgp` -/

/-- The kind sequence `fgp`. -/
def kindsFgp : Fin 3 → Wick.VertexKind := ![.fermionCt, .gauge, .photonCt]

/-- The photon pairings of `fgp`. -/
def involutionsFgp : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsFgp)) :=
  [photonPermK kindsFgp (psK kindsFgp 1 0)
        [(psK kindsFgp 2 0, psK kindsFgp 2 1)],
    photonPermK kindsFgp (psK kindsFgp 2 0)
        [(psK kindsFgp 1 0, psK kindsFgp 2 1)],
    photonPermK kindsFgp (psK kindsFgp 2 1)
        [(psK kindsFgp 1 0, psK kindsFgp 2 0)]]

theorem invs_fgp_invol : ∀ τ ∈ involutionsFgp, IsInvolK τ := by decide +kernel

theorem invs_fgp_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsFgp),
    IsInvolK τ → τ ∈ involutionsFgp := by decide +kernel

/-- The 1PI contractions of `fgp`. -/
def onePIFgp : List (Contraction 1 1 kindsFgp) :=
  []

theorem onePI_fgp_nodup : (onePIFgp).Nodup := by decide +kernel

theorem sign_fgp : ∀ C ∈ onePIFgp, fermionSign C = 1 := by decide +kernel

theorem classify_fgp : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsFgp),
    ∀ C ∈ withSigmaK involutionsFgp invs_fgp_invol σ, IsOnePI C ↔ ∃ D ∈ onePIFgp, D = C := by
  decide +kernel

/-- A contraction of `fgp` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI_iff_fgp (C : Contraction 1 1 kindsFgp) : IsOnePI C ↔ C ∈ onePIFgp :=
  (classify_fgp C.val.1 C (mem_withSigmaK _ invs_fgp_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `fgp`, for any instances. -/
theorem sum_isOnePI_fgp {instF : Fintype (Contraction 1 1 kindsFgp)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsFgp))}
    (G : Contraction 1 1 kindsFgp → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsFgp)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePIFgp).map G).sum :=
  sum_isOnePI_of_list _ onePI_fgp_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_fgp C)
    sign_fgp G

/-! ### `ffg` -/

/-- The kind sequence `ffg`. -/
def kindsFfg : Fin 3 → Wick.VertexKind := ![.fermionCt, .fermionCt, .gauge]

/-- The photon pairings of `ffg`. -/
def involutionsFfg : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsFfg)) :=
  [photonPermK kindsFfg (psK kindsFfg 2 0)
        []]

theorem invs_ffg_invol : ∀ τ ∈ involutionsFfg, IsInvolK τ := by decide +kernel

theorem invs_ffg_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsFfg),
    IsInvolK τ → τ ∈ involutionsFfg := by decide +kernel

/-- The 1PI contractions of `ffg`. -/
def onePIFfg : List (Contraction 1 1 kindsFfg) :=
  []

theorem onePI_ffg_nodup : (onePIFfg).Nodup := by decide +kernel

theorem sign_ffg : ∀ C ∈ onePIFfg, fermionSign C = 1 := by decide +kernel

theorem classify_ffg : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsFfg),
    ∀ C ∈ withSigmaK involutionsFfg invs_ffg_invol σ, IsOnePI C ↔ ∃ D ∈ onePIFfg, D = C := by
  decide +kernel

/-- A contraction of `ffg` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI_iff_ffg (C : Contraction 1 1 kindsFfg) : IsOnePI C ↔ C ∈ onePIFfg :=
  (classify_ffg C.val.1 C (mem_withSigmaK _ invs_ffg_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `ffg`, for any instances. -/
theorem sum_isOnePI_ffg {instF : Fintype (Contraction 1 1 kindsFfg)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsFfg))}
    (G : Contraction 1 1 kindsFfg → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsFfg)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePIFfg).map G).sum :=
  sum_isOnePI_of_list _ onePI_ffg_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_ffg C)
    sign_ffg G

/-! ### `fpg` -/

/-- The kind sequence `fpg`. -/
def kindsFpg : Fin 3 → Wick.VertexKind := ![.fermionCt, .photonCt, .gauge]

/-- The photon pairings of `fpg`. -/
def involutionsFpg : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsFpg)) :=
  [photonPermK kindsFpg (psK kindsFpg 1 0)
        [(psK kindsFpg 1 1, psK kindsFpg 2 0)],
    photonPermK kindsFpg (psK kindsFpg 1 1)
        [(psK kindsFpg 1 0, psK kindsFpg 2 0)],
    photonPermK kindsFpg (psK kindsFpg 2 0)
        [(psK kindsFpg 1 0, psK kindsFpg 1 1)]]

theorem invs_fpg_invol : ∀ τ ∈ involutionsFpg, IsInvolK τ := by decide +kernel

theorem invs_fpg_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsFpg),
    IsInvolK τ → τ ∈ involutionsFpg := by decide +kernel

/-- The 1PI contractions of `fpg`. -/
def onePIFpg : List (Contraction 1 1 kindsFpg) :=
  []

theorem onePI_fpg_nodup : (onePIFpg).Nodup := by decide +kernel

theorem sign_fpg : ∀ C ∈ onePIFpg, fermionSign C = 1 := by decide +kernel

theorem classify_fpg : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsFpg),
    ∀ C ∈ withSigmaK involutionsFpg invs_fpg_invol σ, IsOnePI C ↔ ∃ D ∈ onePIFpg, D = C := by
  decide +kernel

/-- A contraction of `fpg` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI_iff_fpg (C : Contraction 1 1 kindsFpg) : IsOnePI C ↔ C ∈ onePIFpg :=
  (classify_fpg C.val.1 C (mem_withSigmaK _ invs_fpg_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `fpg`, for any instances. -/
theorem sum_isOnePI_fpg {instF : Fintype (Contraction 1 1 kindsFpg)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsFpg))}
    (G : Contraction 1 1 kindsFpg → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsFpg)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePIFpg).map G).sum :=
  sum_isOnePI_of_list _ onePI_fpg_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_fpg C)
    sign_fpg G

/-! ### `pgf` -/

/-- The kind sequence `pgf`. -/
def kindsPgf : Fin 3 → Wick.VertexKind := ![.photonCt, .gauge, .fermionCt]

/-- The photon pairings of `pgf`. -/
def involutionsPgf : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsPgf)) :=
  [photonPermK kindsPgf (psK kindsPgf 0 0)
        [(psK kindsPgf 0 1, psK kindsPgf 1 0)],
    photonPermK kindsPgf (psK kindsPgf 0 1)
        [(psK kindsPgf 0 0, psK kindsPgf 1 0)],
    photonPermK kindsPgf (psK kindsPgf 1 0)
        [(psK kindsPgf 0 0, psK kindsPgf 0 1)]]

theorem invs_pgf_invol : ∀ τ ∈ involutionsPgf, IsInvolK τ := by decide +kernel

theorem invs_pgf_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsPgf),
    IsInvolK τ → τ ∈ involutionsPgf := by decide +kernel

/-- The 1PI contractions of `pgf`. -/
def onePIPgf : List (Contraction 1 1 kindsPgf) :=
  []

theorem onePI_pgf_nodup : (onePIPgf).Nodup := by decide +kernel

theorem sign_pgf : ∀ C ∈ onePIPgf, fermionSign C = 1 := by decide +kernel

theorem classify_pgf : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsPgf),
    ∀ C ∈ withSigmaK involutionsPgf invs_pgf_invol σ, IsOnePI C ↔ ∃ D ∈ onePIPgf, D = C := by
  decide +kernel

/-- A contraction of `pgf` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI_iff_pgf (C : Contraction 1 1 kindsPgf) : IsOnePI C ↔ C ∈ onePIPgf :=
  (classify_pgf C.val.1 C (mem_withSigmaK _ invs_pgf_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `pgf`, for any instances. -/
theorem sum_isOnePI_pgf {instF : Fintype (Contraction 1 1 kindsPgf)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsPgf))}
    (G : Contraction 1 1 kindsPgf → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsPgf)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePIPgf).map G).sum :=
  sum_isOnePI_of_list _ onePI_pgf_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_pgf C)
    sign_pgf G

/-! ### `pgp` -/

/-- The kind sequence `pgp`. -/
def kindsPgp : Fin 3 → Wick.VertexKind := ![.photonCt, .gauge, .photonCt]

/-- The photon pairings of `pgp`. -/
def involutionsPgp : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsPgp)) :=
  [photonPermK kindsPgp (psK kindsPgp 0 0)
        [(psK kindsPgp 2 0, psK kindsPgp 2 1), (psK kindsPgp 0 1, psK kindsPgp 1 0)],
    photonPermK kindsPgp (psK kindsPgp 0 0)
        [(psK kindsPgp 1 0, psK kindsPgp 2 1), (psK kindsPgp 0 1, psK kindsPgp 2 0)],
    photonPermK kindsPgp (psK kindsPgp 0 0)
        [(psK kindsPgp 1 0, psK kindsPgp 2 0), (psK kindsPgp 0 1, psK kindsPgp 2 1)],
    photonPermK kindsPgp (psK kindsPgp 0 1)
        [(psK kindsPgp 2 0, psK kindsPgp 2 1), (psK kindsPgp 0 0, psK kindsPgp 1 0)],
    photonPermK kindsPgp (psK kindsPgp 0 1)
        [(psK kindsPgp 1 0, psK kindsPgp 2 1), (psK kindsPgp 0 0, psK kindsPgp 2 0)],
    photonPermK kindsPgp (psK kindsPgp 0 1)
        [(psK kindsPgp 1 0, psK kindsPgp 2 0), (psK kindsPgp 0 0, psK kindsPgp 2 1)],
    photonPermK kindsPgp (psK kindsPgp 1 0)
        [(psK kindsPgp 2 0, psK kindsPgp 2 1), (psK kindsPgp 0 0, psK kindsPgp 0 1)],
    photonPermK kindsPgp (psK kindsPgp 1 0)
        [(psK kindsPgp 0 1, psK kindsPgp 2 1), (psK kindsPgp 0 0, psK kindsPgp 2 0)],
    photonPermK kindsPgp (psK kindsPgp 1 0)
        [(psK kindsPgp 0 1, psK kindsPgp 2 0), (psK kindsPgp 0 0, psK kindsPgp 2 1)],
    photonPermK kindsPgp (psK kindsPgp 2 0)
        [(psK kindsPgp 1 0, psK kindsPgp 2 1), (psK kindsPgp 0 0, psK kindsPgp 0 1)],
    photonPermK kindsPgp (psK kindsPgp 2 0)
        [(psK kindsPgp 0 1, psK kindsPgp 2 1), (psK kindsPgp 0 0, psK kindsPgp 1 0)],
    photonPermK kindsPgp (psK kindsPgp 2 0)
        [(psK kindsPgp 0 1, psK kindsPgp 1 0), (psK kindsPgp 0 0, psK kindsPgp 2 1)],
    photonPermK kindsPgp (psK kindsPgp 2 1)
        [(psK kindsPgp 1 0, psK kindsPgp 2 0), (psK kindsPgp 0 0, psK kindsPgp 0 1)],
    photonPermK kindsPgp (psK kindsPgp 2 1)
        [(psK kindsPgp 0 1, psK kindsPgp 2 0), (psK kindsPgp 0 0, psK kindsPgp 1 0)],
    photonPermK kindsPgp (psK kindsPgp 2 1)
        [(psK kindsPgp 0 1, psK kindsPgp 1 0), (psK kindsPgp 0 0, psK kindsPgp 2 0)]]

theorem invs_pgp_invol : ∀ τ ∈ involutionsPgp, IsInvolK τ := by decide +kernel

theorem invs_pgp_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsPgp),
    IsInvolK τ → τ ∈ involutionsPgp := by decide +kernel

/-- The 1PI contractions of `pgp`. -/
def onePIPgp : List (Contraction 1 1 kindsPgp) :=
  []

theorem onePI_pgp_nodup : (onePIPgp).Nodup := by decide +kernel

theorem sign_pgp : ∀ C ∈ onePIPgp, fermionSign C = 1 := by decide +kernel

theorem classify_pgp : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsPgp),
    ∀ C ∈ withSigmaK involutionsPgp invs_pgp_invol σ, IsOnePI C ↔ ∃ D ∈ onePIPgp, D = C := by
  decide +kernel

/-- A contraction of `pgp` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI_iff_pgp (C : Contraction 1 1 kindsPgp) : IsOnePI C ↔ C ∈ onePIPgp :=
  (classify_pgp C.val.1 C (mem_withSigmaK _ invs_pgp_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `pgp`, for any instances. -/
theorem sum_isOnePI_pgp {instF : Fintype (Contraction 1 1 kindsPgp)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsPgp))}
    (G : Contraction 1 1 kindsPgp → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsPgp)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePIPgp).map G).sum :=
  sum_isOnePI_of_list _ onePI_pgp_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_pgp C)
    sign_pgp G

/-! ### `pfg` -/

/-- The kind sequence `pfg`. -/
def kindsPfg : Fin 3 → Wick.VertexKind := ![.photonCt, .fermionCt, .gauge]

/-- The photon pairings of `pfg`. -/
def involutionsPfg : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsPfg)) :=
  [photonPermK kindsPfg (psK kindsPfg 0 0)
        [(psK kindsPfg 0 1, psK kindsPfg 2 0)],
    photonPermK kindsPfg (psK kindsPfg 0 1)
        [(psK kindsPfg 0 0, psK kindsPfg 2 0)],
    photonPermK kindsPfg (psK kindsPfg 2 0)
        [(psK kindsPfg 0 0, psK kindsPfg 0 1)]]

theorem invs_pfg_invol : ∀ τ ∈ involutionsPfg, IsInvolK τ := by decide +kernel

theorem invs_pfg_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsPfg),
    IsInvolK τ → τ ∈ involutionsPfg := by decide +kernel

/-- The 1PI contractions of `pfg`. -/
def onePIPfg : List (Contraction 1 1 kindsPfg) :=
  []

theorem onePI_pfg_nodup : (onePIPfg).Nodup := by decide +kernel

theorem sign_pfg : ∀ C ∈ onePIPfg, fermionSign C = 1 := by decide +kernel

theorem classify_pfg : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsPfg),
    ∀ C ∈ withSigmaK involutionsPfg invs_pfg_invol σ, IsOnePI C ↔ ∃ D ∈ onePIPfg, D = C := by
  decide +kernel

/-- A contraction of `pfg` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI_iff_pfg (C : Contraction 1 1 kindsPfg) : IsOnePI C ↔ C ∈ onePIPfg :=
  (classify_pfg C.val.1 C (mem_withSigmaK _ invs_pfg_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `pfg`, for any instances. -/
theorem sum_isOnePI_pfg {instF : Fintype (Contraction 1 1 kindsPfg)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsPfg))}
    (G : Contraction 1 1 kindsPfg → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsPfg)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePIPfg).map G).sum :=
  sum_isOnePI_of_list _ onePI_pfg_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_pfg C)
    sign_pfg G

/-! ### `ppg` -/

/-- The kind sequence `ppg`. -/
def kindsPpg : Fin 3 → Wick.VertexKind := ![.photonCt, .photonCt, .gauge]

/-- The photon pairings of `ppg`. -/
def involutionsPpg : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsPpg)) :=
  [photonPermK kindsPpg (psK kindsPpg 0 0)
        [(psK kindsPpg 1 1, psK kindsPpg 2 0), (psK kindsPpg 0 1, psK kindsPpg 1 0)],
    photonPermK kindsPpg (psK kindsPpg 0 0)
        [(psK kindsPpg 1 0, psK kindsPpg 2 0), (psK kindsPpg 0 1, psK kindsPpg 1 1)],
    photonPermK kindsPpg (psK kindsPpg 0 0)
        [(psK kindsPpg 1 0, psK kindsPpg 1 1), (psK kindsPpg 0 1, psK kindsPpg 2 0)],
    photonPermK kindsPpg (psK kindsPpg 0 1)
        [(psK kindsPpg 1 1, psK kindsPpg 2 0), (psK kindsPpg 0 0, psK kindsPpg 1 0)],
    photonPermK kindsPpg (psK kindsPpg 0 1)
        [(psK kindsPpg 1 0, psK kindsPpg 2 0), (psK kindsPpg 0 0, psK kindsPpg 1 1)],
    photonPermK kindsPpg (psK kindsPpg 0 1)
        [(psK kindsPpg 1 0, psK kindsPpg 1 1), (psK kindsPpg 0 0, psK kindsPpg 2 0)],
    photonPermK kindsPpg (psK kindsPpg 1 0)
        [(psK kindsPpg 1 1, psK kindsPpg 2 0), (psK kindsPpg 0 0, psK kindsPpg 0 1)],
    photonPermK kindsPpg (psK kindsPpg 1 0)
        [(psK kindsPpg 0 1, psK kindsPpg 2 0), (psK kindsPpg 0 0, psK kindsPpg 1 1)],
    photonPermK kindsPpg (psK kindsPpg 1 0)
        [(psK kindsPpg 0 1, psK kindsPpg 1 1), (psK kindsPpg 0 0, psK kindsPpg 2 0)],
    photonPermK kindsPpg (psK kindsPpg 1 1)
        [(psK kindsPpg 1 0, psK kindsPpg 2 0), (psK kindsPpg 0 0, psK kindsPpg 0 1)],
    photonPermK kindsPpg (psK kindsPpg 1 1)
        [(psK kindsPpg 0 1, psK kindsPpg 2 0), (psK kindsPpg 0 0, psK kindsPpg 1 0)],
    photonPermK kindsPpg (psK kindsPpg 1 1)
        [(psK kindsPpg 0 1, psK kindsPpg 1 0), (psK kindsPpg 0 0, psK kindsPpg 2 0)],
    photonPermK kindsPpg (psK kindsPpg 2 0)
        [(psK kindsPpg 1 0, psK kindsPpg 1 1), (psK kindsPpg 0 0, psK kindsPpg 0 1)],
    photonPermK kindsPpg (psK kindsPpg 2 0)
        [(psK kindsPpg 0 1, psK kindsPpg 1 1), (psK kindsPpg 0 0, psK kindsPpg 1 0)],
    photonPermK kindsPpg (psK kindsPpg 2 0)
        [(psK kindsPpg 0 1, psK kindsPpg 1 0), (psK kindsPpg 0 0, psK kindsPpg 1 1)]]

theorem invs_ppg_invol : ∀ τ ∈ involutionsPpg, IsInvolK τ := by decide +kernel

theorem invs_ppg_complete : ∀ τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot kindsPpg),
    IsInvolK τ → τ ∈ involutionsPpg := by decide +kernel

/-- The 1PI contractions of `ppg`. -/
def onePIPpg : List (Contraction 1 1 kindsPpg) :=
  []

theorem onePI_ppg_nodup : (onePIPpg).Nodup := by decide +kernel

theorem sign_ppg : ∀ C ∈ onePIPpg, fermionSign C = 1 := by decide +kernel

theorem classify_ppg : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsPpg),
    ∀ C ∈ withSigmaK involutionsPpg invs_ppg_invol σ, IsOnePI C ↔ ∃ D ∈ onePIPpg, D = C := by
  decide +kernel

/-- A contraction of `ppg` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI_iff_ppg (C : Contraction 1 1 kindsPpg) : IsOnePI C ↔ C ∈ onePIPpg :=
  (classify_ppg C.val.1 C (mem_withSigmaK _ invs_ppg_complete C)).trans (by simp)

/-- The signed sum over the 1PI contractions of `ppg`, for any instances. -/
theorem sum_isOnePI_ppg {instF : Fintype (Contraction 1 1 kindsPpg)}
    {instD : DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := kindsPpg))}
    (G : Contraction 1 1 kindsPpg → ℂ) :
    ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 kindsPpg)).filter IsOnePI,
      ((fermionSign C : ℤ) : ℂ) * G C = ((onePIPpg).map G).sum :=
  sum_isOnePI_of_list _ onePI_ppg_nodup
    (fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isOnePI_iff_ppg C)
    sign_ppg G

end QED.TwoLoop.Enumeration

end
