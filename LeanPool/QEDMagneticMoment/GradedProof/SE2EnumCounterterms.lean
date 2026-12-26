/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.GradedProof.SE2EnumBase

/-! # Self-energy contractions with counterterms -/

@[expose] public section

namespace QED.GradedProof.SE2

open QED.WickModel QED.TwoLoop.Enumeration

/-! ### `gC` -/

/-- The kind sequence `gC`. -/
def kindsGC : Fin 2 → Wick.VertexKind := ![.gauge, .gaugeCt]

/-- The photon pairings of `gC`. -/
def involutionsGC : List (Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsGC)) :=
  [photonPerm0 kindsGC
        [(psK kindsGC 0 0, psK kindsGC 1 0)]]

theorem invs_gC_invol : ∀ τ ∈ involutionsGC, IsInvol0 τ := by decide +kernel

theorem invs_gC_complete :
    ∀ τ : Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsGC), IsInvol0 τ → τ ∈ involutionsGC := by
  decide +kernel

/-- The 1PI contractions of `gC`. -/
def onePIGC : List (Contraction 1 0 kindsGC) :=
  [⟨(fermionPermL kindsGC [fvK kindsGC 1, fvK kindsGC 0] [],
      photonPerm0 kindsGC
        [(psK kindsGC 0 0, psK kindsGC 1 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGC [fvK kindsGC 0, fvK kindsGC 1] [],
      photonPerm0 kindsGC
        [(psK kindsGC 0 0, psK kindsGC 1 0)]), by decide +kernel⟩]

theorem onePI_gC_nodup : (onePIGC).Nodup := by decide +kernel

theorem classify_gC : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsGC),
    ∀ C ∈ withSigma0 involutionsGC invs_gC_invol σ, IsOnePI C ↔ ∃ D ∈ onePIGC, D = C := by
  decide +kernel

/-- A contraction of `gC` is 1PI iff it is one of the 2 listed. -/
theorem isOnePI_iff_gC (C : Contraction 1 0 kindsGC) : IsOnePI C ↔ C ∈ onePIGC :=
  (classify_gC C.val.1 C (mem_withSigma0 _ invs_gC_complete C)).trans (by simp)

/-! ### `Cg` -/

/-- The kind sequence `Cg`. -/
def kindsCg : Fin 2 → Wick.VertexKind := ![.gaugeCt, .gauge]

/-- The photon pairings of `Cg`. -/
def involutionsCg : List (Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsCg)) :=
  [photonPerm0 kindsCg
        [(psK kindsCg 0 0, psK kindsCg 1 0)]]

theorem invs_Cg_invol : ∀ τ ∈ involutionsCg, IsInvol0 τ := by decide +kernel

theorem invs_Cg_complete :
    ∀ τ : Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsCg), IsInvol0 τ → τ ∈ involutionsCg := by
  decide +kernel

/-- The 1PI contractions of `Cg`. -/
def onePICg : List (Contraction 1 0 kindsCg) :=
  [⟨(fermionPermL kindsCg [fvK kindsCg 1, fvK kindsCg 0] [],
      photonPerm0 kindsCg
        [(psK kindsCg 0 0, psK kindsCg 1 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsCg [fvK kindsCg 0, fvK kindsCg 1] [],
      photonPerm0 kindsCg
        [(psK kindsCg 0 0, psK kindsCg 1 0)]), by decide +kernel⟩]

theorem onePI_Cg_nodup : (onePICg).Nodup := by decide +kernel

theorem classify_Cg : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsCg),
    ∀ C ∈ withSigma0 involutionsCg invs_Cg_invol σ, IsOnePI C ↔ ∃ D ∈ onePICg, D = C := by
  decide +kernel

/-- A contraction of `Cg` is 1PI iff it is one of the 2 listed. -/
theorem isOnePI_iff_Cg (C : Contraction 1 0 kindsCg) : IsOnePI C ↔ C ∈ onePICg :=
  (classify_Cg C.val.1 C (mem_withSigma0 _ invs_Cg_complete C)).trans (by simp)

/-! ### `ff` -/

/-- The kind sequence `ff`. -/
def kindsFf : Fin 2 → Wick.VertexKind := ![.fermionCt, .fermionCt]

/-- The photon pairings of `ff`. -/
def involutionsFf : List (Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsFf)) :=
  [photonPerm0 kindsFf
        []]

theorem invs_ff_invol : ∀ τ ∈ involutionsFf, IsInvol0 τ := by decide +kernel

theorem invs_ff_complete :
    ∀ τ : Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsFf), IsInvol0 τ → τ ∈ involutionsFf := by
  decide +kernel

/-- The 1PI contractions of `ff`. -/
def onePIFf : List (Contraction 1 0 kindsFf) :=
  []

theorem onePI_ff_nodup : (onePIFf).Nodup := by decide +kernel

theorem classify_ff : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsFf),
    ∀ C ∈ withSigma0 involutionsFf invs_ff_invol σ, IsOnePI C ↔ ∃ D ∈ onePIFf, D = C := by
  decide +kernel

/-- A contraction of `ff` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI_iff_ff (C : Contraction 1 0 kindsFf) : IsOnePI C ↔ C ∈ onePIFf :=
  (classify_ff C.val.1 C (mem_withSigma0 _ invs_ff_complete C)).trans (by simp)

/-! ### `fp` -/

/-- The kind sequence `fp`. -/
def kindsFp : Fin 2 → Wick.VertexKind := ![.fermionCt, .photonCt]

/-- The photon pairings of `fp`. -/
def involutionsFp : List (Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsFp)) :=
  [photonPerm0 kindsFp
        [(psK kindsFp 1 0, psK kindsFp 1 1)]]

theorem invs_fp_invol : ∀ τ ∈ involutionsFp, IsInvol0 τ := by decide +kernel

theorem invs_fp_complete :
    ∀ τ : Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsFp), IsInvol0 τ → τ ∈ involutionsFp := by
  decide +kernel

/-- The 1PI contractions of `fp`. -/
def onePIFp : List (Contraction 1 0 kindsFp) :=
  []

theorem onePI_fp_nodup : (onePIFp).Nodup := by decide +kernel

theorem classify_fp : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsFp),
    ∀ C ∈ withSigma0 involutionsFp invs_fp_invol σ, IsOnePI C ↔ ∃ D ∈ onePIFp, D = C := by
  decide +kernel

/-- A contraction of `fp` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI_iff_fp (C : Contraction 1 0 kindsFp) : IsOnePI C ↔ C ∈ onePIFp :=
  (classify_fp C.val.1 C (mem_withSigma0 _ invs_fp_complete C)).trans (by simp)

/-! ### `pf` -/

/-- The kind sequence `pf`. -/
def kindsPf : Fin 2 → Wick.VertexKind := ![.photonCt, .fermionCt]

/-- The photon pairings of `pf`. -/
def involutionsPf : List (Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsPf)) :=
  [photonPerm0 kindsPf
        [(psK kindsPf 0 0, psK kindsPf 0 1)]]

theorem invs_pf_invol : ∀ τ ∈ involutionsPf, IsInvol0 τ := by decide +kernel

theorem invs_pf_complete :
    ∀ τ : Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsPf), IsInvol0 τ → τ ∈ involutionsPf := by
  decide +kernel

/-- The 1PI contractions of `pf`. -/
def onePIPf : List (Contraction 1 0 kindsPf) :=
  []

theorem onePI_pf_nodup : (onePIPf).Nodup := by decide +kernel

theorem classify_pf : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsPf),
    ∀ C ∈ withSigma0 involutionsPf invs_pf_invol σ, IsOnePI C ↔ ∃ D ∈ onePIPf, D = C := by
  decide +kernel

/-- A contraction of `pf` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI_iff_pf (C : Contraction 1 0 kindsPf) : IsOnePI C ↔ C ∈ onePIPf :=
  (classify_pf C.val.1 C (mem_withSigma0 _ invs_pf_complete C)).trans (by simp)

/-! ### `pp` -/

/-- The kind sequence `pp`. -/
def kindsPp : Fin 2 → Wick.VertexKind := ![.photonCt, .photonCt]

/-- The photon pairings of `pp`. -/
def involutionsPp : List (Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsPp)) :=
  [photonPerm0 kindsPp
        [(psK kindsPp 0 0, psK kindsPp 0 1),
         (psK kindsPp 1 0, psK kindsPp 1 1)],
    photonPerm0 kindsPp
        [(psK kindsPp 0 0, psK kindsPp 1 0),
         (psK kindsPp 0 1, psK kindsPp 1 1)],
    photonPerm0 kindsPp
        [(psK kindsPp 0 0, psK kindsPp 1 1),
         (psK kindsPp 0 1, psK kindsPp 1 0)]]

theorem invs_pp_invol : ∀ τ ∈ involutionsPp, IsInvol0 τ := by decide +kernel

theorem invs_pp_complete :
    ∀ τ : Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsPp), IsInvol0 τ → τ ∈ involutionsPp := by
  decide +kernel

/-- The 1PI contractions of `pp`. -/
def onePIPp : List (Contraction 1 0 kindsPp) :=
  []

theorem onePI_pp_nodup : (onePIPp).Nodup := by decide +kernel

theorem classify_pp : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsPp),
    ∀ C ∈ withSigma0 involutionsPp invs_pp_invol σ, IsOnePI C ↔ ∃ D ∈ onePIPp, D = C := by
  decide +kernel

/-- A contraction of `pp` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI_iff_pp (C : Contraction 1 0 kindsPp) : IsOnePI C ↔ C ∈ onePIPp :=
  (classify_pp C.val.1 C (mem_withSigma0 _ invs_pp_complete C)).trans (by simp)

/-! ### `ggf` -/

/-- The kind sequence `ggf`. -/
def kindsGgf : Fin 3 → Wick.VertexKind := ![.gauge, .gauge, .fermionCt]

/-- The photon pairings of `ggf`. -/
def involutionsGgf : List (Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsGgf)) :=
  [photonPerm0 kindsGgf
        [(psK kindsGgf 0 0, psK kindsGgf 1 0)]]

theorem invs_ggf_invol : ∀ τ ∈ involutionsGgf, IsInvol0 τ := by decide +kernel

theorem invs_ggf_complete :
    ∀ τ : Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsGgf), IsInvol0 τ → τ ∈ involutionsGgf := by
  decide +kernel

/-- The 1PI contractions of `ggf`. -/
def onePIGgf : List (Contraction 1 0 kindsGgf) :=
  [⟨(fermionPermL kindsGgf [fvK kindsGgf 1, fvK kindsGgf 2, fvK kindsGgf 0] [],
      photonPerm0 kindsGgf
        [(psK kindsGgf 0 0, psK kindsGgf 1 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGgf [fvK kindsGgf 0, fvK kindsGgf 2, fvK kindsGgf 1] [],
      photonPerm0 kindsGgf
        [(psK kindsGgf 0 0, psK kindsGgf 1 0)]), by decide +kernel⟩]

theorem onePI_ggf_nodup : (onePIGgf).Nodup := by decide +kernel

theorem classify_ggf : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsGgf),
    ∀ C ∈ withSigma0 involutionsGgf invs_ggf_invol σ, IsOnePI C ↔ ∃ D ∈ onePIGgf, D = C := by
  decide +kernel

/-- A contraction of `ggf` is 1PI iff it is one of the 2 listed. -/
theorem isOnePI_iff_ggf (C : Contraction 1 0 kindsGgf) : IsOnePI C ↔ C ∈ onePIGgf :=
  (classify_ggf C.val.1 C (mem_withSigma0 _ invs_ggf_complete C)).trans (by simp)

/-! ### `ggp` -/

/-- The kind sequence `ggp`. -/
def kindsGgp : Fin 3 → Wick.VertexKind := ![.gauge, .gauge, .photonCt]

/-- The photon pairings of `ggp`. -/
def involutionsGgp : List (Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsGgp)) :=
  [photonPerm0 kindsGgp
        [(psK kindsGgp 0 0, psK kindsGgp 1 0),
         (psK kindsGgp 2 0, psK kindsGgp 2 1)],
    photonPerm0 kindsGgp
        [(psK kindsGgp 0 0, psK kindsGgp 2 0),
         (psK kindsGgp 1 0, psK kindsGgp 2 1)],
    photonPerm0 kindsGgp
        [(psK kindsGgp 0 0, psK kindsGgp 2 1),
         (psK kindsGgp 1 0, psK kindsGgp 2 0)]]

theorem invs_ggp_invol : ∀ τ ∈ involutionsGgp, IsInvol0 τ := by decide +kernel

theorem invs_ggp_complete :
    ∀ τ : Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsGgp), IsInvol0 τ → τ ∈ involutionsGgp := by
  decide +kernel

/-- The 1PI contractions of `ggp`. -/
def onePIGgp : List (Contraction 1 0 kindsGgp) :=
  [⟨(fermionPermL kindsGgp [fvK kindsGgp 1, fvK kindsGgp 0] [],
      photonPerm0 kindsGgp
        [(psK kindsGgp 0 0, psK kindsGgp 2 0),
         (psK kindsGgp 1 0, psK kindsGgp 2 1)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGgp [fvK kindsGgp 1, fvK kindsGgp 0] [],
      photonPerm0 kindsGgp
        [(psK kindsGgp 0 0, psK kindsGgp 2 1),
         (psK kindsGgp 1 0, psK kindsGgp 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGgp [fvK kindsGgp 0, fvK kindsGgp 1] [],
      photonPerm0 kindsGgp
        [(psK kindsGgp 0 0, psK kindsGgp 2 0),
         (psK kindsGgp 1 0, psK kindsGgp 2 1)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGgp [fvK kindsGgp 0, fvK kindsGgp 1] [],
      photonPerm0 kindsGgp
        [(psK kindsGgp 0 0, psK kindsGgp 2 1),
         (psK kindsGgp 1 0, psK kindsGgp 2 0)]), by decide +kernel⟩]

theorem onePI_ggp_nodup : (onePIGgp).Nodup := by decide +kernel

theorem classify_ggp : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsGgp),
    ∀ C ∈ withSigma0 involutionsGgp invs_ggp_invol σ, IsOnePI C ↔ ∃ D ∈ onePIGgp, D = C := by
  decide +kernel

/-- A contraction of `ggp` is 1PI iff it is one of the 4 listed. -/
theorem isOnePI_iff_ggp (C : Contraction 1 0 kindsGgp) : IsOnePI C ↔ C ∈ onePIGgp :=
  (classify_ggp C.val.1 C (mem_withSigma0 _ invs_ggp_complete C)).trans (by simp)

/-! ### `gfg` -/

/-- The kind sequence `gfg`. -/
def kindsGfg : Fin 3 → Wick.VertexKind := ![.gauge, .fermionCt, .gauge]

/-- The photon pairings of `gfg`. -/
def involutionsGfg : List (Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsGfg)) :=
  [photonPerm0 kindsGfg
        [(psK kindsGfg 0 0, psK kindsGfg 2 0)]]

theorem invs_gfg_invol : ∀ τ ∈ involutionsGfg, IsInvol0 τ := by decide +kernel

theorem invs_gfg_complete :
    ∀ τ : Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsGfg), IsInvol0 τ → τ ∈ involutionsGfg := by
  decide +kernel

/-- The 1PI contractions of `gfg`. -/
def onePIGfg : List (Contraction 1 0 kindsGfg) :=
  [⟨(fermionPermL kindsGfg [fvK kindsGfg 2, fvK kindsGfg 1, fvK kindsGfg 0] [],
      photonPerm0 kindsGfg
        [(psK kindsGfg 0 0, psK kindsGfg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGfg [fvK kindsGfg 0, fvK kindsGfg 1, fvK kindsGfg 2] [],
      photonPerm0 kindsGfg
        [(psK kindsGfg 0 0, psK kindsGfg 2 0)]), by decide +kernel⟩]

theorem onePI_gfg_nodup : (onePIGfg).Nodup := by decide +kernel

theorem classify_gfg : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsGfg),
    ∀ C ∈ withSigma0 involutionsGfg invs_gfg_invol σ, IsOnePI C ↔ ∃ D ∈ onePIGfg, D = C := by
  decide +kernel

/-- A contraction of `gfg` is 1PI iff it is one of the 2 listed. -/
theorem isOnePI_iff_gfg (C : Contraction 1 0 kindsGfg) : IsOnePI C ↔ C ∈ onePIGfg :=
  (classify_gfg C.val.1 C (mem_withSigma0 _ invs_gfg_complete C)).trans (by simp)

/-! ### `gpg` -/

/-- The kind sequence `gpg`. -/
def kindsGpg : Fin 3 → Wick.VertexKind := ![.gauge, .photonCt, .gauge]

/-- The photon pairings of `gpg`. -/
def involutionsGpg : List (Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsGpg)) :=
  [photonPerm0 kindsGpg
        [(psK kindsGpg 0 0, psK kindsGpg 1 0),
         (psK kindsGpg 1 1, psK kindsGpg 2 0)],
    photonPerm0 kindsGpg
        [(psK kindsGpg 0 0, psK kindsGpg 1 1),
         (psK kindsGpg 1 0, psK kindsGpg 2 0)],
    photonPerm0 kindsGpg
        [(psK kindsGpg 0 0, psK kindsGpg 2 0),
         (psK kindsGpg 1 0, psK kindsGpg 1 1)]]

theorem invs_gpg_invol : ∀ τ ∈ involutionsGpg, IsInvol0 τ := by decide +kernel

theorem invs_gpg_complete :
    ∀ τ : Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsGpg), IsInvol0 τ → τ ∈ involutionsGpg := by
  decide +kernel

/-- The 1PI contractions of `gpg`. -/
def onePIGpg : List (Contraction 1 0 kindsGpg) :=
  [⟨(fermionPermL kindsGpg [fvK kindsGpg 2, fvK kindsGpg 0] [],
      photonPerm0 kindsGpg
        [(psK kindsGpg 0 0, psK kindsGpg 1 0),
         (psK kindsGpg 1 1, psK kindsGpg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGpg [fvK kindsGpg 2, fvK kindsGpg 0] [],
      photonPerm0 kindsGpg
        [(psK kindsGpg 0 0, psK kindsGpg 1 1),
         (psK kindsGpg 1 0, psK kindsGpg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGpg [fvK kindsGpg 0, fvK kindsGpg 2] [],
      photonPerm0 kindsGpg
        [(psK kindsGpg 0 0, psK kindsGpg 1 0),
         (psK kindsGpg 1 1, psK kindsGpg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGpg [fvK kindsGpg 0, fvK kindsGpg 2] [],
      photonPerm0 kindsGpg
        [(psK kindsGpg 0 0, psK kindsGpg 1 1),
         (psK kindsGpg 1 0, psK kindsGpg 2 0)]), by decide +kernel⟩]

theorem onePI_gpg_nodup : (onePIGpg).Nodup := by decide +kernel

theorem classify_gpg : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsGpg),
    ∀ C ∈ withSigma0 involutionsGpg invs_gpg_invol σ, IsOnePI C ↔ ∃ D ∈ onePIGpg, D = C := by
  decide +kernel

/-- A contraction of `gpg` is 1PI iff it is one of the 4 listed. -/
theorem isOnePI_iff_gpg (C : Contraction 1 0 kindsGpg) : IsOnePI C ↔ C ∈ onePIGpg :=
  (classify_gpg C.val.1 C (mem_withSigma0 _ invs_gpg_complete C)).trans (by simp)

/-! ### `fgg` -/

/-- The kind sequence `fgg`. -/
def kindsFgg : Fin 3 → Wick.VertexKind := ![.fermionCt, .gauge, .gauge]

/-- The photon pairings of `fgg`. -/
def involutionsFgg : List (Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsFgg)) :=
  [photonPerm0 kindsFgg
        [(psK kindsFgg 1 0, psK kindsFgg 2 0)]]

theorem invs_fgg_invol : ∀ τ ∈ involutionsFgg, IsInvol0 τ := by decide +kernel

theorem invs_fgg_complete :
    ∀ τ : Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsFgg), IsInvol0 τ → τ ∈ involutionsFgg := by
  decide +kernel

/-- The 1PI contractions of `fgg`. -/
def onePIFgg : List (Contraction 1 0 kindsFgg) :=
  [⟨(fermionPermL kindsFgg [fvK kindsFgg 2, fvK kindsFgg 0, fvK kindsFgg 1] [],
      photonPerm0 kindsFgg
        [(psK kindsFgg 1 0, psK kindsFgg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsFgg [fvK kindsFgg 1, fvK kindsFgg 0, fvK kindsFgg 2] [],
      photonPerm0 kindsFgg
        [(psK kindsFgg 1 0, psK kindsFgg 2 0)]), by decide +kernel⟩]

theorem onePI_fgg_nodup : (onePIFgg).Nodup := by decide +kernel

theorem classify_fgg : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsFgg),
    ∀ C ∈ withSigma0 involutionsFgg invs_fgg_invol σ, IsOnePI C ↔ ∃ D ∈ onePIFgg, D = C := by
  decide +kernel

/-- A contraction of `fgg` is 1PI iff it is one of the 2 listed. -/
theorem isOnePI_iff_fgg (C : Contraction 1 0 kindsFgg) : IsOnePI C ↔ C ∈ onePIFgg :=
  (classify_fgg C.val.1 C (mem_withSigma0 _ invs_fgg_complete C)).trans (by simp)

/-! ### `pgg` -/

/-- The kind sequence `pgg`. -/
def kindsPgg : Fin 3 → Wick.VertexKind := ![.photonCt, .gauge, .gauge]

/-- The photon pairings of `pgg`. -/
def involutionsPgg : List (Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsPgg)) :=
  [photonPerm0 kindsPgg
        [(psK kindsPgg 0 0, psK kindsPgg 0 1),
         (psK kindsPgg 1 0, psK kindsPgg 2 0)],
    photonPerm0 kindsPgg
        [(psK kindsPgg 0 0, psK kindsPgg 1 0),
         (psK kindsPgg 0 1, psK kindsPgg 2 0)],
    photonPerm0 kindsPgg
        [(psK kindsPgg 0 0, psK kindsPgg 2 0),
         (psK kindsPgg 0 1, psK kindsPgg 1 0)]]

theorem invs_pgg_invol : ∀ τ ∈ involutionsPgg, IsInvol0 τ := by decide +kernel

theorem invs_pgg_complete :
    ∀ τ : Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsPgg), IsInvol0 τ → τ ∈ involutionsPgg := by
  decide +kernel

/-- The 1PI contractions of `pgg`. -/
def onePIPgg : List (Contraction 1 0 kindsPgg) :=
  [⟨(fermionPermL kindsPgg [fvK kindsPgg 2, fvK kindsPgg 1] [],
      photonPerm0 kindsPgg
        [(psK kindsPgg 0 0, psK kindsPgg 1 0),
         (psK kindsPgg 0 1, psK kindsPgg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsPgg [fvK kindsPgg 2, fvK kindsPgg 1] [],
      photonPerm0 kindsPgg
        [(psK kindsPgg 0 0, psK kindsPgg 2 0),
         (psK kindsPgg 0 1, psK kindsPgg 1 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsPgg [fvK kindsPgg 1, fvK kindsPgg 2] [],
      photonPerm0 kindsPgg
        [(psK kindsPgg 0 0, psK kindsPgg 1 0),
         (psK kindsPgg 0 1, psK kindsPgg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsPgg [fvK kindsPgg 1, fvK kindsPgg 2] [],
      photonPerm0 kindsPgg
        [(psK kindsPgg 0 0, psK kindsPgg 2 0),
         (psK kindsPgg 0 1, psK kindsPgg 1 0)]), by decide +kernel⟩]

theorem onePI_pgg_nodup : (onePIPgg).Nodup := by decide +kernel

theorem classify_pgg : ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsPgg),
    ∀ C ∈ withSigma0 involutionsPgg invs_pgg_invol σ, IsOnePI C ↔ ∃ D ∈ onePIPgg, D = C := by
  decide +kernel

/-- A contraction of `pgg` is 1PI iff it is one of the 4 listed. -/
theorem isOnePI_iff_pgg (C : Contraction 1 0 kindsPgg) : IsOnePI C ↔ C ∈ onePIPgg :=
  (classify_pgg C.val.1 C (mem_withSigma0 _ invs_pgg_complete C)).trans (by simp)

end QED.GradedProof.SE2

end
