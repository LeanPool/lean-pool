/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.GradedProof.SE2Enum

/-!
# The 1PI two-photon contractions of order four: counterterm kinds

Helper level for the Phase 5 Stage 2 goal (G-Π₂)
`QED.Graded.vacuumPolarizationPart_two_existsUnique` (decision D-57), step 1: the finite
enumeration. For the two-photon function (`nf = 0`, `nA = 2`) and every kind sequence `κ` of
total order (V₁) exactly `4` with two or three vertices
(`QED.GradedProof.SE2.filter_order_eq_four_two`, `…_three`), this file lists the 1PI
contractions (X₁₈). The candidate lists were produced by a re-implementation of the frozen
definitions (the generator `gen.py` of the Stage 2 scratch notes); nothing of it is trusted:
every statement is checked by the kernel (`decide +kernel`).

* `gC`, `Cg`: 2 each, the one-loop bubble with one vertex a `gaugeCt` vertex;
* `ggf`, `gfg`, `fgg`: 4 each, the one-loop bubble with the `fermionCt` vertex on one of its two
  electron lines;
* `ff`, `fp`, `pf`, `pp`, `ggp`, `gpg`, `pgg`: none (a `photonCt` vertex can only sit on an
  external leg, which is a bridge).

The four `gauge` vertices `gggg` are in `QED/GradedProof/VP2EnumG.lean`.

## Main statements

* `QED.GradedProof.VP2.isOnePI2_iff_<κ>`: a two-photon contraction of `κ` is 1PI iff it is
  listed.
-/

@[expose] public section

namespace QED.GradedProof.VP2

open QED.WickModel QED.TwoLoop.Enumeration QED.GradedProof.SE2

variable {N : ℕ}

/-- The fermion pairing with the closed loops `l₁ → l₂ → ⋯ → l₁` and no external fermion. -/
def fermionPerm0 (κ : Fin N → Wick.VertexKind) (loops : List (List (Wick.FermionVertex κ))) :
    Equiv.Perm (Fin 0 ⊕ Wick.FermionVertex κ) :=
  (loops.map fun l => (l.reverse.map Sum.inr).formPerm).prod

/-- The photon pairing given by a list of transpositions of the fields, with two external
photons. -/
def photonPerm2 (κ : Fin N → Wick.VertexKind)
    (pairs : List ((Fin 2 ⊕ Wick.PhotonSlot κ) × (Fin 2 ⊕ Wick.PhotonSlot κ))) :
    Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot κ) :=
  (pairs.map fun p => Equiv.swap p.1 p.2).prod

/-- A fixed-point-free involution of the photon fields. -/
def IsInvol2 {κ : Fin N → Wick.VertexKind} (τ : Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot κ)) : Prop :=
  ∀ b, τ (τ b) = b ∧ τ b ≠ b

instance {κ : Fin N → Wick.VertexKind} : DecidablePred (IsInvol2 (κ := κ)) := fun τ => by
  unfold IsInvol2; infer_instance

/-- The contractions with fermion pairing `σ` and a photon pairing from the list `invs`. -/
def withSigma2 {κ : Fin N → Wick.VertexKind}
    (invs : List (Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot κ))) (hinv : ∀ τ ∈ invs, IsInvol2 τ)
    (σ : Equiv.Perm (Fin 0 ⊕ Wick.FermionVertex κ)) : List (Contraction 0 2 κ) :=
  invs.attach.map fun τ => ⟨(σ, τ.val), fun b => hinv τ.val τ.property b⟩

theorem mem_withSigma2 {κ : Fin N → Wick.VertexKind}
    {invs : List (Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot κ))} (hinv : ∀ τ ∈ invs, IsInvol2 τ)
    (hcomp : ∀ τ, IsInvol2 τ → τ ∈ invs) (C : Contraction 0 2 κ) :
    C ∈ withSigma2 invs hinv C.val.1 :=
  List.mem_map.mpr ⟨⟨C.val.2, hcomp _ C.property⟩, List.mem_attach _ _, rfl⟩

/-! ### `gC` -/

/-- The photon pairings of `gC` with two external photons. -/
def involutionsTwoGC : List (Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot kindsGC)) :=
  [photonPerm2 kindsGC
        [(.inl 0, .inl 1),
         (.inr (psK kindsGC 0 0), .inr (psK kindsGC 1 0))],
    photonPerm2 kindsGC
        [(.inl 0, .inr (psK kindsGC 0 0)),
         (.inl 1, .inr (psK kindsGC 1 0))],
    photonPerm2 kindsGC
        [(.inl 0, .inr (psK kindsGC 1 0)),
         (.inl 1, .inr (psK kindsGC 0 0))]]

theorem invs2_gC_invol : ∀ τ ∈ involutionsTwoGC, IsInvol2 τ := by decide +kernel

theorem invs2_gC_complete :
    ∀ τ : Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot kindsGC), IsInvol2 τ → τ ∈ involutionsTwoGC := by
  decide +kernel

/-- The 1PI two-photon contractions of `gC`. -/
def onePITwoGC : List (Contraction 0 2 kindsGC) :=
  [⟨(fermionPerm0 kindsGC [[fvK kindsGC 0, fvK kindsGC 1]],
      photonPerm2 kindsGC
        [(.inl 0, .inr (psK kindsGC 0 0)),
         (.inl 1, .inr (psK kindsGC 1 0))]), by decide +kernel⟩,
    ⟨(fermionPerm0 kindsGC [[fvK kindsGC 0, fvK kindsGC 1]],
      photonPerm2 kindsGC
        [(.inl 0, .inr (psK kindsGC 1 0)),
         (.inl 1, .inr (psK kindsGC 0 0))]), by decide +kernel⟩]

theorem classify2_gC : ∀ σ : Equiv.Perm (Fin 0 ⊕ Wick.FermionVertex kindsGC),
    ∀ C ∈ withSigma2 involutionsTwoGC invs2_gC_invol σ, IsOnePI C ↔ ∃ D ∈ onePITwoGC, D = C := by
  decide +kernel

/-- A two-photon contraction of `gC` is 1PI iff it is one of the 2 listed. -/
theorem isOnePI2_iff_gC (C : Contraction 0 2 kindsGC) : IsOnePI C ↔ C ∈ onePITwoGC :=
  (classify2_gC C.val.1 C (mem_withSigma2 _ invs2_gC_complete C)).trans (by simp)

/-! ### `Cg` -/

/-- The photon pairings of `Cg` with two external photons. -/
def involutionsTwoCg : List (Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot kindsCg)) :=
  [photonPerm2 kindsCg
        [(.inl 0, .inl 1),
         (.inr (psK kindsCg 0 0), .inr (psK kindsCg 1 0))],
    photonPerm2 kindsCg
        [(.inl 0, .inr (psK kindsCg 0 0)),
         (.inl 1, .inr (psK kindsCg 1 0))],
    photonPerm2 kindsCg
        [(.inl 0, .inr (psK kindsCg 1 0)),
         (.inl 1, .inr (psK kindsCg 0 0))]]

theorem invs2_Cg_invol : ∀ τ ∈ involutionsTwoCg, IsInvol2 τ := by decide +kernel

theorem invs2_Cg_complete :
    ∀ τ : Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot kindsCg), IsInvol2 τ → τ ∈ involutionsTwoCg := by
  decide +kernel

/-- The 1PI two-photon contractions of `Cg`. -/
def onePITwoCg : List (Contraction 0 2 kindsCg) :=
  [⟨(fermionPerm0 kindsCg [[fvK kindsCg 0, fvK kindsCg 1]],
      photonPerm2 kindsCg
        [(.inl 0, .inr (psK kindsCg 0 0)),
         (.inl 1, .inr (psK kindsCg 1 0))]), by decide +kernel⟩,
    ⟨(fermionPerm0 kindsCg [[fvK kindsCg 0, fvK kindsCg 1]],
      photonPerm2 kindsCg
        [(.inl 0, .inr (psK kindsCg 1 0)),
         (.inl 1, .inr (psK kindsCg 0 0))]), by decide +kernel⟩]

theorem classify2_Cg : ∀ σ : Equiv.Perm (Fin 0 ⊕ Wick.FermionVertex kindsCg),
    ∀ C ∈ withSigma2 involutionsTwoCg invs2_Cg_invol σ, IsOnePI C ↔ ∃ D ∈ onePITwoCg, D = C := by
  decide +kernel

/-- A two-photon contraction of `Cg` is 1PI iff it is one of the 2 listed. -/
theorem isOnePI2_iff_Cg (C : Contraction 0 2 kindsCg) : IsOnePI C ↔ C ∈ onePITwoCg :=
  (classify2_Cg C.val.1 C (mem_withSigma2 _ invs2_Cg_complete C)).trans (by simp)

/-! ### `ff` -/

/-- The photon pairings of `ff` with two external photons. -/
def involutionsTwoFf : List (Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot kindsFf)) :=
  [photonPerm2 kindsFf
        [(.inl 0, .inl 1)]]

theorem invs2_ff_invol : ∀ τ ∈ involutionsTwoFf, IsInvol2 τ := by decide +kernel

theorem invs2_ff_complete :
    ∀ τ : Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot kindsFf), IsInvol2 τ → τ ∈ involutionsTwoFf := by
  decide +kernel

/-- The 1PI two-photon contractions of `ff`. -/
def onePITwoFf : List (Contraction 0 2 kindsFf) :=
  []

theorem classify2_ff : ∀ σ : Equiv.Perm (Fin 0 ⊕ Wick.FermionVertex kindsFf),
    ∀ C ∈ withSigma2 involutionsTwoFf invs2_ff_invol σ, IsOnePI C ↔ ∃ D ∈ onePITwoFf, D = C := by
  decide +kernel

/-- A two-photon contraction of `ff` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI2_iff_ff (C : Contraction 0 2 kindsFf) : IsOnePI C ↔ C ∈ onePITwoFf :=
  (classify2_ff C.val.1 C (mem_withSigma2 _ invs2_ff_complete C)).trans (by simp)

/-! ### `fp` -/

/-- The photon pairings of `fp` with two external photons. -/
def involutionsTwoFp : List (Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot kindsFp)) :=
  [photonPerm2 kindsFp
        [(.inl 0, .inl 1),
         (.inr (psK kindsFp 1 0), .inr (psK kindsFp 1 1))],
    photonPerm2 kindsFp
        [(.inl 0, .inr (psK kindsFp 1 0)),
         (.inl 1, .inr (psK kindsFp 1 1))],
    photonPerm2 kindsFp
        [(.inl 0, .inr (psK kindsFp 1 1)),
         (.inl 1, .inr (psK kindsFp 1 0))]]

theorem invs2_fp_invol : ∀ τ ∈ involutionsTwoFp, IsInvol2 τ := by decide +kernel

theorem invs2_fp_complete :
    ∀ τ : Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot kindsFp), IsInvol2 τ → τ ∈ involutionsTwoFp := by
  decide +kernel

/-- The 1PI two-photon contractions of `fp`. -/
def onePITwoFp : List (Contraction 0 2 kindsFp) :=
  []

theorem classify2_fp : ∀ σ : Equiv.Perm (Fin 0 ⊕ Wick.FermionVertex kindsFp),
    ∀ C ∈ withSigma2 involutionsTwoFp invs2_fp_invol σ, IsOnePI C ↔ ∃ D ∈ onePITwoFp, D = C := by
  decide +kernel

/-- A two-photon contraction of `fp` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI2_iff_fp (C : Contraction 0 2 kindsFp) : IsOnePI C ↔ C ∈ onePITwoFp :=
  (classify2_fp C.val.1 C (mem_withSigma2 _ invs2_fp_complete C)).trans (by simp)

/-! ### `pf` -/

/-- The photon pairings of `pf` with two external photons. -/
def involutionsTwoPf : List (Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot kindsPf)) :=
  [photonPerm2 kindsPf
        [(.inl 0, .inl 1),
         (.inr (psK kindsPf 0 0), .inr (psK kindsPf 0 1))],
    photonPerm2 kindsPf
        [(.inl 0, .inr (psK kindsPf 0 0)),
         (.inl 1, .inr (psK kindsPf 0 1))],
    photonPerm2 kindsPf
        [(.inl 0, .inr (psK kindsPf 0 1)),
         (.inl 1, .inr (psK kindsPf 0 0))]]

theorem invs2_pf_invol : ∀ τ ∈ involutionsTwoPf, IsInvol2 τ := by decide +kernel

theorem invs2_pf_complete :
    ∀ τ : Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot kindsPf), IsInvol2 τ → τ ∈ involutionsTwoPf := by
  decide +kernel

/-- The 1PI two-photon contractions of `pf`. -/
def onePITwoPf : List (Contraction 0 2 kindsPf) :=
  []

theorem classify2_pf : ∀ σ : Equiv.Perm (Fin 0 ⊕ Wick.FermionVertex kindsPf),
    ∀ C ∈ withSigma2 involutionsTwoPf invs2_pf_invol σ, IsOnePI C ↔ ∃ D ∈ onePITwoPf, D = C := by
  decide +kernel

/-- A two-photon contraction of `pf` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI2_iff_pf (C : Contraction 0 2 kindsPf) : IsOnePI C ↔ C ∈ onePITwoPf :=
  (classify2_pf C.val.1 C (mem_withSigma2 _ invs2_pf_complete C)).trans (by simp)

/-! ### `pp` -/

/-- The photon pairings of `pp` with two external photons. -/
def involutionsTwoPp : List (Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot kindsPp)) :=
  [photonPerm2 kindsPp
        [(.inl 0, .inl 1),
         (.inr (psK kindsPp 0 0), .inr (psK kindsPp 0 1)),
         (.inr (psK kindsPp 1 0), .inr (psK kindsPp 1 1))],
    photonPerm2 kindsPp
        [(.inl 0, .inl 1),
         (.inr (psK kindsPp 0 0), .inr (psK kindsPp 1 0)),
         (.inr (psK kindsPp 0 1), .inr (psK kindsPp 1 1))],
    photonPerm2 kindsPp
        [(.inl 0, .inl 1),
         (.inr (psK kindsPp 0 0), .inr (psK kindsPp 1 1)),
         (.inr (psK kindsPp 0 1), .inr (psK kindsPp 1 0))],
    photonPerm2 kindsPp
        [(.inl 0, .inr (psK kindsPp 0 0)),
         (.inl 1, .inr (psK kindsPp 0 1)),
         (.inr (psK kindsPp 1 0), .inr (psK kindsPp 1 1))],
    photonPerm2 kindsPp
        [(.inl 0, .inr (psK kindsPp 0 0)),
         (.inl 1, .inr (psK kindsPp 1 0)),
         (.inr (psK kindsPp 0 1), .inr (psK kindsPp 1 1))],
    photonPerm2 kindsPp
        [(.inl 0, .inr (psK kindsPp 0 0)),
         (.inl 1, .inr (psK kindsPp 1 1)),
         (.inr (psK kindsPp 0 1), .inr (psK kindsPp 1 0))],
    photonPerm2 kindsPp
        [(.inl 0, .inr (psK kindsPp 0 1)),
         (.inl 1, .inr (psK kindsPp 0 0)),
         (.inr (psK kindsPp 1 0), .inr (psK kindsPp 1 1))],
    photonPerm2 kindsPp
        [(.inl 0, .inr (psK kindsPp 0 1)),
         (.inl 1, .inr (psK kindsPp 1 0)),
         (.inr (psK kindsPp 0 0), .inr (psK kindsPp 1 1))],
    photonPerm2 kindsPp
        [(.inl 0, .inr (psK kindsPp 0 1)),
         (.inl 1, .inr (psK kindsPp 1 1)),
         (.inr (psK kindsPp 0 0), .inr (psK kindsPp 1 0))],
    photonPerm2 kindsPp
        [(.inl 0, .inr (psK kindsPp 1 0)),
         (.inl 1, .inr (psK kindsPp 0 0)),
         (.inr (psK kindsPp 0 1), .inr (psK kindsPp 1 1))],
    photonPerm2 kindsPp
        [(.inl 0, .inr (psK kindsPp 1 0)),
         (.inl 1, .inr (psK kindsPp 0 1)),
         (.inr (psK kindsPp 0 0), .inr (psK kindsPp 1 1))],
    photonPerm2 kindsPp
        [(.inl 0, .inr (psK kindsPp 1 0)),
         (.inl 1, .inr (psK kindsPp 1 1)),
         (.inr (psK kindsPp 0 0), .inr (psK kindsPp 0 1))],
    photonPerm2 kindsPp
        [(.inl 0, .inr (psK kindsPp 1 1)),
         (.inl 1, .inr (psK kindsPp 0 0)),
         (.inr (psK kindsPp 0 1), .inr (psK kindsPp 1 0))],
    photonPerm2 kindsPp
        [(.inl 0, .inr (psK kindsPp 1 1)),
         (.inl 1, .inr (psK kindsPp 0 1)),
         (.inr (psK kindsPp 0 0), .inr (psK kindsPp 1 0))],
    photonPerm2 kindsPp
        [(.inl 0, .inr (psK kindsPp 1 1)),
         (.inl 1, .inr (psK kindsPp 1 0)),
         (.inr (psK kindsPp 0 0), .inr (psK kindsPp 0 1))]]

theorem invs2_pp_invol : ∀ τ ∈ involutionsTwoPp, IsInvol2 τ := by decide +kernel

theorem invs2_pp_complete :
    ∀ τ : Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot kindsPp), IsInvol2 τ → τ ∈ involutionsTwoPp := by
  decide +kernel

/-- The 1PI two-photon contractions of `pp`. -/
def onePITwoPp : List (Contraction 0 2 kindsPp) :=
  []

theorem classify2_pp : ∀ σ : Equiv.Perm (Fin 0 ⊕ Wick.FermionVertex kindsPp),
    ∀ C ∈ withSigma2 involutionsTwoPp invs2_pp_invol σ, IsOnePI C ↔ ∃ D ∈ onePITwoPp, D = C := by
  decide +kernel

/-- A two-photon contraction of `pp` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI2_iff_pp (C : Contraction 0 2 kindsPp) : IsOnePI C ↔ C ∈ onePITwoPp :=
  (classify2_pp C.val.1 C (mem_withSigma2 _ invs2_pp_complete C)).trans (by simp)

/-! ### `ggf` -/

/-- The photon pairings of `ggf` with two external photons. -/
def involutionsTwoGgf : List (Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot kindsGgf)) :=
  [photonPerm2 kindsGgf
        [(.inl 0, .inl 1),
         (.inr (psK kindsGgf 0 0), .inr (psK kindsGgf 1 0))],
    photonPerm2 kindsGgf
        [(.inl 0, .inr (psK kindsGgf 0 0)),
         (.inl 1, .inr (psK kindsGgf 1 0))],
    photonPerm2 kindsGgf
        [(.inl 0, .inr (psK kindsGgf 1 0)),
         (.inl 1, .inr (psK kindsGgf 0 0))]]

theorem invs2_ggf_invol : ∀ τ ∈ involutionsTwoGgf, IsInvol2 τ := by decide +kernel

theorem invs2_ggf_complete :
    ∀ τ : Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot kindsGgf), IsInvol2 τ → τ ∈ involutionsTwoGgf := by
  decide +kernel

/-- The 1PI two-photon contractions of `ggf`. -/
def onePITwoGgf : List (Contraction 0 2 kindsGgf) :=
  [⟨(fermionPerm0 kindsGgf [[fvK kindsGgf 0, fvK kindsGgf 2, fvK kindsGgf 1]],
      photonPerm2 kindsGgf
        [(.inl 0, .inr (psK kindsGgf 0 0)),
         (.inl 1, .inr (psK kindsGgf 1 0))]), by decide +kernel⟩,
    ⟨(fermionPerm0 kindsGgf [[fvK kindsGgf 0, fvK kindsGgf 1, fvK kindsGgf 2]],
      photonPerm2 kindsGgf
        [(.inl 0, .inr (psK kindsGgf 0 0)),
         (.inl 1, .inr (psK kindsGgf 1 0))]), by decide +kernel⟩,
    ⟨(fermionPerm0 kindsGgf [[fvK kindsGgf 0, fvK kindsGgf 2, fvK kindsGgf 1]],
      photonPerm2 kindsGgf
        [(.inl 0, .inr (psK kindsGgf 1 0)),
         (.inl 1, .inr (psK kindsGgf 0 0))]), by decide +kernel⟩,
    ⟨(fermionPerm0 kindsGgf [[fvK kindsGgf 0, fvK kindsGgf 1, fvK kindsGgf 2]],
      photonPerm2 kindsGgf
        [(.inl 0, .inr (psK kindsGgf 1 0)),
         (.inl 1, .inr (psK kindsGgf 0 0))]), by decide +kernel⟩]

theorem classify2_ggf : ∀ σ : Equiv.Perm (Fin 0 ⊕ Wick.FermionVertex kindsGgf),
    ∀ C ∈ withSigma2 involutionsTwoGgf invs2_ggf_invol σ, IsOnePI C ↔ ∃ D ∈ onePITwoGgf, D = C := by
  decide +kernel

/-- A two-photon contraction of `ggf` is 1PI iff it is one of the 4 listed. -/
theorem isOnePI2_iff_ggf (C : Contraction 0 2 kindsGgf) : IsOnePI C ↔ C ∈ onePITwoGgf :=
  (classify2_ggf C.val.1 C (mem_withSigma2 _ invs2_ggf_complete C)).trans (by simp)

/-! ### `ggp` -/

/-- The photon pairings of `ggp` with two external photons. -/
def involutionsTwoGgp : List (Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot kindsGgp)) :=
  [photonPerm2 kindsGgp
        [(.inl 0, .inl 1),
         (.inr (psK kindsGgp 0 0), .inr (psK kindsGgp 1 0)),
         (.inr (psK kindsGgp 2 0), .inr (psK kindsGgp 2 1))],
    photonPerm2 kindsGgp
        [(.inl 0, .inl 1),
         (.inr (psK kindsGgp 0 0), .inr (psK kindsGgp 2 0)),
         (.inr (psK kindsGgp 1 0), .inr (psK kindsGgp 2 1))],
    photonPerm2 kindsGgp
        [(.inl 0, .inl 1),
         (.inr (psK kindsGgp 0 0), .inr (psK kindsGgp 2 1)),
         (.inr (psK kindsGgp 1 0), .inr (psK kindsGgp 2 0))],
    photonPerm2 kindsGgp
        [(.inl 0, .inr (psK kindsGgp 0 0)),
         (.inl 1, .inr (psK kindsGgp 1 0)),
         (.inr (psK kindsGgp 2 0), .inr (psK kindsGgp 2 1))],
    photonPerm2 kindsGgp
        [(.inl 0, .inr (psK kindsGgp 0 0)),
         (.inl 1, .inr (psK kindsGgp 2 0)),
         (.inr (psK kindsGgp 1 0), .inr (psK kindsGgp 2 1))],
    photonPerm2 kindsGgp
        [(.inl 0, .inr (psK kindsGgp 0 0)),
         (.inl 1, .inr (psK kindsGgp 2 1)),
         (.inr (psK kindsGgp 1 0), .inr (psK kindsGgp 2 0))],
    photonPerm2 kindsGgp
        [(.inl 0, .inr (psK kindsGgp 1 0)),
         (.inl 1, .inr (psK kindsGgp 0 0)),
         (.inr (psK kindsGgp 2 0), .inr (psK kindsGgp 2 1))],
    photonPerm2 kindsGgp
        [(.inl 0, .inr (psK kindsGgp 1 0)),
         (.inl 1, .inr (psK kindsGgp 2 0)),
         (.inr (psK kindsGgp 0 0), .inr (psK kindsGgp 2 1))],
    photonPerm2 kindsGgp
        [(.inl 0, .inr (psK kindsGgp 1 0)),
         (.inl 1, .inr (psK kindsGgp 2 1)),
         (.inr (psK kindsGgp 0 0), .inr (psK kindsGgp 2 0))],
    photonPerm2 kindsGgp
        [(.inl 0, .inr (psK kindsGgp 2 0)),
         (.inl 1, .inr (psK kindsGgp 0 0)),
         (.inr (psK kindsGgp 1 0), .inr (psK kindsGgp 2 1))],
    photonPerm2 kindsGgp
        [(.inl 0, .inr (psK kindsGgp 2 0)),
         (.inl 1, .inr (psK kindsGgp 1 0)),
         (.inr (psK kindsGgp 0 0), .inr (psK kindsGgp 2 1))],
    photonPerm2 kindsGgp
        [(.inl 0, .inr (psK kindsGgp 2 0)),
         (.inl 1, .inr (psK kindsGgp 2 1)),
         (.inr (psK kindsGgp 0 0), .inr (psK kindsGgp 1 0))],
    photonPerm2 kindsGgp
        [(.inl 0, .inr (psK kindsGgp 2 1)),
         (.inl 1, .inr (psK kindsGgp 0 0)),
         (.inr (psK kindsGgp 1 0), .inr (psK kindsGgp 2 0))],
    photonPerm2 kindsGgp
        [(.inl 0, .inr (psK kindsGgp 2 1)),
         (.inl 1, .inr (psK kindsGgp 1 0)),
         (.inr (psK kindsGgp 0 0), .inr (psK kindsGgp 2 0))],
    photonPerm2 kindsGgp
        [(.inl 0, .inr (psK kindsGgp 2 1)),
         (.inl 1, .inr (psK kindsGgp 2 0)),
         (.inr (psK kindsGgp 0 0), .inr (psK kindsGgp 1 0))]]

theorem invs2_ggp_invol : ∀ τ ∈ involutionsTwoGgp, IsInvol2 τ := by decide +kernel

theorem invs2_ggp_complete :
    ∀ τ : Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot kindsGgp), IsInvol2 τ → τ ∈ involutionsTwoGgp := by
  decide +kernel

/-- The 1PI two-photon contractions of `ggp`. -/
def onePITwoGgp : List (Contraction 0 2 kindsGgp) :=
  []

theorem classify2_ggp : ∀ σ : Equiv.Perm (Fin 0 ⊕ Wick.FermionVertex kindsGgp),
    ∀ C ∈ withSigma2 involutionsTwoGgp invs2_ggp_invol σ, IsOnePI C ↔ ∃ D ∈ onePITwoGgp, D = C := by
  decide +kernel

/-- A two-photon contraction of `ggp` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI2_iff_ggp (C : Contraction 0 2 kindsGgp) : IsOnePI C ↔ C ∈ onePITwoGgp :=
  (classify2_ggp C.val.1 C (mem_withSigma2 _ invs2_ggp_complete C)).trans (by simp)

/-! ### `gfg` -/

/-- The photon pairings of `gfg` with two external photons. -/
def involutionsTwoGfg : List (Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot kindsGfg)) :=
  [photonPerm2 kindsGfg
        [(.inl 0, .inl 1),
         (.inr (psK kindsGfg 0 0), .inr (psK kindsGfg 2 0))],
    photonPerm2 kindsGfg
        [(.inl 0, .inr (psK kindsGfg 0 0)),
         (.inl 1, .inr (psK kindsGfg 2 0))],
    photonPerm2 kindsGfg
        [(.inl 0, .inr (psK kindsGfg 2 0)),
         (.inl 1, .inr (psK kindsGfg 0 0))]]

theorem invs2_gfg_invol : ∀ τ ∈ involutionsTwoGfg, IsInvol2 τ := by decide +kernel

theorem invs2_gfg_complete :
    ∀ τ : Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot kindsGfg), IsInvol2 τ → τ ∈ involutionsTwoGfg := by
  decide +kernel

/-- The 1PI two-photon contractions of `gfg`. -/
def onePITwoGfg : List (Contraction 0 2 kindsGfg) :=
  [⟨(fermionPerm0 kindsGfg [[fvK kindsGfg 0, fvK kindsGfg 2, fvK kindsGfg 1]],
      photonPerm2 kindsGfg
        [(.inl 0, .inr (psK kindsGfg 0 0)),
         (.inl 1, .inr (psK kindsGfg 2 0))]), by decide +kernel⟩,
    ⟨(fermionPerm0 kindsGfg [[fvK kindsGfg 0, fvK kindsGfg 1, fvK kindsGfg 2]],
      photonPerm2 kindsGfg
        [(.inl 0, .inr (psK kindsGfg 0 0)),
         (.inl 1, .inr (psK kindsGfg 2 0))]), by decide +kernel⟩,
    ⟨(fermionPerm0 kindsGfg [[fvK kindsGfg 0, fvK kindsGfg 2, fvK kindsGfg 1]],
      photonPerm2 kindsGfg
        [(.inl 0, .inr (psK kindsGfg 2 0)),
         (.inl 1, .inr (psK kindsGfg 0 0))]), by decide +kernel⟩,
    ⟨(fermionPerm0 kindsGfg [[fvK kindsGfg 0, fvK kindsGfg 1, fvK kindsGfg 2]],
      photonPerm2 kindsGfg
        [(.inl 0, .inr (psK kindsGfg 2 0)),
         (.inl 1, .inr (psK kindsGfg 0 0))]), by decide +kernel⟩]

theorem classify2_gfg : ∀ σ : Equiv.Perm (Fin 0 ⊕ Wick.FermionVertex kindsGfg),
    ∀ C ∈ withSigma2 involutionsTwoGfg invs2_gfg_invol σ, IsOnePI C ↔ ∃ D ∈ onePITwoGfg, D = C := by
  decide +kernel

/-- A two-photon contraction of `gfg` is 1PI iff it is one of the 4 listed. -/
theorem isOnePI2_iff_gfg (C : Contraction 0 2 kindsGfg) : IsOnePI C ↔ C ∈ onePITwoGfg :=
  (classify2_gfg C.val.1 C (mem_withSigma2 _ invs2_gfg_complete C)).trans (by simp)

/-! ### `gpg` -/

/-- The photon pairings of `gpg` with two external photons. -/
def involutionsTwoGpg : List (Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot kindsGpg)) :=
  [photonPerm2 kindsGpg
        [(.inl 0, .inl 1),
         (.inr (psK kindsGpg 0 0), .inr (psK kindsGpg 1 0)),
         (.inr (psK kindsGpg 1 1), .inr (psK kindsGpg 2 0))],
    photonPerm2 kindsGpg
        [(.inl 0, .inl 1),
         (.inr (psK kindsGpg 0 0), .inr (psK kindsGpg 1 1)),
         (.inr (psK kindsGpg 1 0), .inr (psK kindsGpg 2 0))],
    photonPerm2 kindsGpg
        [(.inl 0, .inl 1),
         (.inr (psK kindsGpg 0 0), .inr (psK kindsGpg 2 0)),
         (.inr (psK kindsGpg 1 0), .inr (psK kindsGpg 1 1))],
    photonPerm2 kindsGpg
        [(.inl 0, .inr (psK kindsGpg 0 0)),
         (.inl 1, .inr (psK kindsGpg 1 0)),
         (.inr (psK kindsGpg 1 1), .inr (psK kindsGpg 2 0))],
    photonPerm2 kindsGpg
        [(.inl 0, .inr (psK kindsGpg 0 0)),
         (.inl 1, .inr (psK kindsGpg 1 1)),
         (.inr (psK kindsGpg 1 0), .inr (psK kindsGpg 2 0))],
    photonPerm2 kindsGpg
        [(.inl 0, .inr (psK kindsGpg 0 0)),
         (.inl 1, .inr (psK kindsGpg 2 0)),
         (.inr (psK kindsGpg 1 0), .inr (psK kindsGpg 1 1))],
    photonPerm2 kindsGpg
        [(.inl 0, .inr (psK kindsGpg 1 0)),
         (.inl 1, .inr (psK kindsGpg 0 0)),
         (.inr (psK kindsGpg 1 1), .inr (psK kindsGpg 2 0))],
    photonPerm2 kindsGpg
        [(.inl 0, .inr (psK kindsGpg 1 0)),
         (.inl 1, .inr (psK kindsGpg 1 1)),
         (.inr (psK kindsGpg 0 0), .inr (psK kindsGpg 2 0))],
    photonPerm2 kindsGpg
        [(.inl 0, .inr (psK kindsGpg 1 0)),
         (.inl 1, .inr (psK kindsGpg 2 0)),
         (.inr (psK kindsGpg 0 0), .inr (psK kindsGpg 1 1))],
    photonPerm2 kindsGpg
        [(.inl 0, .inr (psK kindsGpg 1 1)),
         (.inl 1, .inr (psK kindsGpg 0 0)),
         (.inr (psK kindsGpg 1 0), .inr (psK kindsGpg 2 0))],
    photonPerm2 kindsGpg
        [(.inl 0, .inr (psK kindsGpg 1 1)),
         (.inl 1, .inr (psK kindsGpg 1 0)),
         (.inr (psK kindsGpg 0 0), .inr (psK kindsGpg 2 0))],
    photonPerm2 kindsGpg
        [(.inl 0, .inr (psK kindsGpg 1 1)),
         (.inl 1, .inr (psK kindsGpg 2 0)),
         (.inr (psK kindsGpg 0 0), .inr (psK kindsGpg 1 0))],
    photonPerm2 kindsGpg
        [(.inl 0, .inr (psK kindsGpg 2 0)),
         (.inl 1, .inr (psK kindsGpg 0 0)),
         (.inr (psK kindsGpg 1 0), .inr (psK kindsGpg 1 1))],
    photonPerm2 kindsGpg
        [(.inl 0, .inr (psK kindsGpg 2 0)),
         (.inl 1, .inr (psK kindsGpg 1 0)),
         (.inr (psK kindsGpg 0 0), .inr (psK kindsGpg 1 1))],
    photonPerm2 kindsGpg
        [(.inl 0, .inr (psK kindsGpg 2 0)),
         (.inl 1, .inr (psK kindsGpg 1 1)),
         (.inr (psK kindsGpg 0 0), .inr (psK kindsGpg 1 0))]]

theorem invs2_gpg_invol : ∀ τ ∈ involutionsTwoGpg, IsInvol2 τ := by decide +kernel

theorem invs2_gpg_complete :
    ∀ τ : Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot kindsGpg), IsInvol2 τ → τ ∈ involutionsTwoGpg := by
  decide +kernel

/-- The 1PI two-photon contractions of `gpg`. -/
def onePITwoGpg : List (Contraction 0 2 kindsGpg) :=
  []

theorem classify2_gpg : ∀ σ : Equiv.Perm (Fin 0 ⊕ Wick.FermionVertex kindsGpg),
    ∀ C ∈ withSigma2 involutionsTwoGpg invs2_gpg_invol σ, IsOnePI C ↔ ∃ D ∈ onePITwoGpg, D = C := by
  decide +kernel

/-- A two-photon contraction of `gpg` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI2_iff_gpg (C : Contraction 0 2 kindsGpg) : IsOnePI C ↔ C ∈ onePITwoGpg :=
  (classify2_gpg C.val.1 C (mem_withSigma2 _ invs2_gpg_complete C)).trans (by simp)

/-! ### `fgg` -/

/-- The photon pairings of `fgg` with two external photons. -/
def involutionsTwoFgg : List (Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot kindsFgg)) :=
  [photonPerm2 kindsFgg
        [(.inl 0, .inl 1),
         (.inr (psK kindsFgg 1 0), .inr (psK kindsFgg 2 0))],
    photonPerm2 kindsFgg
        [(.inl 0, .inr (psK kindsFgg 1 0)),
         (.inl 1, .inr (psK kindsFgg 2 0))],
    photonPerm2 kindsFgg
        [(.inl 0, .inr (psK kindsFgg 2 0)),
         (.inl 1, .inr (psK kindsFgg 1 0))]]

theorem invs2_fgg_invol : ∀ τ ∈ involutionsTwoFgg, IsInvol2 τ := by decide +kernel

theorem invs2_fgg_complete :
    ∀ τ : Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot kindsFgg), IsInvol2 τ → τ ∈ involutionsTwoFgg := by
  decide +kernel

/-- The 1PI two-photon contractions of `fgg`. -/
def onePITwoFgg : List (Contraction 0 2 kindsFgg) :=
  [⟨(fermionPerm0 kindsFgg [[fvK kindsFgg 0, fvK kindsFgg 2, fvK kindsFgg 1]],
      photonPerm2 kindsFgg
        [(.inl 0, .inr (psK kindsFgg 1 0)),
         (.inl 1, .inr (psK kindsFgg 2 0))]), by decide +kernel⟩,
    ⟨(fermionPerm0 kindsFgg [[fvK kindsFgg 0, fvK kindsFgg 1, fvK kindsFgg 2]],
      photonPerm2 kindsFgg
        [(.inl 0, .inr (psK kindsFgg 1 0)),
         (.inl 1, .inr (psK kindsFgg 2 0))]), by decide +kernel⟩,
    ⟨(fermionPerm0 kindsFgg [[fvK kindsFgg 0, fvK kindsFgg 2, fvK kindsFgg 1]],
      photonPerm2 kindsFgg
        [(.inl 0, .inr (psK kindsFgg 2 0)),
         (.inl 1, .inr (psK kindsFgg 1 0))]), by decide +kernel⟩,
    ⟨(fermionPerm0 kindsFgg [[fvK kindsFgg 0, fvK kindsFgg 1, fvK kindsFgg 2]],
      photonPerm2 kindsFgg
        [(.inl 0, .inr (psK kindsFgg 2 0)),
         (.inl 1, .inr (psK kindsFgg 1 0))]), by decide +kernel⟩]

theorem classify2_fgg : ∀ σ : Equiv.Perm (Fin 0 ⊕ Wick.FermionVertex kindsFgg),
    ∀ C ∈ withSigma2 involutionsTwoFgg invs2_fgg_invol σ, IsOnePI C ↔ ∃ D ∈ onePITwoFgg, D = C := by
  decide +kernel

/-- A two-photon contraction of `fgg` is 1PI iff it is one of the 4 listed. -/
theorem isOnePI2_iff_fgg (C : Contraction 0 2 kindsFgg) : IsOnePI C ↔ C ∈ onePITwoFgg :=
  (classify2_fgg C.val.1 C (mem_withSigma2 _ invs2_fgg_complete C)).trans (by simp)

/-! ### `pgg` -/

/-- The photon pairings of `pgg` with two external photons. -/
def involutionsTwoPgg : List (Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot kindsPgg)) :=
  [photonPerm2 kindsPgg
        [(.inl 0, .inl 1),
         (.inr (psK kindsPgg 0 0), .inr (psK kindsPgg 0 1)),
         (.inr (psK kindsPgg 1 0), .inr (psK kindsPgg 2 0))],
    photonPerm2 kindsPgg
        [(.inl 0, .inl 1),
         (.inr (psK kindsPgg 0 0), .inr (psK kindsPgg 1 0)),
         (.inr (psK kindsPgg 0 1), .inr (psK kindsPgg 2 0))],
    photonPerm2 kindsPgg
        [(.inl 0, .inl 1),
         (.inr (psK kindsPgg 0 0), .inr (psK kindsPgg 2 0)),
         (.inr (psK kindsPgg 0 1), .inr (psK kindsPgg 1 0))],
    photonPerm2 kindsPgg
        [(.inl 0, .inr (psK kindsPgg 0 0)),
         (.inl 1, .inr (psK kindsPgg 0 1)),
         (.inr (psK kindsPgg 1 0), .inr (psK kindsPgg 2 0))],
    photonPerm2 kindsPgg
        [(.inl 0, .inr (psK kindsPgg 0 0)),
         (.inl 1, .inr (psK kindsPgg 1 0)),
         (.inr (psK kindsPgg 0 1), .inr (psK kindsPgg 2 0))],
    photonPerm2 kindsPgg
        [(.inl 0, .inr (psK kindsPgg 0 0)),
         (.inl 1, .inr (psK kindsPgg 2 0)),
         (.inr (psK kindsPgg 0 1), .inr (psK kindsPgg 1 0))],
    photonPerm2 kindsPgg
        [(.inl 0, .inr (psK kindsPgg 0 1)),
         (.inl 1, .inr (psK kindsPgg 0 0)),
         (.inr (psK kindsPgg 1 0), .inr (psK kindsPgg 2 0))],
    photonPerm2 kindsPgg
        [(.inl 0, .inr (psK kindsPgg 0 1)),
         (.inl 1, .inr (psK kindsPgg 1 0)),
         (.inr (psK kindsPgg 0 0), .inr (psK kindsPgg 2 0))],
    photonPerm2 kindsPgg
        [(.inl 0, .inr (psK kindsPgg 0 1)),
         (.inl 1, .inr (psK kindsPgg 2 0)),
         (.inr (psK kindsPgg 0 0), .inr (psK kindsPgg 1 0))],
    photonPerm2 kindsPgg
        [(.inl 0, .inr (psK kindsPgg 1 0)),
         (.inl 1, .inr (psK kindsPgg 0 0)),
         (.inr (psK kindsPgg 0 1), .inr (psK kindsPgg 2 0))],
    photonPerm2 kindsPgg
        [(.inl 0, .inr (psK kindsPgg 1 0)),
         (.inl 1, .inr (psK kindsPgg 0 1)),
         (.inr (psK kindsPgg 0 0), .inr (psK kindsPgg 2 0))],
    photonPerm2 kindsPgg
        [(.inl 0, .inr (psK kindsPgg 1 0)),
         (.inl 1, .inr (psK kindsPgg 2 0)),
         (.inr (psK kindsPgg 0 0), .inr (psK kindsPgg 0 1))],
    photonPerm2 kindsPgg
        [(.inl 0, .inr (psK kindsPgg 2 0)),
         (.inl 1, .inr (psK kindsPgg 0 0)),
         (.inr (psK kindsPgg 0 1), .inr (psK kindsPgg 1 0))],
    photonPerm2 kindsPgg
        [(.inl 0, .inr (psK kindsPgg 2 0)),
         (.inl 1, .inr (psK kindsPgg 0 1)),
         (.inr (psK kindsPgg 0 0), .inr (psK kindsPgg 1 0))],
    photonPerm2 kindsPgg
        [(.inl 0, .inr (psK kindsPgg 2 0)),
         (.inl 1, .inr (psK kindsPgg 1 0)),
         (.inr (psK kindsPgg 0 0), .inr (psK kindsPgg 0 1))]]

theorem invs2_pgg_invol : ∀ τ ∈ involutionsTwoPgg, IsInvol2 τ := by decide +kernel

theorem invs2_pgg_complete :
    ∀ τ : Equiv.Perm (Fin 2 ⊕ Wick.PhotonSlot kindsPgg), IsInvol2 τ → τ ∈ involutionsTwoPgg := by
  decide +kernel

/-- The 1PI two-photon contractions of `pgg`. -/
def onePITwoPgg : List (Contraction 0 2 kindsPgg) :=
  []

theorem classify2_pgg : ∀ σ : Equiv.Perm (Fin 0 ⊕ Wick.FermionVertex kindsPgg),
    ∀ C ∈ withSigma2 involutionsTwoPgg invs2_pgg_invol σ, IsOnePI C ↔ ∃ D ∈ onePITwoPgg, D = C := by
  decide +kernel

/-- A two-photon contraction of `pgg` is 1PI iff it is one of the 0 listed. -/
theorem isOnePI2_iff_pgg (C : Contraction 0 2 kindsPgg) : IsOnePI C ↔ C ∈ onePITwoPgg :=
  (classify2_pgg C.val.1 C (mem_withSigma2 _ invs2_pgg_complete C)).trans (by simp)


end QED.GradedProof.VP2

end
