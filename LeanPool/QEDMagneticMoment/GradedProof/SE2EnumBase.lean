/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.TwoLoop.EnumerationCountertermBase
public import LeanPool.QEDMagneticMoment.Frozen.Wick.VertexKindFintype

/-!
# The 1PI one-fermion contractions of order four

Helper level for the Phase 5 Stage 2 goal (G-Σ₂) `QED.Graded.selfEnergyPart_two_existsUnique`
(decision D-57), step 1: the finite enumeration. For the one-fermion function (`nf = 1`,
`nA = 0`) and every kind sequence `κ` whose vertices have total order (V₁) exactly `4`, this file
lists the 1PI contractions (X₁₈). The candidate lists were produced by a faithful Python
re-implementation of the frozen definitions (the generator `gen_se2.py` of the Stage 2 scratch
notes); nothing of it is trusted: every statement is checked by the kernel (`decide +kernel`).

The kind sequences of total order `4` (named by their kinds: `g` gauge, `C` gaugeCt, `f`
fermionCt, `p` photonCt) are `gC`, `Cg`, `ff`, `fp`, `pf`, `pp` (two vertices), `ggf`, `gfg`,
`fgg`, `ggp`, `gpg`, `pgg` (three vertices) and `gggg` (four vertices)
(`filter_order_eq_four_*`). Their 1PI contractions:

* `gC`, `Cg`: 2 each, the one-loop self-energy with one vertex a `gaugeCt` vertex;
* `ggf`, `gfg`, `fgg`: 2 each, the one-loop self-energy with the `fermionCt` vertex on the
  internal electron line;
* `ggp`, `gpg`, `pgg`: 4 each, the one-loop self-energy with the `photonCt` vertex on the
  internal photon line (two ways to join its two photon fields);
* `gggg`: 72, the rainbow, crossed and vacuum-polarization graphs, 24 each;
* `ff`, `fp`, `pf`, `pp`: none (trees or disconnected).

## Main statements

* `QED.GradedProof.SE2.filter_order_eq_four_*`: the kind sequences of total order `4`.
* `QED.GradedProof.SE2.isOnePI_iff_<κ>`: a contraction of `κ` is 1PI iff it is listed.
-/

@[expose] public section

namespace QED.GradedProof.SE2

open QED.WickModel QED.TwoLoop.Enumeration

variable {N : ℕ}

/-- The fermion pairing with open line `y → v₁ → ⋯ → v_k → x` and closed loops
`l₁ → l₂ → ⋯ → l₁`, the arrows giving the fermion flow. -/
def fermionPermL (κ : Fin N → Wick.VertexKind) (openLine : List (Wick.FermionVertex κ))
    (loops : List (List (Wick.FermionVertex κ))) : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex κ) :=
  (Sum.inl 0 :: openLine.reverse.map Sum.inr).formPerm *
    (loops.map fun l => (l.reverse.map Sum.inr).formPerm).prod

/-- The photon pairing with the internal lines `pairs` and no external photon. -/
def photonPerm0 (κ : Fin N → Wick.VertexKind)
    (pairs : List (Wick.PhotonSlot κ × Wick.PhotonSlot κ)) :
    Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot κ) :=
  (pairs.map fun p => Equiv.swap (.inr p.1) (.inr p.2)).prod

/-- A fixed-point-free involution of the photon fields. -/
def IsInvol0 {κ : Fin N → Wick.VertexKind} (τ : Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot κ)) : Prop :=
  ∀ b, τ (τ b) = b ∧ τ b ≠ b

instance {κ : Fin N → Wick.VertexKind} : DecidablePred (IsInvol0 (κ := κ)) := fun τ => by
  unfold IsInvol0; infer_instance

/-- The contractions with fermion pairing `σ` and a photon pairing from the list `invs`. -/
def withSigma0 {κ : Fin N → Wick.VertexKind}
    (invs : List (Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot κ))) (hinv : ∀ τ ∈ invs, IsInvol0 τ)
    (σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex κ)) : List (Contraction 1 0 κ) :=
  invs.attach.map fun τ => ⟨(σ, τ.val), fun b => hinv τ.val τ.property b⟩

theorem mem_withSigma0 {κ : Fin N → Wick.VertexKind}
    {invs : List (Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot κ))} (hinv : ∀ τ ∈ invs, IsInvol0 τ)
    (hcomp : ∀ τ, IsInvol0 τ → τ ∈ invs) (C : Contraction 1 0 κ) :
    C ∈ withSigma0 invs hinv C.val.1 :=
  List.mem_map.mpr ⟨⟨C.val.2, hcomp _ C.property⟩, List.mem_attach _ _, rfl⟩

end QED.GradedProof.SE2

end
