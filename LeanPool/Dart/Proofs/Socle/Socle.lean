/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Annihilators.Annihilator
public import LeanPool.Dart.Proofs.Injectivity.Essential
public import TauCeti.RingTheory.SimpleModule.Socle
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Jacobson.Radical

/-! # Socles

The socle of a module is `TauCeti.socle R M` (the supremum of its simple submodules). The ring
version `Ring.socle R` is that socle for `R` as a module over itself, mirroring Mathlib's
`Ring.jacobson R = Module.jacobson R R`; this file collects the ring-specific facts about it.
(Essential submodules and the CS condition live in
`DartLean/Slop/Injectivity/Essential.lean`.) -/

@[expose] public section

namespace DartLean

universe u



/-- The (left) socle of a ring: `TauCeti.socle` of `R` as a module over itself, i.e. the sum of
all minimal left ideals — in the same way Mathlib's `Ring.jacobson R` is `Module.jacobson R R`.

Per this project's left-handed convention this is the socle of `Ideal R = Submodule R R`,
the *left* ideal lattice; DART's "right socle" is `Ring.socle Rᵐᵒᵖ`.

Shared by `P98`/`P99`/`P100`/`P101`/`P18` and the `LOG_*` theorems relating them. -/
abbrev _root_.Ring.socle (R : Type*) [Ring R] : Ideal R := TauCeti.socle R R

/-- `Ring.socle R` is the supremum of the simple left ideals (`TauCeti.socle` does not expose its
body, so this is the unfolding lemma). -/
theorem _root_.Ring.socle_def (R : Type*) [Ring R] :
    Ring.socle R = sSup {p : Ideal R | IsSimpleModule R p} :=
  le_antisymm (TauCeti.socle_le fun _ hm => le_sSup hm) (sSup_le fun _ hm => TauCeti.le_socle hm)

/-- The defining set of the socle is exactly the set of atoms of the ideal lattice
(`isSimpleModule_iff_isAtom`). -/
theorem socle_eq_sSup_atoms (R : Type*) [Ring R] :
    Ring.socle R = sSup {p : Ideal R | IsAtom p} := by
  simp only [Ring.socle_def, isSimpleModule_iff_isAtom]

/-- The socle is carried to the socle by the order isomorphism of ideal lattices
induced by a ring isomorphism. -/
theorem socle_comap {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) :
    φ.idealComapOrderIso (Ring.socle S) = Ring.socle R := by
  rw [socle_eq_sSup_atoms, socle_eq_sSup_atoms,
    OrderIso.map_sSup_eq_sSup_symm_preimage]
  congr 1
  ext p
  simpa using OrderIso.isAtom_iff φ.idealComapOrderIso.symm p

/-- Equivalently: a ring isomorphism carries the socle onto the socle. -/
theorem socle_map {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) :
    (Ring.socle R).map (φ : R →+* S) = Ring.socle S := by
  have h2 := congrArg φ.idealComapOrderIso.symm (socle_comap φ)
  rw [OrderIso.symm_apply_apply] at h2
  exact h2.symm

/-- The socle is a semisimple module (`TauCeti.isSemisimpleModule_socle`). -/
instance isSemisimpleModule_socle (R : Type*) [Ring R] :
    IsSemisimpleModule R (Ring.socle R) :=
  TauCeti.isSemisimpleModule_socle

/-- The socle is the *largest* semisimple submodule: every left ideal that is semisimple as a
module is contained in `Ring.socle R` (`TauCeti.le_socle_iff_isSemisimpleModule`). -/
theorem le_socle_of_isSemisimpleModule {R : Type*} [Ring R] (N : Ideal R)
    [IsSemisimpleModule R N] : N ≤ Ring.socle R :=
  TauCeti.le_socle_iff_isSemisimpleModule.mpr ‹_›

/-- **`Ring.socle R = ⊤` is exactly semisimplicity of `R`** (`TauCeti.socle_eq_top_iff`, since
`IsSemisimpleRing R` unfolds to `IsSemisimpleModule R R`). -/
theorem socle_eq_top_iff_isSemisimpleRing (R : Type u) [Ring R] :
    Ring.socle R = ⊤ ↔ IsSemisimpleRing R :=
  TauCeti.socle_eq_top_iff

/-! ### The socle and the Jacobson radical

The two inclusions of `soc(R) = r(J(R))`, the identity that drives the classical
quasi-Frobenius/Nakayama-permutation argument (see `P18/Def.lean`). -/

/-- The Jacobson radical annihilates the socle: `J(R) ≤ ann(soc(R))`. This is the easy inclusion
of `soc(R) = r(J(R))`; the reverse inclusion needs `R ⧸ J(R)` semisimple. -/
theorem jacobson_le_annihilator_socle (R : Type u) [Ring R] :
    Ring.jacobson R ≤ Module.annihilator R (Ring.socle R) :=
  IsSemisimpleModule.jacobson_le_annihilator R _

/-- Elementwise form of `jacobson_le_annihilator_socle`: every element of the Jacobson radical
kills every element of the socle. -/
theorem jacobson_mul_socle_eq_zero {R : Type u} [Ring R] {j s : R}
    (hj : j ∈ Ring.jacobson R) (hs : s ∈ Ring.socle R) : j * s = 0 := by
  have h := Module.mem_annihilator.mp (jacobson_le_annihilator_socle R hj) ⟨s, hs⟩
  simpa [Subtype.ext_iff] using h

/-- `rightAnnihilatorIdeal I` is an `I`-torsion module by definition, hence carries an `R ⧸ I`-
module structure via `Module.IsTorsionBySet.module`. -/
theorem isTorsionBySet_rightAnnihilatorIdeal {R : Type u} [Ring R] (I : Ideal R) [I.IsTwoSided] :
    Module.IsTorsionBySet R (rightAnnihilatorIdeal I) I := by
  rintro ⟨x, hx⟩ ⟨a, ha⟩
  exact Subtype.ext (by simpa using hx a ha)

/-- **The hard inclusion of `soc(R) = r(J(R))`**, conditional on `R ⧸ J(R)` being semisimple
(true for every semiprimary ring): the right annihilator of the Jacobson radical is contained in
the socle, `r(J(R)) ≤ soc(R)`.

Proof: `r(J(R))` is `J(R)`-torsion by definition, hence an `R ⧸ J(R)`-module
(`Module.IsTorsionBySet.module`, using that `Ring.jacobson R` is two-sided); over the semisimple
ring `R ⧸ J(R)` every module is semisimple, and `Module.IsTorsionBySet.isSemisimpleModule_iff`
transports that semisimplicity back to `R`, whence `r(J(R))` lies below the socle by
`le_socle_of_isSemisimpleModule`. -/
theorem rightAnnihilatorIdeal_jacobson_le_socle (R : Type u) [Ring R]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] :
    rightAnnihilatorIdeal (Ring.jacobson R) ≤ Ring.socle R := by
  have hT := isTorsionBySet_rightAnnihilatorIdeal (Ring.jacobson R)
  let _ := hT.module
  have : IsSemisimpleModule R (rightAnnihilatorIdeal (Ring.jacobson R)) :=
    hT.isSemisimpleModule_iff.mp inferInstance
  exact le_socle_of_isSemisimpleModule _

/-- **`soc(R) = r(J(R))`**, conditional on `R ⧸ J(R)` semisimple. The inclusion
`soc(R) ≤ r(J(R))` is `jacobson_mul_socle_eq_zero` (unconditional); the reverse is
`rightAnnihilatorIdeal_jacobson_le_socle`. In particular this holds for every semiprimary ring
(via the instance `IsSemiprimaryRing.isSemisimpleRing`). -/
theorem socle_eq_rightAnnihilatorIdeal_jacobson (R : Type u) [Ring R]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] :
    Ring.socle R = rightAnnihilatorIdeal (Ring.jacobson R) :=
  le_antisymm
    (fun _s hs => mem_rightAnnihilatorIdeal.mpr fun _j hj => jacobson_mul_socle_eq_zero hj hs)
    (rightAnnihilatorIdeal_jacobson_le_socle R)

/-- **A nonzero left artinian ring has a minimal left ideal.**  So a nontrivial ring whose socle
vanishes cannot be left artinian — which is how `RING_000056` is seen to be non-artinian on the
left. -/
theorem not_isArtinianRing_of_socle_eq_bot {R : Type*} [Ring R] [Nontrivial R]
    (h : Ring.socle R = ⊥) : ¬ IsArtinianRing R := by
  intro hart
  obtain ⟨m, hm₀, hmin⟩ := IsArtinian.set_has_minimal (R := R) (M := R)
    {I : Ideal R | I ≠ ⊥} ⟨⊤, top_ne_bot⟩
  have hatom : IsAtom m := ⟨hm₀, fun b hb => by
    by_contra hb0
    exact hmin b hb0 hb⟩
  have hle : m ≤ Ring.socle R := TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hatom)
  rw [h, le_bot_iff] at hle
  exact hm₀ hle

/-- **A left artinian ring has essential (left) socle.** For every nonzero left ideal `K`, DCC
picks a minimal member `M` of the nonzero ideals `≤ K`; comparability is not needed here (unlike
`isSimpleModule_socle_of_chain`), just minimality: any `b < M` is `≤ K` too, so minimality of `M`
forces `b = ⊥`, i.e. `M` is an atom of the ideal lattice, hence a simple submodule contained in
both `Ring.socle R` and `K`. This is the "essential socle" half of `LOG_000250`
(`DartLean/Slop/RingTheorems/T250.lean`); the "simple socle" half needs the extra uniserial
hypothesis and is `isSimpleModule_socle_of_chain` in `DartLean/Slop/Distributive/ChainRing.lean`. -/
theorem isEssential_socle_of_isArtinianRing (R : Type u) [Ring R] [IsArtinianRing R] :
    IsEssential (Ring.socle R) := by
  intro K hK
  obtain ⟨M, ⟨hMne, hMK⟩, hMmin⟩ := IsArtinian.set_has_minimal (R := R) (M := R)
    {I : Ideal R | I ≠ ⊥ ∧ I ≤ K} ⟨K, hK, le_refl K⟩
  have hatom : IsAtom M := ⟨hMne, fun b hb => by
    by_contra hb0
    exact hMmin b ⟨hb0, hb.le.trans hMK⟩ hb⟩
  have hMsoc : M ≤ Ring.socle R := TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hatom)
  intro hbot
  exact hMne (le_bot_iff.mp (hbot ▸ le_inf hMsoc hMK))

end DartLean
