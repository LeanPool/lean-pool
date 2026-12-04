/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P85.Def
public import LeanPool.Dart.Proofs.RingProperties.P99.Def

/-! # Database of Ring Theory logic entry 000115 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000115`: "ring is finite uniform dimension on the right ===> ring is finitely
generated socle on the right".

Both `P85` and `P99` are plain `RingProperty`s formalized on the left, so the statement is
`P85.left R → P99.left R`; the right-handed instance follows by instantiating at `Rᵐᵒᵖ`.

Proof sketch. The socle is by definition the supremum of the simple (= atomic) submodules of
`R`, so `sSup {a ≤ socle R | IsAtom a} = socle R`. The lattice `Submodule R R` is compactly
generated, so `exists_sSupIndep_of_sSup_atoms` extracts an *independent* set `s` of atoms with
`sSup s = socle R`. Finite uniform dimension says there is no `ℕ`-indexed independent family of
nonzero submodules, and atoms are nonzero, so `s` must be finite (otherwise compose an injection
`ℕ ↪ s` with the independent family `((↑) : s → Submodule R R)`). Finally each atom is cyclic
(the span of any nonzero element of it is a nonzero submodule below it, hence equal to it), so
`socle R = ⨆ p : s, ↑p` is a finite supremum of finitely generated submodules. -/
@[dart_ring_theorem]
theorem T115 : P85.left R → P99.left R := by
  dsimp [P85, P99]
  intro h
  -- Every simple submodule is an atom below the socle, so the socle is the sup of the atoms
  -- below it.
  have hsub : {p : Ideal R | IsSimpleModule R p} ⊆ {a : Ideal R | a ≤ Ring.socle R ∧ IsAtom a} := by
    intro p hp
    exact ⟨TauCeti.le_socle hp, isSimpleModule_iff_isAtom.mp hp⟩
  have hsup : sSup {a : Ideal R | a ≤ Ring.socle R ∧ IsAtom a} = Ring.socle R := by
    refine le_antisymm (sSup_le fun a ha => ha.1) ?_
    exact TauCeti.socle_le fun p hp => le_sSup (hsub hp)
  obtain ⟨s, hind, hsSup, hatoms⟩ :=
    exists_sSupIndep_of_sSup_atoms (α := Ideal R) (Ring.socle R) hsup
  -- `s` is finite: an infinite independent family of nonzero submodules is exactly what finite
  -- uniform dimension forbids.
  have hfin : s.Finite := by
    by_contra hinf
    rw [Set.not_finite] at hinf
    refine h ⟨fun n => ((hinf.natEmbedding s) n : Ideal R), fun n hn => ?_, ?_⟩
    · exact (hatoms ((hinf.natEmbedding s) n).property).1 hn
    · exact ((sSupIndep_iff s).mp hind).comp (hinf.natEmbedding s).injective
  -- Every atom is cyclic, hence finitely generated.
  have hfg : ∀ p : Ideal R, p ∈ s → p.FG := by
    intro p hp
    have hatom : IsAtom p := hatoms hp
    obtain ⟨x, hxp, hx0⟩ := Submodule.ne_bot_iff p |>.mp hatom.1
    have hle : Submodule.span R {x} ≤ p := by
      rw [Submodule.span_le, Set.singleton_subset_iff]; exact hxp
    have hne : Submodule.span R ({x} : Set R) ≠ ⊥ := by
      simpa [Submodule.span_singleton_eq_bot] using hx0
    have : Submodule.span R ({x} : Set R) = p := (hatom.le_iff.mp hle).resolve_left hne
    exact this ▸ Submodule.fg_span_singleton x
  change (Ring.socle R).FG
  rw [← hsSup, sSup_eq_iSup']
  have := hfin.to_subtype
  exact Submodule.fg_iSup _ fun p => hfg p.val p.property

end DartLean
