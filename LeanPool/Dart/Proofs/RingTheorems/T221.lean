/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P66.Def
public import LeanPool.Dart.RingProperties.P67.Def
public import LeanPool.Dart.Proofs.RingProperties.P88.Def

/-! # Database of Ring Theory logic entry 000221 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000221`: a ring is a principal ideal ring iff it satisfies ACC on principal
ideals and is Bezout.

(Stated, per this repo's convention, for the left-handed reading of each property: `Ideal R`
is `Submodule R R`, i.e. left ideals.)

The forward direction is immediate: every ideal principal makes every ideal finitely
generated, hence the ring is Noetherian and the principal ideals inherit `WellFoundedGT`.

The backward direction is the classical Bezout + ACCP ⟹ PIR argument: given an ideal `I`,
pick a principal ideal `⟨a⟩ ≤ I` maximal among principal subideals of `I` (possible by ACC on
principal ideals, the set being nonempty since `⊥` is principal). If `⟨a⟩ ≠ I`, pick
`x ∈ I \ ⟨a⟩`; then `⟨a⟩ ⊔ span {x}` is finitely generated, hence principal by Bezout, and it
sits strictly between `⟨a⟩` and `I` — contradicting maximality. -/
@[dart_ring_theorem]
theorem T221 : P66.left R ↔ P88.left R ∧ P67.left R := by
  dsimp [P66, P67, P88, RingProperty.left]
  constructor
  · intro h
    have hfg : ∀ I : Ideal R, I.FG := by
      intro I
      obtain ⟨a, ha⟩ := h.principal I
      exact ha ▸ ⟨{a}, by simp⟩
    have : IsNoetherian R R := isNoetherian_def.mpr hfg
    have : WellFoundedGT (Ideal R) := isNoetherian_iff.mp this
    exact ⟨inferInstance, ⟨fun I _ => h.principal I⟩⟩
  · rintro ⟨hacc, hbez⟩
    refine ⟨fun I => ?_⟩
    -- The principal ideals contained in `I`.
    set S : Set {J : Ideal R // J.IsPrincipal} := {J | J.val ≤ I} with hS
    have hne : S.Nonempty := ⟨⟨⊥, ⟨0, by simp⟩⟩, show (⊥ : Ideal R) ≤ I from bot_le⟩
    obtain ⟨m, hmS, hmax⟩ :=
      (wellFounded_gt (α := {J : Ideal R // J.IsPrincipal})).has_min S hne
    have hmI : m.val ≤ I := hmS
    have hEq : m.val = I := by
      by_contra hne'
      obtain ⟨x, hxI, hxm⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hmI hne')
      set J : Ideal R := m.val ⊔ Ideal.span {x} with hJ
      have hJfg : J.FG := by
        obtain ⟨a, ha⟩ := m.property
        exact Submodule.FG.sup (ha ▸ ⟨{a}, by simp⟩) ⟨{x}, by simp⟩
      have hJprin : J.IsPrincipal := hbez.isPrincipal_of_FG J hJfg
      have hJI : J ≤ I := sup_le hmI (Ideal.span_le.mpr (by simpa using hxI))
      have hlt : m.val < J := by
        refine lt_of_le_of_ne le_sup_left fun hcontra => hxm ?_
        have : x ∈ J :=
          (le_sup_right : Ideal.span {x} ≤ J) (Ideal.mem_span_singleton_self x)
        rwa [← hcontra] at this
      exact hmax ⟨J, hJprin⟩ hJI hlt
    exact hEq ▸ m.property

end DartLean
