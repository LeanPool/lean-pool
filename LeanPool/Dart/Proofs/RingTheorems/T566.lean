/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P98.Def
public import LeanPool.Dart.Proofs.RingProperties.P100.Def
public import LeanPool.Dart.Proofs.RingProperties.P105.Def

/-! # Database of Ring Theory logic entry 000566 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000566`: "ring is nonzero socle on the right AND ring is NOT simple socle on the
right ===> ring is NOT uniform on the right".

All three properties (`P100` nonzero socle, `P98` simple socle, `P105` uniform) are plain
`RingProperty`s carrying DART side code 3 ("on the right"), which this repo's settled left-handed
convention mirrors uniformly to `.left`.

Proof (contrapositive): assume `R` uniform with `Soc(R) ≠ 0`. A nonzero socle means the defining
family `{p | IsSimpleModule R p}` is nonempty (an empty supremum is `⊥`), so fix a simple ideal
`p`. For any other simple `q`, uniformity gives `q ⊓ p ≠ ⊥`, and `q` is an atom, so `q ⊓ p = q`,
i.e. `q ≤ p`. Hence `p` is an upper bound of the whole family and `Soc(R) = p` is simple. -/
@[dart_ring_theorem]
theorem T566 : P100.left R ∧ ¬ P98.left R → ¬ P105.left R := by
  dsimp [P100, P98, P105]
  rintro ⟨hne, hnsimple⟩ ⟨_hnt, huni⟩
  -- a nonzero socle forces at least one simple ideal to exist
  have hex : ∃ p : Ideal R, IsSimpleModule R p := by
    by_contra hc
    exact hne (by
      rw [Ring.socle_def, show {p : Ideal R | IsSimpleModule R p} = ∅ from
        Set.eq_empty_of_forall_notMem fun p hp => (not_exists.mp hc) p hp, sSup_empty])
  obtain ⟨p, hp⟩ := hex
  have hpatom : IsAtom p := isSimpleModule_iff_isAtom.mp hp
  -- every simple ideal is `≤ p`, by uniformity plus atomicity
  have hle : Ring.socle R ≤ p := by
    refine TauCeti.socle_le fun q hq => ?_
    have hqatom : IsAtom q := isSimpleModule_iff_isAtom.mp hq
    by_contra hqp
    have hlt : q ⊓ p < q := lt_of_le_of_ne inf_le_left fun h => hqp (h ▸ inf_le_right)
    exact huni q p hqatom.1 hpatom.1 (hqatom.2 _ hlt)
  have hsoc : Ring.socle R = p := le_antisymm hle (TauCeti.le_socle hp)
  exact hnsimple (show IsSimpleModule R (Ring.socle R) from hsoc ▸ hp)

end DartLean
