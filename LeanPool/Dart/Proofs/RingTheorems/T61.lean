/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P72.Def
public import LeanPool.Dart.Proofs.RingProperties.P73.Def

/-! # Database of Ring Theory logic entry 000061 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000061`: "ring is Rickart on the right ===> ring is nonsingular on the right".

Both properties are plain `RingProperty`s and are read on the left, per this repo's convention.
Unfolded, the hypothesis says every left annihilator `ann(x) = {r | r * x = 0}` is a direct
summand of `R`, and the conclusion says the left singular ideal vanishes, i.e. `ann(x)` essential
forces `x = 0`.

The argument: pick a complement `p` of `ann(x)`. Since `ann(x) ⊓ p = ⊥` and `ann(x)` is
essential, `p = ⊥`; codisjointness then gives `ann(x) = ⊤`, so `1 * x = 0`, i.e. `x = 0`. -/
@[dart_ring_theorem]
theorem T61 : P72.left R → P73.left R := by
  dsimp [P72, P73, RingProperty.left]
  intro h x hx
  obtain ⟨p, hp⟩ := h x
  have hker : LinearMap.ker (LinearMap.mulRight R x) = leftAnnihilator {x} := by
    ext y
    simp
  rw [hker] at hp
  -- Essentiality of `ann x` plus disjointness from `p` forces `p = ⊥`.
  have hpbot : p = ⊥ := by
    by_contra hne
    exact hx p hne (by simpa [disjoint_iff] using hp.disjoint)
  -- Hence `ann x` is codisjoint with `⊥`, i.e. all of `R`, so `1 * x = 0`.
  have htop : leftAnnihilator {x} = ⊤ := by
    have hcod := hp.codisjoint
    rw [hpbot] at hcod
    simpa [codisjoint_iff] using hcod
  have h1 : (1 : R) ∈ leftAnnihilator {x} := htop ▸ trivial
  simpa using h1

end DartLean
