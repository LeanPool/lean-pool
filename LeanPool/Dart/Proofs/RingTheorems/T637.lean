/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P9.Def
public import LeanPool.Dart.Proofs.RingProperties.P100.Def
public import LeanPool.Dart.Proofs.RingProperties.P101.Def
public import LeanPool.Dart.Proofs.Socle.ModuleSocle

/-! # `T637` — a prime ring with nonzero socle has essential socle

DART `LOG_000637`: *"ring is prime AND ring is nonzero socle on the right ===> ring is essential
socle on the right"* (`CITE_000742`: T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed.,
GTM 131, Springer (2001), §12, example (6) after (12.2), p. 193: in a prime ring with nonzero
socle, every minimal one-sided ideal lies in every nonzero ideal).  The rule is `symmetric: false`;
the left-handed row is `T637_left`, from which `T637` follows for `Rᵐᵒᵖ` (`P9` is symmetric).

Proof: the left socle `S` is a two-sided ideal (`socle_isTwoSided`).  Given a nonzero left ideal
`K`, pick `0 ≠ s ∈ S`, `0 ≠ k ∈ K`.  Primeness gives `r` with `s r k ≠ 0`, and
`s r k ∈ S ∩ K` (`S` is closed under right multiplication, `K` under left multiplication).
-/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- **Side `2`** mirror of `LOG_000637`: a prime ring with nonzero left socle has essential left
socle. -/
theorem T637_left : P9 R ∧ P100.left R → P101.left R := by
  rintro ⟨hprime, hsoc⟩ K hK
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsoc
  obtain ⟨k, hk, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have hex : ∃ r : R, s * r * k ≠ 0 := by
    by_contra h
    push Not at h
    rcases hprime s k h with h' | h'
    · exact hs0 h'
    · exact hk0 h'
  obtain ⟨r, hr⟩ := hex
  have h1 : s * r * k ∈ Ring.socle R := Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hs)
  have h2 : s * r * k ∈ K := K.smul_mem (s * r) hk
  intro hbot
  have : s * r * k ∈ Ring.socle R ⊓ K := ⟨h1, h2⟩
  rw [hbot] at this
  exact hr ((Submodule.mem_bot R).mp this)

/-- DART `LOG_000637` (side codes `0 ∧ 3 ⟹ 3`): a prime ring with nonzero right socle has
essential right socle. -/
@[dart_ring_theorem]
theorem T637 : P9 R ∧ P100.right R → P101.right R := by
  rintro ⟨hprime, hsoc⟩
  exact T637_left (R := Rᵐᵒᵖ) ⟨P9.symmetric hprime, hsoc⟩

end DartLean
