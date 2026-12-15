/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P103.Def
public import LeanPool.Dart.Proofs.RingProperties.P85.Def
public import Mathlib.LinearAlgebra.Finsupp.Span

/-! # Database of Ring Theory logic entry 000278 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000278` (`app = "ring"`, `active = true`, `variety = 0`):
*"ring is finitely cogenerated on the right `===>` ring is finite uniform dimension on the
right"*.

Both `PROP_000103` (finitely cogenerated) and `PROP_000085` (finite uniform dimension) are
recorded `symmetric: false` with side code `3` ("on the right"), so both occurrences are spelled
`.left` per this repo's left-handed convention: the rule is stated uniformly on one side,
so mirroring both occurrences at once is exactly DART's statement read in a mirror.

Unfolded, the claim is: if every family of left ideals of `R` with zero intersection has a finite
subfamily with zero intersection, then there is no `ℕ`-indexed independent family of nonzero left
ideals.

The proof is the classical one, run on the *descending chain of tails* of a hypothetical
independent family `f : ℕ → Submodule R R`:

* `M k := ⨆ j ≥ k, f j`.
* `⨅ k, M k = ⊥`: an element `x` of every `M k` lies in `M 0 = ⨆ j, f j`, hence
  (`Submodule.mem_iSup_iff_exists_finset`) in `⨆ j ∈ F, f j` for some finite `F`; taking
  `k = max F + 1`, `x` also lies in `M k`, and these two are disjoint by
  `iSupIndep.disjoint_biSup_biSup` (the submodule lattice is modular and compactly generated),
  so `x = 0`.
* No finite subfamily works: for a finite `s` of indices, with `m := max s` we get
  `f m ≤ ⨅ k ∈ s, M k`, and `f m ≠ ⊥`.

The index type is `ULift.{u} ℕ` because `P103` quantifies its index type over `Type u`, the
universe of `R`. -/
@[dart_ring_theorem]
theorem T278 : P103.left R → P85.left R := by
  dsimp only [P103, P85, RingProperty.left]
  intro hfc
  rintro ⟨f, hne, hind⟩
  classical
  set M : ULift.{u} ℕ → Ideal R := fun k => ⨆ j ∈ {j : ℕ | k.down ≤ j}, f j with hMdef
  have hinf : (⨅ k, M k) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_iInf] at hx
    have hx0 : x ∈ ⨆ j, f j := by
      refine (iSup₂_le fun j (_ : j ∈ {j : ℕ | (0 : ℕ) ≤ j}) => le_iSup f j) (hx ⟨0⟩)
    obtain ⟨F, hF⟩ := Submodule.mem_iSup_iff_exists_finset.mp hx0
    have hF' : x ∈ ⨆ j ∈ (F : Set ℕ), f j := by simpa using hF
    have hxk := hx ⟨F.sup id + 1⟩
    have hsets : Disjoint (F : Set ℕ) {j : ℕ | F.sup id + 1 ≤ j} := by
      rw [Set.disjoint_left]
      intro j hj hj'
      have : j ≤ F.sup id := Finset.le_sup (f := id) (by simpa using hj)
      simp only [Set.mem_ofPred_eq] at hj'
      omega
    have hdisj := hind.disjoint_biSup_biSup hsets
    have : x ∈ (⊥ : Submodule R R) := hdisj.le_bot ⟨hF', hxk⟩
    simpa using this
  obtain ⟨s, hs⟩ := hfc (ULift.{u} ℕ) M hinf
  set m : ℕ := s.sup (fun k => k.down) with hm
  have hle : f m ≤ ⨅ k ∈ s, M k := by
    refine le_iInf₂ fun k hk => ?_
    exact le_biSup (fun j => f j) (show m ∈ {j : ℕ | k.down ≤ j} from
      Finset.le_sup (f := fun k : ULift.{u} ℕ => k.down) hk)
  exact hne m (le_bot_iff.mp (hs ▸ hle))

end DartLean
