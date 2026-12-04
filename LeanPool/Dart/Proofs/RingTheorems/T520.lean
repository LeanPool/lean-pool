/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P85.Def
public import LeanPool.Dart.Proofs.RingProperties.P170.Def
public import Mathlib.LinearAlgebra.Finsupp.Span

/-! # Database of Ring Theory logic entry 000520 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000520`: *"ring is linearly compact on the right `===>` ring is finite uniform
dimension on the right."*

Both `P170` and `P85` are plain (non-symmetric) `RingProperty`s carrying DART side code 3
("on the right"), which this repo's left-handed convention mirrors to `.left` on both
sides — so the statement is `P170.left R → P85.left R`, with `R` viewed as a left module over
itself throughout.  Both predicates are
spelled out in their `Def.lean`s, and the proof below works directly from those definitions.

**Proof.** Suppose `R` is linearly compact but `f : ℕ → Submodule R R` is a family of nonzero
left ideals whose sum is direct (`iSupIndep f`).  Choose `0 ≠ aₙ ∈ f n` and consider the system
of congruences indexed by `n : ℕ`

  `x ≡ aₙ  (mod ⨆ k ≠ n, f k)`.

It is finitely solvable: for a finite set `s` of indices, `x = ∑ n ∈ s, aₙ` works, since
`x - aₙ = ∑ m ∈ s.erase n, aₘ` and every `m ≠ n` contributes to `⨆ k ≠ n, f k`.  Linear
compactness therefore provides a single `x` solving all of them at once.

Now `x = (x - a₀) + a₀ ∈ ⨆ k, f k`, so `x` already lies in `⨆ k ∈ s₀, f k` for some *finite*
`s₀` (`Submodule.mem_iSup_iff_exists_finset`).  Pick any `n ∉ s₀`.  Then both `x` and `x - aₙ`
lie in `⨆ k ≠ n, f k`, hence so does `aₙ`; but `aₙ ∈ f n`, and independence makes those two
submodules disjoint, so `aₙ = 0` — contradicting the choice of `aₙ`. -/
@[dart_ring_theorem]
theorem T520 : P170.left R → P85.left R := by
  dsimp [P170, P85]
  intro hlc
  rintro ⟨f, hne, hind⟩
  -- pick a nonzero element in each `f n`
  choose a ha hane using fun n : ℕ ↦ (Submodule.ne_bot_iff (f n)).mp (hne n)
  -- the system of congruences `x ≡ a n (mod ⨆ k ≠ n, f k)`, indexed by `ULift ℕ : Type u`
  set I : ULift.{u} ℕ → Ideal R := fun i ↦ ⨆ k, ⨆ (_ : k ≠ i.down), f k with hI
  have hmem : ∀ (n k : ℕ), k ≠ n → f k ≤ I ⟨n⟩ := fun n k hk ↦
    le_iSup₂ (f := fun k (_ : k ≠ n) ↦ f k) k hk
  -- finite solvability
  have hfin : ∀ s : Finset (ULift.{u} ℕ), ∃ x, ∀ i ∈ s, x - a i.down ∈ I i := by
    intro s
    refine ⟨∑ j ∈ s, a j.down, fun i hi ↦ ?_⟩
    have : (∑ j ∈ s, a j.down) - a i.down = ∑ j ∈ s.erase i, a j.down := by
      exact (Finset.sum_erase_eq_sub hi).symm
    rw [this]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    have hji : j.down ≠ i.down := fun h ↦ (Finset.ne_of_mem_erase hj) (ULift.ext h)
    exact hmem i.down j.down hji (ha j.down)
  obtain ⟨x, hx⟩ := hlc (ULift.{u} ℕ) I (fun i ↦ a i.down) hfin
  -- `x` lies in the (directed) sum of the `f k`, hence in a finite sub-sum
  have hxsum : x ∈ ⨆ k, f k := by
    have h0 : x - a 0 ∈ I ⟨0⟩ := hx ⟨0⟩
    have h1 : I ⟨0⟩ ≤ ⨆ k, f k := iSup₂_le fun k _ ↦ le_iSup f k
    have := add_mem (h1 h0) (le_iSup f 0 (ha 0))
    simpa using this
  obtain ⟨s₀, hs₀⟩ := Submodule.mem_iSup_iff_exists_finset.mp hxsum
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset s₀
  have hxn : x ∈ I ⟨n⟩ := by
    refine (iSup₂_le fun k hk ↦ hmem n k fun h ↦ hn (h ▸ hk) : (⨆ k ∈ s₀, f k) ≤ I ⟨n⟩) hs₀
  have han : a n ∈ I ⟨n⟩ := by
    have := sub_mem hxn (hx ⟨n⟩)
    simpa using this
  exact hane n ((Submodule.disjoint_def.mp (hind n)) (a n) (ha n) han)

end DartLean
