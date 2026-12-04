/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.ChainConditions.BassTheoremP
public import LeanPool.Dart.Proofs.Injectivity.PInjective
public import LeanPool.Dart.Proofs.RingProperties.P89.Def

/-! # Chain conditions on annihilators

DART's `PROP_000089` ("ACC annihilator") is stated in this repo as a condition on `ℕ`-indexed
ascending chains of *left* annihilators, each presented as a bare `Set R`
(`DartLean/Slop/RingProperties/P89/Def.lean`).  Almost every consumer instead wants the chain
condition in its well-foundedness form — that is the shape
`DartLean.isNilpotent_of_wellFoundedGT_leftAnnihilator` (Mewborn–Winton) takes, and it is the
form that yields *full* stabilisation `∀ m ≥ n, a n = a m` rather than the single step
`f (n + 1) ⊆ f n` that `P89` literally provides.  This file bridges the two, and then draws the
first real consequence:

**ACC on left annihilators + left P-injectivity ⟹ DCC on principal right ideals**
(`isDCCPrincipalRight_of_pInjective`),

which is the left-handed mirror of the second step of Rutter's theorem as presented in
Nicholson–Yousif, *Quasi-Frobenius Rings* (CUP 2003), Proposition 5.15, p. 100: *"`R` has DCC on
left annihilators and so has DCC on principal left ideals by Lemma 5.1."*
-/

@[expose] public section

namespace DartLean

universe u



/-! ### An order-theoretic bridge

`P89` promises only that some *single* step of an ascending chain fails to be strict.  For a
partial order that is already enough to force co-well-foundedness: a strictly increasing sequence
would be a monotone chain with no such step. -/

/-- If every monotone `ℕ`-chain in a preorder has *some* index where it fails to increase, the
preorder is co-well-founded.  (Mathlib's `wellFoundedGT_iff_monotone_chain_condition` asks for the
much stronger "eventually constant" conclusion, which is what makes this direction useful.) -/
theorem wellFoundedGT_of_forall_exists_succ_le {α : Type*} [Preorder α]
    (h : ∀ a : ℕ →o α, ∃ n, a (n + 1) ≤ a n) : WellFoundedGT α := by
  rw [WellFoundedGT, RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun f => ?_⟩
  have hlt : ∀ m n : ℕ, n < m → (f n : α) < f m := fun m n hnm => f.map_rel_iff.mpr hnm
  obtain ⟨n, hn⟩ := h ⟨fun n => f n, fun i j hij =>
    (lt_or_eq_of_le hij).elim (fun hlt' => (hlt j i hlt').le) (fun heq => heq ▸ le_rfl)⟩
  exact absurd hn (hlt (n + 1) n (Nat.lt_succ_self n)).not_ge

/-! ### `P89` as a well-foundedness statement -/

variable {R : Type u} [Ring R]

/-- The sub-poset of `Ideal R` consisting of the left annihilators `l(X)`, `X ⊆ R`.  This is the
index type `isNilpotent_of_wellFoundedGT_leftAnnihilator` (Mewborn–Winton) is stated over. -/
abbrev LeftAnnihilatorPoset (R : Type u) [Ring R] : Type u :=
  {J : Ideal R // ∃ X : Set R, J = leftAnnihilator X}

/-- **`P89.left R` is exactly the ascending chain condition on left annihilators.**  The forward
direction is the non-trivial one: `P89` only produces a single non-strict step, and
`wellFoundedGT_of_forall_exists_succ_le` upgrades that to co-well-foundedness. -/
theorem wellFoundedGT_leftAnnihilatorPoset (h : P89.left R) :
    WellFoundedGT (LeftAnnihilatorPoset R) := by
  refine wellFoundedGT_of_forall_exists_succ_le fun a => ?_
  obtain ⟨n, hn⟩ := h (fun n => ((a n : Ideal R) : Set R))
    (fun n => by obtain ⟨X, hX⟩ := (a n).property; exact ⟨X, by rw [hX]; rfl⟩)
    (fun n => by exact_mod_cast a.monotone (Nat.le_succ n))
  exact ⟨n, Subtype.coe_le_coe.mp (SetLike.coe_subset_coe.mp hn)⟩

/-- The converse of `wellFoundedGT_leftAnnihilatorPoset`: ACC on left annihilators gives back
`P89`. -/
theorem P89_left_of_wellFoundedGT (h : WellFoundedGT (LeftAnnihilatorPoset R)) : P89.left R := by
  intro f hann hmono
  choose X hX using hann
  have := h
  let a : ℕ →o LeftAnnihilatorPoset R :=
    ⟨fun n => ⟨leftAnnihilator (X n), X n, rfl⟩, monotone_nat_of_le_succ fun n x hx y hy => by
      have : x ∈ f n := by rw [hX n]; exact hx
      have hx' : x ∈ f (n + 1) := hmono n this
      rw [hX (n + 1)] at hx'
      exact hx' y hy⟩
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition a
  refine ⟨n, fun x hx => ?_⟩
  have hxs : x ∈ leftAnnihilator (X (n + 1)) := by rw [hX (n + 1)] at hx; exact hx
  have hstep : leftAnnihilator (X n) = leftAnnihilator (X (n + 1)) :=
    congrArg Subtype.val (hn (n + 1) (Nat.le_succ n))
  have hxn : x ∈ leftAnnihilator (X n) := by rw [hstep]; exact hxs
  rw [hX n]
  exact hxn

/-! ### Rutter's step: DCC on principal right ideals -/

/-- Left annihilators only grow along a descending chain of principal right ideals. -/
theorem leftAnnihilator_mono_of_mul_chain {b : ℕ → R} (hb : ∀ n, ∃ r : R, b (n + 1) = b n * r)
    {n m : ℕ} (hnm : n ≤ m) : leftAnnihilator {b n} ≤ leftAnnihilator {b m} := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    obtain ⟨r, hr⟩ := hb k
    exact ih.trans (hr ▸ leftAnnihilator_singleton_le_mul_right (b k) r)

/-- **ACC on left annihilators + left P-injectivity ⟹ DCC on principal right ideals.**

Nicholson–Yousif, *Quasi-Frobenius Rings*, Proposition 5.15, p. 100, second step, mirrored to the
left-handed convention.  Left P-injectivity says `r(l(a)) = aR` (`P95_iff`), so every principal
right ideal `aR` is a *right annihilator*; the annihilator Galois connection then turns the ACC on
left annihilators into the DCC on those, hence on principal right ideals.

Concretely: along a chain `b₀R ⊇ b₁R ⊇ ⋯` the left annihilators `l(bₙ)` ascend, so they are
eventually constant; `l(bₘ) ⊆ l(bₙ)` then feeds `P95_iff` and returns `bₙ ∈ bₘR`. -/
theorem isDCCPrincipalRight_of_pInjective (hacc : P89.left R) (hpi : P95.left R) :
    IsDCCPrincipalRight R := by
  have hwf := wellFoundedGT_leftAnnihilatorPoset hacc
  intro b hb
  let a : ℕ →o LeftAnnihilatorPoset R :=
    ⟨fun n => ⟨leftAnnihilator {b n}, {b n}, rfl⟩,
      fun _ _ hij => leftAnnihilator_mono_of_mul_chain hb hij⟩
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition a
  refine ⟨n, fun m hm => ?_⟩
  have heq : leftAnnihilator {b n} = leftAnnihilator {b m} := congrArg Subtype.val (hn m hm)
  exact (P95_iff R).mp hpi (b m) (b n) fun x hx =>
    mem_leftAnnihilator_singleton.mp (heq ▸ mem_leftAnnihilator_singleton.mpr hx)

end DartLean
