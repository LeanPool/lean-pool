/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P63.Def
public import LeanPool.Dart.Proofs.RingProperties.P170.Def

/-! # Database of Ring Theory logic entry 000519 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000519`: *"ring is Artinian on the right `===>` ring is linearly compact on the
right."*

Both terms are DART-right and the rule is uniformly one-sided, so per this repo's settled
left-handed convention we state the `.left` version (`IsArtinianRing` is Mathlib's
`IsArtinian R R`, i.e. DCC on *left* ideals, and `P170` is likewise spelled with `Ideal R`).  The
right-handed fact is this same theorem instantiated at `R := Sᵐᵒᵖ`.

**Real content** (the classical "Artinian modules are linearly compact"), proved here in full.
Proof idea: given a finitely solvable system of congruences `x ≡ c i [mod I i]`, let
`J s := ⨅ i ∈ s, I i` for `s : Finset ι`.  DCC gives an `s₀` with `J s₀` minimal in the range of
`J`.  Pick a solution `x` of the finite subsystem `s₀`.  For an arbitrary index `i`, the finite
subsystem `insert i s₀` has a solution `y`, and minimality forces
`J (insert i s₀) = J s₀`.  Since `x` and `y` both solve `s₀`, their difference lies in
`J s₀ = J (insert i s₀) ≤ I i`, so `x - c i = (x - y) + (y - c i) ∈ I i`.  Thus `x` solves the
whole system. -/
@[dart_ring_theorem]
theorem T519 : P63.left R → P170.left R := by
  dsimp [P63, P170]
  intro hArt ι I c hfin
  classical
  have hA : IsArtinian R R := isArtinianRing_iff.mp hArt
  set J : Finset ι → Ideal R := fun s => ⨅ i : {x // x ∈ s}, I i.val with hJdef
  have hmem : ∀ (s : Finset ι) (x : R), x ∈ J s ↔ ∀ i ∈ s, x ∈ I i := by
    intro s x
    rw [hJdef]
    simp only [Submodule.mem_iInf, Subtype.forall]
  obtain ⟨M', ⟨s₀, rfl⟩, hmin⟩ :=
    IsArtinian.set_has_minimal (R := R) (M := R) (Set.range J) ⟨J ∅, ⟨∅, rfl⟩⟩
  obtain ⟨x, hx⟩ := hfin s₀
  refine ⟨x, fun i => ?_⟩
  obtain ⟨y, hy⟩ := hfin (insert i s₀)
  have hle : J (insert i s₀) ≤ J s₀ := by
    intro z hz
    rw [hmem] at hz ⊢
    exact fun j hj => hz j (Finset.mem_insert_of_mem hj)
  have heq : J (insert i s₀) = J s₀ :=
    hle.eq_of_not_lt (hmin _ ⟨insert i s₀, rfl⟩)
  have hxy : x - y ∈ J s₀ := by
    rw [hmem]
    intro j hj
    have h1 := hx j hj
    have h2 := hy j (Finset.mem_insert_of_mem hj)
    have : x - y = (x - c j) - (y - c j) := by abel
    rw [this]
    exact Ideal.sub_mem _ h1 h2
  have hxyi : x - y ∈ I i := by
    rw [← heq, hmem] at hxy
    exact hxy i (Finset.mem_insert_self i s₀)
  have : x - c i = (x - y) + (y - c i) := by abel
  rw [this]
  exact Ideal.add_mem _ hxyi (hy i (Finset.mem_insert_self i s₀))

end DartLean
