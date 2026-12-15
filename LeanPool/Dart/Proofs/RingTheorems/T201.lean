/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Annihilators.Annihilator
public import LeanPool.Dart.Proofs.RingProperties.P91.Def
public import LeanPool.Dart.Proofs.RingProperties.P106.Def

/-! # Database of Ring Theory logic entry 000201 -/

@[expose] public section

namespace DartLean

universe u

namespace T201

variable {R : Type u} [Ring R]

/-- A right ideal of `R` (i.e. an `Rᵐᵒᵖ`-submodule of `R`) viewed as a *left* ideal of `Rᵐᵒᵖ`
(i.e. an `Rᵐᵒᵖ`-submodule of `Rᵐᵒᵖ`).  These are the same subsets of the same underlying additive
group, but the two `Submodule` types are literally different, and `P91.right` is stated about the
latter while `P106` is stated about the former. -/
def toOp (B : Submodule Rᵐᵒᵖ R) : Ideal Rᵐᵒᵖ where
  carrier := {X : Rᵐᵒᵖ | X.unop ∈ B}
  add_mem' hX hY := B.add_mem hX hY
  zero_mem' := B.zero_mem
  smul_mem' c _X hX := B.smul_mem c hX

theorem mem_toOp {B : Submodule Rᵐᵒᵖ R} {X : Rᵐᵒᵖ} : X ∈ toOp B ↔ X.unop ∈ B := Iff.rfl

/-- **Right dual `⟹` `r(l(B)) = B` for every right ideal `B`.**

`P91.right R` is `P91.left Rᵐᵒᵖ`, i.e. `l(r(L)) = L` for every left ideal `L` of `Rᵐᵒᵖ`; read
back in `R` (where multiplication is reversed and left ideals of `Rᵐᵒᵖ` are right ideals of `R`)
that says exactly `r(l(B)) = B` for every right ideal `B` of `R`. -/
theorem rl_eq (hr : P91.right R) (B : Submodule Rᵐᵒᵖ R) (x : R) :
    (∀ y ∈ leftAnnihilator (B : Set R), y * x = 0) ↔ x ∈ B := by
  refine ⟨fun hx => ?_, fun hx y hy => hy x hx⟩
  have h := hr (toOp B)
  have hmem : MulOpposite.op x ∈ toOp B := by
    rw [← SetLike.mem_coe, ← h]
    simp only [Set.mem_ofPred_eq]
    intro Y hY
    -- `hY` says `Y.unop` left-annihilates `B`, i.e. `Y.unop ∈ leftAnnihilator (B : Set R)`.
    have hYann : Y.unop ∈ leftAnnihilator (B : Set R) := fun z hz => by
      have := hY (MulOpposite.op z) hz
      simpa using congrArg MulOpposite.unop this
    have := hx Y.unop hYann
    simpa using congrArg MulOpposite.op this
  exact hmem

/-- The content of DART `LOG_000201`, one-sided: a ring that is dual **on both sides** satisfies
the (left) Ikeda–Nakayama condition `r(B ∩ C) = r(B) + r(C)` for left ideals `B`, `C`.

The `⊇` inclusion is free.  For `⊆`: put `L := r(B) + r(C)`, a *right* ideal.  Left duality (which
is `P91.left` verbatim) gives `l(L) = l(r(B)) ∩ l(r(C)) = B ∩ C`, and then right duality applied
to `L` gives `r(B ∩ C) = r(l(L)) = L`.  Both sides of "dual" are genuinely used — this is why
DART's rule carries the two-sided side code `1` on its hypothesis. -/
theorem core (hl : P91.left R) (hr : P91.right R) : P106.left R := by
  intro B C a
  refine ⟨fun ha => ?_, ?_⟩
  · -- `a ∈ r(B) + r(C)`, obtained from right duality applied to the right ideal `r(B) + r(C)`.
    have hmem : a ∈ rightAnnihilator (B : Set R) ⊔ rightAnnihilator (C : Set R) := by
      refine (rl_eq hr _ a).mp ?_
      intro y hy
      have hyB : y ∈ B := by
        rw [← SetLike.mem_coe, ← hl B]
        intro z hz
        exact hy z (SetLike.mem_coe.mpr (Submodule.mem_sup_left hz))
      have hyC : y ∈ C := by
        rw [← SetLike.mem_coe, ← hl C]
        intro z hz
        exact hy z (SetLike.mem_coe.mpr (Submodule.mem_sup_right hz))
      exact ha y (Submodule.mem_inf.mpr ⟨hyB, hyC⟩)
    obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp hmem
    exact ⟨b, c, hb, hc, hbc.symm⟩
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [Submodule.mem_inf] at hx
    rw [mul_add, hb x hx.1, hc x hx.2, add_zero]

end T201

variable {R : Type u} [Ring R]

/-- DART `LOG_000201`: *"ring is dual on the left and right `===>` ring is Ikeda-Nakayama on the
left and right."*

Both `PROP_000091` (dual) and `PROP_000106` (Ikeda–Nakayama) carry side code `1` — DART's
two-sided **conjunction** of the left and right readings — and both are recorded
`symmetric: false`, so each appears as `P.left R ∧ P.right R` (same shape as
`DartLean/Slop/RingTheorems/T198`).

The two-sidedness of the hypothesis is essential and not an artifact: as `T201.core` shows, the
proof of the *left* IN condition consumes left duality (to compute `l(r(B) + r(C)) = B ∩ C`)
*and* right duality (to recover `r(B) + r(C)` as `r(l(-))` of itself).  A one-sided hypothesis
would not suffice.  The right half of the conclusion is the left half instantiated at `Rᵐᵒᵖ`,
whose two duality hypotheses are `P91.right R` and `P91.left Rᵐᵒᵖᵐᵒᵖ` (transported from
`P91.left R` along `RingProperty.left_iff_right_op`). -/
@[dart_ring_theorem]
theorem T201 : (P91.left R ∧ P91.right R) → (P106.left R ∧ P106.right R) := by
  rintro ⟨hl, hr⟩
  exact ⟨T201.core hl hr,
    T201.core (R := Rᵐᵒᵖ) hr (RingProperty.right_op_of_left R hl)⟩

end DartLean
