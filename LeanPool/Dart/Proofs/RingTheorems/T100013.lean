/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P2.Def
public import LeanPool.Dart.RingProperties.P3.Def
public import LeanPool.Dart.RingProperties.P84.Def
public import LeanPool.Dart.Proofs.RingProperties.P96.Def

/-! # `T100013` — simple ∧ quasi-duo ↔ division ring

**Citation.** T. Y. Lam and A. S. Dugas, *Quasi-duo rings and stable range descent*, J. Pure
Appl. Algebra **195** (2005), 243–259 — Proposition **(4.1)** (attributed there to H.-P. Yu),
*a right primitive ring is right quasi-duo iff it is a division ring*, and **Remark
    (4.2)(1)**,
which draws exactly the conclusion recorded here: "*since simple rings are primitive, (4.1)
applies to show that (left or right) quasi-duo simple rings are division rings*" (preprint p.
7; §4).
DaRT already
holds this publication as `PUB_000275`, so `CITE.yaml` points at it and no local `PUB.yaml` is
needed. Note that (4.1) is itself stated as an **iff**, which is how the row below is
    recorded.
Remark (4.2)(2) of the same paper notes that for the *duo* hypothesis — T100013's literal
    proposal —
the statement is much older: V. R. Chandran, *On duo rings, VI*, Pure and Applied Math.
    Sci. **3**
(1976), 88–92, Lemma 3.1.

**Strengthened relative to T100013's proposal, three times over.** T100013 proposes
`PROP_000084 ∧ PROP_000003 ⟹ PROP_000002` (duo ∧ simple ⟹ division ring). The row recorded in
`LOG.yaml` instead uses `PROP_000096` (**quasi-duo**: only *maximal* one-sided ideals need be
two-sided), takes it on side `4` ("on the left or right", the shape of the existing
`LOG_000469`), and is recorded as an equivalence (`variety: 1`).

* `PROP_000084 ⟹ PROP_000096` is DaRT's own `LOG_000111`, so the quasi-duo row plus
    `LOG_000111`
  and the standard side axiom `has(3,Y) ⟹ has(4,Y)` derives T100013's duo row from
    either recorded
  side. The converse fails, in DaRT's own table: the upper triangular matrix rings
  `RING_000013`, `RING_000014`, `RING_000016`, `RING_000019`, `RING_000020`, … are recorded
  quasi-duo and **not** duo on both sides.
* Side `4` is reachable from either one-sided fact by the standard side axioms
  (`has(2,Y) ⟹ has(4,Y)` and `has(3,Y) ⟹ has(4,Y)`), so one row covers both handednesses.
* `variety: 1` is **sound here**, which is the non-obvious part; see below.

`T100013_duo` below records T100013's literal duo statement (also as an equivalence),
    so nothing
    in
the entry is lost.

**Why `variety: 1`, even though DaRT can already derive the converse.** A division ring is
simple and is quasi-duo on both sides, so the reverse implication is true, and
`logic_to_rulelist(concs, hyps)` would derive from `has(0,2)` exactly the two atoms `has(0,3)`
and `has(4,96)` — both of them true, which is the only thing that can make `variety: 1`
    unsound
(the `T100037` trap is a hypothesis that does *not* follow from the conclusion, e.g.
"has Left socle `X`" proving "ring is commutative"). The generated contrapositives are
`lacks(0,3) ⟹ lacks(0,2)` and `lacks(4,96) ⟹ lacks(0,2)`, both true as well. Redundancy is not
a reason to record less than is true: closing `{ring_deduced("has",0,2)}` against the current
base does already yield `has(0,3)`, `has(2,96)`, `has(3,96)`, `has(4,96)` among its 294
    facts, so
the reverse direction fills no cell **today** — but it is the same situation as
    `LOG_000549`/`550`
in `T100039`, where the free converse is recorded because it is free.

**Proof of the substantive direction.** `R` simple is in particular nontrivial, so it has a
maximal left ideal `m` (`Ideal.exists_maximal`). Quasi-duo makes `m` two-sided, and a
    two-sided
ideal of a simple ring is `⊥` or contains `1`; the latter would give `m = ⊤`, contradicting
maximality. So `⊥` is a maximal left ideal, i.e. the only left ideals are `⊥` and `⊤`.
    Then for
`x ≠ 0` the left ideal `R · x` is `⊤`, giving `y` with `y * x = 1`; applying the same to `y`
(which is nonzero) gives `z * y = 1`, whence `z = x` and `x` is a unit. This is Lam–Dugas
    (4.1)
with the faithful simple module taken to be `R/m` itself. The reverse direction is
    bookkeeping:
in a division ring every nonzero left ideal is `⊤`, so every left ideal — a fortiori every
maximal one — is two-sided, and `DivisionRing.isSimpleRing` gives simplicity.
-/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]



/-- A ring whose zero left ideal is maximal — equivalently, whose only left ideals are `⊥` and
`⊤` — is a division ring. The half of `T100013` that has nothing to do with duo-ness. -/
theorem isDivisionRing_of_bot_isMaximal [Nontrivial R] (hm : (⊥ : Ideal R).IsMaximal) :
    IsDivisionRing R := by
  have key : ∀ x : R, x ≠ 0 → ∃ y : R, y * x = 1 := by
    intro x hx
    have hspan : Ideal.span ({x} : Set R) = ⊤ := by
      refine hm.out.2 _ (lt_of_le_of_ne bot_le fun h => ?_)
      exact hx (by simpa using (Ideal.span_eq_bot.mp h.symm) x rfl)
    have h1 : (1 : R) ∈ Ideal.span ({x} : Set R) := hspan ▸ Submodule.mem_top
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp h1
    exact ⟨y, by simpa using hy⟩
  refine ⟨inferInstance, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := key x hx
  have hy0 : y ≠ 0 := left_ne_zero_of_mul (hy.symm ▸ one_ne_zero)
  obtain ⟨z, hz⟩ := key y hy0
  exact ⟨⟨x, y, left_inv_eq_right_inv hz hy ▸ hz, hy⟩, rfl⟩

/-- The substantive, left-handed half of `T100013`: *simple ∧ quasi-duo on the left ⟹
    division
ring*. -/
theorem T100013_left (hq : P96.left R) (hs : P3 R) : P2 R := by
  dsimp [P96, P3, RingProperty.left] at hq
  have : IsSimpleRing R := hs
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  have : m.IsTwoSided := ⟨fun b hx => hq m hm _ hx b⟩
  have hmbot : m = ⊥ := by
    by_contra hne
    have hne' : m.toTwoSided ≠ ⊥ := fun h =>
      hne (by rw [← Ideal.asIdeal_toTwoSided m, h, TwoSidedIdeal.bot_asIdeal])
    have h1 := IsSimpleRing.one_mem_of_ne_bot m.toTwoSided hne'
    rw [Ideal.mem_toTwoSided] at h1
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m h1 isUnit_one)
  exact isDivisionRing_of_bot_isMaximal (hmbot ▸ hm)

/-- In a division ring every left ideal is two-sided: a left ideal containing a nonzero
    element
contains a unit, hence is `⊤`.  (`PROP_000002 ⟹ PROP_000084`, on the left.) -/
theorem P84_left_of_P2 (h : P2 R) : P84.left R := fun I =>
  ⟨fun {a} b ha => by
    rcases eq_or_ne a 0 with rfl | hne
    · simp
    · simp [I.eq_top_of_isUnit_mem ha (h.forall_isUnit a hne)]⟩

/-- Every left ideal two-sided ⟹ every *maximal* left ideal two-sided. This is DaRT's own
`LOG_000111` (`PROP_000084 ⟹ PROP_000096`, same side). -/
theorem P96_left_of_P84_left (h : P84.left R) : P96.left R :=
  fun I _ _ hx r => (h I).mul_mem_of_left r hx

/-- A division ring is simple (`PROP_000002 ⟹ PROP_000003`), via
`DivisionRing.isSimpleRing`. -/
theorem P3_of_P2 (h : P2 R) : P3 R := by
  have : IsDivisionRing R := h
  let _ := this.toDivisionRing
  exact DivisionRing.isSimpleRing R

/-- **`T100013`.** *"ring is simple AND ring is quasi-duo on the left or right `<==>` ring is
division ring."*  DaRT side code `4` on `PROP_000096` is `P96.left R ∨ P96.right R`; the
conclusion `PROP_000002` is symmetric, so the disjunction transports cleanly.

Lam–Dugas, *Quasi-duo rings and stable range descent*, (4.1) + Remark (4.2)(1) — see the
    module
docstring. This **strengthens** T100013's proposed `PROP_000084 ∧ PROP_000003 ⟹
    PROP_000002` in the
hypothesis (quasi-duo, either side) and in the direction (an equivalence); the duo form is
`T100013_duo` below. -/
@[dart_ring_theorem]
theorem T100013 : P3 R ∧ (P96.left R ∨ P96.right R) ↔ P2 R := by
  constructor
  · rintro ⟨hs, h | h⟩
    · exact T100013_left h hs
    · exact (SymmetricRingProperty.symmetric_iff R P2).mpr
        (T100013_left h ((SymmetricRingProperty.symmetric_iff R P3).mp hs))
  · intro h
    exact ⟨P3_of_P2 h, Or.inl (P96_left_of_P84_left (P84_left_of_P2 h))⟩

/-- **T100013 as literally proposed, also as an equivalence**: *"ring is simple AND ring
    is duo on
the left or right `<==>` ring is division ring."*  The `→` half is a corollary of `T100013`,
since every left ideal being two-sided makes every *maximal* left ideal two-sided — which is
DaRT's own `LOG_000111`. Kept here so entry **T100013**'s original statement is on
    record in Lean
even though the `LOG.yaml` row records the stronger quasi-duo rule. -/
theorem T100013_duo : P3 R ∧ (P84.left R ∨ P84.right R) ↔ P2 R := by
  constructor
  · rintro ⟨hs, h | h⟩
    · exact T100013.mp ⟨hs, Or.inl (P96_left_of_P84_left h)⟩
    · exact T100013.mp ⟨hs, Or.inr (P96_left_of_P84_left h)⟩
  · intro h
    exact ⟨P3_of_P2 h, Or.inl (P84_left_of_P2 h)⟩

end DartLean
