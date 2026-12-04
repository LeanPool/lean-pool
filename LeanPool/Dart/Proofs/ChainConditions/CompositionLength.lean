/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.Length
public import LeanPool.Dart.RingProperties.P2.Def
public import LeanPool.Dart.RingProperties.P63.Def
public import LeanPool.Dart.RingProperties.P64.Def
public import LeanPool.Dart.Proofs.RingProperties.P21.Def
public import LeanPool.Dart.RingProperties.P41.Def
public import LeanPool.Dart.Proofs.RingProperties.P39.Def
public import LeanPool.Dart.Proofs.RingProperties.P82.Def
public import LeanPool.Dart.Proofs.RingProperties.P90.Def
public import LeanPool.Dart.Proofs.ChainConditions.PFSemilocal
public import LeanPool.Dart.RingTheorems.T8
public import LeanPool.Dart.Proofs.RingTheorems.T99
public import LeanPool.Dart.Proofs.RingTheorems.T135
public import LeanPool.Dart.Proofs.RingTheorems.T108
public import LeanPool.Dart.Proofs.RingTheorems.T150
public import LeanPool.Dart.Proofs.RingTheorems.T153
public import LeanPool.Dart.Proofs.RingTheorems.T105
public import LeanPool.Dart.Proofs.RingProperties.P24.Artinian
public import LeanPool.Dart.Proofs.ChainConditions.ArtinianDomain

/-!
# Composition length of a ring as a module over itself (DART's `DIM_000002`)

DART records `DIM_000002` ("composition length") per side: the **left** value is
`Module.length R R` and the **right** value is `Module.length Rᵐᵒᵖ Rᵐᵒᵖ`.

The two lemmas that carry almost every DART cell:

* `length_self_eq_top_iff` — the length is `∞` exactly when the ring is **not** Artinian
  (Hopkins–Levitzki, `isArtinianRing_iff_isFiniteLength`).
* `length_self_eq_one_iff` — the length is `1` exactly when the ring is a **division ring**
  (`Module.length_eq_one_iff` plus `isSimpleModule_self_iff_isUnit`).

plus the transport lemmas `length_self_eq_top_of_surjective` (a surjective image of a
finite-length ring has finite length) and `length_self_eq_top_of_isDomain`.
-/

@[expose] public section



namespace DartLean

variable {R : Type*} [Ring R]

/-! ### `= ∞` ↔ not Artinian -/

/-- **Hopkins–Levitzki, DART form.** A ring has infinite composition length over itself iff it
is not (left) Artinian. -/
theorem length_self_eq_top_iff (R : Type*) [Ring R] :
    Module.length R R = ⊤ ↔ ¬ IsArtinianRing R := by
  rw [← not_iff_not, not_not, ← ne_eq, Module.length_ne_top_iff,
    isArtinianRing_iff_isFiniteLength]

/-- The composition length of a non-Artinian ring is `∞`. -/
theorem length_self_eq_top (h : ¬ IsArtinianRing R) : Module.length R R = ⊤ :=
  (length_self_eq_top_iff R).2 h

/-- Restatement of `length_self_eq_top_iff` in terms of `P63` (DART's "Artinian"): the *left*
composition length is `∞` iff `P63.left` fails. -/
theorem length_self_eq_top_iff_not_P63_left (R : Type*) [Ring R] :
    Module.length R R = ⊤ ↔ ¬ P63.left R :=
  length_self_eq_top_iff R

/-- The *right* composition length is `∞` iff `P63.right` fails. -/
theorem length_op_eq_top_iff_not_P63_right (R : Type*) [Ring R] :
    Module.length Rᵐᵒᵖ Rᵐᵒᵖ = ⊤ ↔ ¬ P63.right R :=
  length_self_eq_top_iff Rᵐᵒᵖ

/-- A ring that surjects onto a ring of infinite composition length has infinite composition
length. -/
theorem length_self_eq_top_of_surjective {S : Type*} [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (hS : Module.length S S = ⊤) : Module.length R R = ⊤ :=
  length_self_eq_top fun _ => (length_self_eq_top_iff S).1 hS (hf.isArtinianRing (f := f))

/-- A domain with a nonzero non-unit has infinite composition length (an Artinian domain is a
division ring — `isUnit_of_isArtinianRing_of_isDomain`, whose length would be `1`). -/
theorem length_self_eq_top_of_isDomain [IsDomain R] {x : R} (hx : x ≠ 0) (hu : ¬ IsUnit x) :
    Module.length R R = ⊤ :=
  length_self_eq_top (not_isArtinianRing_of_isDomain hx hu)

/-- Commutative shortcut: a commutative domain that is not a field has infinite composition
length. -/
theorem length_self_eq_top_of_isDomain_not_isField {A : Type*} [CommRing A] [IsDomain A]
    (h : ¬ IsField A) : Module.length A A = ⊤ :=
  length_self_eq_top fun _ => h (IsArtinianRing.isField_of_isDomain A)

/-- A commutative ring whose Krull dimension is not `0` has infinite composition length: an
Artinian commutative ring has `Ring.KrullDimLE 0` (`IsArtinianRing.isMaximal_of_isPrime`), and a
nontrivial ring with `Ring.KrullDimLE 0` has `ringKrullDim = 0`. -/
theorem length_self_eq_top_of_ringKrullDim_ne_zero {A : Type*} [CommRing A] [Nontrivial A]
    (h : ringKrullDim A ≠ 0) : Module.length A A = ⊤ :=
  length_self_eq_top fun _ =>
    h (ringKrullDimZero_iff_ringKrullDim_eq_zero.mp
      (Ring.krullDimLE_zero_iff.mpr fun I _ => IsArtinianRing.isMaximal_of_isPrime I))

/-- A ring that is not (left) Noetherian has infinite composition length: an Artinian ring is
Noetherian (Hopkins–Levitzki, `IsArtinianRing.isNoetherianRing`). -/
theorem length_self_eq_top_of_not_isNoetherianRing (h : ¬ IsNoetherianRing R) :
    Module.length R R = ⊤ :=
  length_self_eq_top fun hA => h (have := hA; inferInstance)

/-- `P64` form of `length_self_eq_top_of_not_isNoetherianRing`. -/
theorem length_self_eq_top_of_not_P64_left (h : ¬ P64.left R) : Module.length R R = ⊤ :=
  length_self_eq_top_of_not_isNoetherianRing h

/-- A ring that is not semilocal (`P24`) has infinite composition length: an Artinian ring is
semilocal (`p₂₄_of_p₆₃`). -/
theorem length_self_eq_top_of_not_P24 (h : ¬ P24 R) : Module.length R R = ⊤ :=
  length_self_eq_top fun hA => h (p₂₄_of_p₆₃ (R := R) (Or.inl hA))

/-- A ring whose Jacobson radical is not nilpotent (`¬ P21`) has infinite composition length:
an Artinian ring is semiprimary (`T8`), hence has nilpotent radical. -/
theorem length_self_eq_top_of_not_P21 (h : ¬ P21 R) : Module.length R R = ⊤ :=
  length_self_eq_top fun hA => h (T8 (R := R) (Or.inl hA)).isNilpotent

/-- A ring whose Jacobson radical is not nil (`¬ P22`) has infinite composition length:
Artinian ⟹ semiprimary (`T8`) ⟹ nilpotent radical (`P21`) ⟹ left T-nilpotent radical
(`T150`) ⟹ nil radical (`T153`). -/
theorem length_self_eq_top_of_not_P22 (h : ¬ P22 R) : Module.length R R = ⊤ :=
  length_self_eq_top fun hA =>
    h (T153 (R := R) (Or.inl (T150 (R := R) (T8 (R := R) (Or.inl hA)).isNilpotent).1))

/-- A ring that does not have stable range 1 (`¬ P27`) has infinite composition length:
Artinian ⟹ semilocal (`p₂₄_of_p₆₃`) ⟹ stable range 1 (`T99`). -/
theorem length_self_eq_top_of_not_P27 (h : ¬ P27 R) : Module.length R R = ⊤ :=
  length_self_eq_top fun hA => h (T99 (R := R) (p₂₄_of_p₆₃ (R := R) (Or.inl hA)))

/-- A nontrivial ring without invariant basis number (`¬ P44`) has infinite composition length:
Artinian ⟹ semilocal (`p₂₄_of_p₆₃`) ⟹ stable range 1 (`T99`) ⟹ stably finite (`T135`) ⟹
IBN (`T108`). -/
theorem length_self_eq_top_of_not_P44 [Nontrivial R] (h : ¬ P44 R) :
    Module.length R R = ⊤ :=
  length_self_eq_top fun hA =>
    h (T108 (R := R) (T135 (R := R) (T99 (R := R) (p₂₄_of_p₆₃ (R := R) (Or.inl hA)))))

/-- A ring that is **not Dedekind finite** (`¬ P41`) has infinite composition length:
Artinian ⟹ semilocal (`p₂₄_of_p₆₃`) ⟹ stable range 1 (`T99`) ⟹ Dedekind finite
(`T135_isDedekindFiniteMonoid_of_stableRange_one`). -/
theorem length_self_eq_top_of_not_P41 (h : ¬ P41 R) : Module.length R R = ⊤ :=
  length_self_eq_top fun hA =>
    h (T135_isDedekindFiniteMonoid_of_stableRange_one
      (T99 (R := R) (p₂₄_of_p₆₃ (R := R) (Or.inl hA))))

/-- A ring that is **not left perfect** (`¬ P82.left`) has infinite composition length: a left
Artinian ring is left perfect — `T105` splits `P82.left` as `P97.left ∧ P24`, and Artinian
gives the radical quotient (`p₂₄_of_p₆₃`) and left T-nilpotence of the radical
(`T8` ⟹ nilpotent radical ⟹ `T150`). -/
theorem length_self_eq_top_of_not_P82_left (h : ¬ P82.left R) : Module.length R R = ⊤ :=
  length_self_eq_top fun hA =>
    h (T105.mpr ⟨(T150 (R := R) (T8 (R := R) (Or.inl hA)).isNilpotent).1,
      p₂₄_of_p₆₃ (R := R) (Or.inl hA)⟩)

/-- A ring that is **not orthogonally finite** (`¬ P39`) has infinite composition length: an
Artinian ring is semilocal (`p₂₄_of_p₆₃`) and a semilocal ring carries no infinite family of
nonzero orthogonal idempotents (`orthogonallyFinite_of_isArtinianRing_quotient`). -/
theorem length_self_eq_top_of_not_P39 (h : ¬ P39 R) : Module.length R R = ⊤ :=
  length_self_eq_top fun hA => by
    have h24 : IsArtinianRing (R ⧸ Ring.jacobson R) := p₂₄_of_p₆₃ (R := R) (Or.inl hA)
    exact h (orthogonallyFinite_of_isArtinianRing_quotient h24)

/-! ### DCC on left annihilators -/

/-- The left annihilator of a set, as a left ideal. -/
private def lAnnSubmodule (X : Set R) : Submodule R R where
  carrier := {a : R | ∀ x ∈ X, a * x = 0}
  add_mem' {a b} ha hb x hx := by rw [add_mul, ha x hx, hb x hx, add_zero]
  zero_mem' x _ := zero_mul x
  smul_mem' c a ha x hx := by rw [smul_eq_mul, mul_assoc, ha x hx, mul_zero]

/-- A ring failing the **descending chain condition on left annihilators** (`¬ P90.left`) has
infinite composition length: left annihilators are left ideals, so a left Artinian ring satisfies
DCC on them. -/
theorem length_self_eq_top_of_not_P90_left (h : ¬ P90.left R) : Module.length R R = ⊤ := by
  refine length_self_eq_top fun hA => h ?_
  intro f hann hmono
  choose X hX using hann
  have hmono' : ∀ m n : ℕ, m ≤ n → f n ⊆ f m := by
    intro m n hmn
    induction n with
    | zero => simpa using (Nat.le_zero.mp hmn) ▸ subset_rfl
    | succ k ih =>
      rcases Nat.lt_or_ge m (k + 1) with hlt | hge
      · exact (hmono k).trans (ih (Nat.lt_succ_iff.mp hlt))
      · exact (Nat.le_antisymm hmn hge) ▸ subset_rfl
  have hmem : ∀ (n : ℕ) (a : R), a ∈ lAnnSubmodule (X n) ↔ a ∈ f n := by
    intro n a
    rw [hX n]
    exact Iff.rfl
  let L : ℕ →o (Submodule R R)ᵒᵈ :=
    ⟨fun n => OrderDual.toDual (lAnnSubmodule (X n)), by
      intro m n hmn
      refine OrderDual.toDual_le_toDual.mpr fun a ha => ?_
      exact (hmem m a).mpr (hmono' m n hmn ((hmem n a).mp ha))⟩
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes L
  have hstep : lAnnSubmodule (X N) = lAnnSubmodule (X (N + 1)) :=
    congrArg OrderDual.ofDual (hN (N + 1) (Nat.le_succ N))
  refine ⟨N, fun a ha => (hmem (N + 1) a).mp ?_⟩
  rw [← hstep]
  exact (hmem N a).mpr ha

/-! ### Domains -/

/-- The **right** composition length of a domain with a nonzero non-unit is `∞` (the opposite of a
domain is a domain, and `IsUnit` transports across `MulOpposite.op`). -/
theorem length_op_eq_top_of_isDomain [IsDomain R] {x : R} (hx : x ≠ 0) (hu : ¬ IsUnit x) :
    Module.length Rᵐᵒᵖ Rᵐᵒᵖ = ⊤ :=
  length_self_eq_top_of_isDomain (R := Rᵐᵒᵖ) (x := MulOpposite.op x)
    (by simpa using hx) (by simpa using hu)

/-- A **domain that is not a division ring** (`¬ P2`) has infinite composition length: an
Artinian domain is a division ring (`isUnit_of_isArtinianRing_of_isDomain`). -/
theorem length_self_eq_top_of_isDomain_not_P2 [IsDomain R] (h : ¬ P2 R) :
    Module.length R R = ⊤ :=
  length_self_eq_top fun _ =>
    h ⟨inferInstance, fun _ ha => isUnit_of_isArtinianRing_of_isDomain ha⟩

/-- The **right** half of `length_self_eq_top_of_isDomain_not_P2` (`P2` is symmetric). -/
theorem length_op_eq_top_of_isDomain_not_P2 [IsDomain R] (h : ¬ P2 R) :
    Module.length Rᵐᵒᵖ Rᵐᵒᵖ = ⊤ :=
  length_self_eq_top fun _ =>
    h ((SymmetricRingProperty.symmetric_iff R P2).mpr
      ⟨inferInstance, fun _ ha => isUnit_of_isArtinianRing_of_isDomain ha⟩)

/-- **Sequence-ring criterion.**  If `R` embeds in a product `ℕ → D` (`D` nontrivial) by a ring
hom whose image contains every coordinate unit `Pi.single n 1`, then `R` is not Noetherian — the
"supported in `[0, n)`" ideals form a strictly increasing chain — so `R` has infinite composition
length.  This covers infinite Boolean rings such as `∏ 𝔽₂` and the eventually-constant subrings
`EvConst S`. -/
theorem length_self_eq_top_of_piSingle {D : Type*} [Ring D] [Nontrivial D]
    (φ : R →+* (ℕ → D)) (e : ℕ → R) (he : ∀ n, φ (e n) = Pi.single n 1) :
    Module.length R R = ⊤ := by
  refine length_self_eq_top_of_not_isNoetherianRing ?_
  intro hN
  set I : ℕ →o Submodule R R :=
    ⟨fun n =>
      { carrier := {a : R | ∀ i, n ≤ i → φ a i = 0}
        add_mem' := fun {a b} ha hb i hi => by simp [map_add, ha i hi, hb i hi]
        zero_mem' := fun i _ => by simp
        smul_mem' := fun c a ha i hi => by simp [smul_eq_mul, map_mul, ha i hi] },
      fun m n hmn a ha i hi => ha i (le_trans hmn hi)⟩ with hIdef
  obtain ⟨N, hstab⟩ := monotone_stabilizes_iff_noetherian.mpr hN I
  have h1 : e N ∈ I (N + 1) := by
    intro i hi
    rw [he]
    exact Pi.single_eq_of_ne (by omega) 1
  have h2 : e N ∈ I N := by
    rw [hstab (N + 1) (Nat.le_succ N)]
    exact h1
  have h3 := h2 N le_rfl
  rw [he, Pi.single_eq_same] at h3
  exact one_ne_zero h3

/-- `ℤ` has infinite composition length over itself (it is a domain that is not a field), and so
is not Artinian.  Handy as the target of a surjection. -/
theorem length_int_eq_top : Module.length ℤ ℤ = ⊤ :=
  length_self_eq_top_of_isDomain_not_isField Int.not_isField

/-! ### `= 1` ↔ division ring -/

/-- A ring has composition length `1` over itself iff it is a division ring, i.e. iff it
satisfies DART's `PROP_000002` (`P2`). -/
theorem length_self_eq_one_iff (R : Type*) [Ring R] :
    Module.length R R = 1 ↔ IsDivisionRing R := by
  rw [Module.length_eq_one_iff, isSimpleModule_self_iff_isUnit]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.nontrivial, h.forall_isUnit⟩⟩

/-- The composition length of a division ring is `1`. -/
theorem length_self_eq_one (h : IsDivisionRing R) : Module.length R R = 1 :=
  (length_self_eq_one_iff R).2 h

/-- `P2` form: a ring satisfying DART's `PROP_000002` has composition length `1`. -/
theorem length_self_eq_one_of_P2 (h : P2 R) : Module.length R R = 1 :=
  length_self_eq_one h

/-- A division ring, as a `DivisionRing` instance rather than `IsDivisionRing`. -/
theorem length_self_eq_one_of_divisionRing (D : Type*) [DivisionRing D] :
    Module.length D D = 1 :=
  Module.length_eq_one D D

/-! ### Transport, additivity, chains

The general toolkit for computing a **finite** composition length.  All four pieces are used by
the triangular-ring formulas in `DartLean/Slop/ChainConditions/CompositionLengthTriangular.lean`. -/

/-- **Length transports along a semilinear equivalence** over a surjective ring hom: the two
submodule lattices are order-isomorphic (`Submodule.orderIsoMapComapOfBijective`).  This is the
workhorse for "the module structure factors through a quotient ring". -/
theorem length_eq_of_semilinear {R S M N : Type*} [Ring R] [Ring S] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module S N] {σ : R →+* S} [RingHomSurjective σ]
    (f : M →ₛₗ[σ] N) (hf : Function.Bijective f) :
    Module.length R M = Module.length S N := by
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective f hf)]

/-- Length of a ring as a module over itself transports along a **ring isomorphism**. -/
theorem length_eq_of_ringEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    Module.length R R = Module.length S S := by
  have : RingHomSurjective (e : R →+* S) := ⟨e.surjective⟩
  exact length_eq_of_semilinear (σ := (e : R →+* S))
    { toFun := e, map_add' := map_add e,
      map_smul' := fun r x => map_mul e r x } e.bijective

/-- For a **commutative** ring DART's two `DIM_000002` cells agree. -/
theorem length_op_eq_length (R : Type*) [CommRing R] :
    Module.length Rᵐᵒᵖ Rᵐᵒᵖ = Module.length R R :=
  (length_eq_of_ringEquiv (RingEquiv.toOpposite R)).symm

/-- Additivity of length along a submodule. -/
theorem length_eq_add_submodule {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (p : Submodule R M) :
    Module.length R M = Module.length R p + Module.length R (M ⧸ p) :=
  Module.length_eq_add_of_exact p.subtype p.mkQ (Submodule.subtype_injective p)
    (Submodule.mkQ_surjective p) (LinearMap.exact_subtype_mkQ p)

/-- Additivity of length along a pair of complementary submodules. -/
theorem length_eq_add_of_isCompl {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {p q : Submodule R M} (h : IsCompl p q) :
    Module.length R M = Module.length R p + Module.length R q := by
  rw [length_eq_add_submodule p, (Submodule.quotientEquivOfIsCompl p q h).length_eq]

/-- A minimal submodule has length `1`. -/
theorem length_eq_one_of_isAtom {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {p : Submodule R M} (h : IsAtom p) : Module.length R p = 1 :=
  Module.length_eq_one_iff.mpr (isSimpleModule_iff_isAtom.mpr h)

/-- **Lower bound from an explicit chain**: any strictly increasing chain of submodules bounds
the length from below. -/
theorem le_length_of_ltSeries {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (s : LTSeries (Submodule R M)) : (s.length : ℕ∞) ≤ Module.length R M := by
  rw [← WithBot.coe_le_coe, Module.coe_length]
  exact_mod_cast Order.LTSeries.length_le_krullDim s

/-- Lower bound in the convenient form: a strictly monotone `Fin (n + 1)`-indexed chain of
submodules gives `n ≤ length`. -/
theorem le_length_of_strictMono {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {n : ℕ}
    (f : Fin (n + 1) → Submodule R M) (hf : StrictMono f) : (n : ℕ∞) ≤ Module.length R M :=
  le_length_of_ltSeries (LTSeries.mk n f hf)

/-! ### Upper bound from cardinality

Each step of a chain of submodules of a **finite** module at least doubles the cardinality
(Lagrange), so a finite module of cardinality `< 2 ^ (n + 1)` has length `≤ n`.  For a finite
`2`-group this is exact: `length = log₂ (card)` whenever every composition factor is `𝔽₂`. -/

/-- One strict step of a chain of submodules at least doubles the cardinality. -/
theorem two_mul_card_le_card_of_lt {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Finite M] {p q : Submodule R M} (h : p < q) : 2 * Nat.card p ≤ Nat.card q := by
  classical
  set p' : Submodule R q := p.comap q.subtype with hp'
  have hcard : Nat.card p' = Nat.card p := by
    refine Nat.card_congr ?_
    exact (Submodule.comapSubtypeEquivOfLe h.le).toEquiv
  have hne : p' ≠ ⊤ := by
    intro hc
    refine absurd (le_antisymm h.le fun x hx => ?_) h.ne
    have : (⟨x, hx⟩ : q) ∈ p' := hc ▸ Submodule.mem_top
    exact this
  have hnt : Nontrivial (q ⧸ p') := Submodule.Quotient.nontrivial_iff.mpr hne
  have hfq : Finite (q ⧸ p') := Finite.of_surjective _ (Submodule.mkQ_surjective p')
  have h2 : 2 ≤ Nat.card (q ⧸ p') := Finite.one_lt_card_iff_nontrivial.mpr hnt
  calc 2 * Nat.card p = 2 * Nat.card p' := by rw [hcard]
    _ ≤ Nat.card (q ⧸ p') * Nat.card p' := Nat.mul_le_mul_right _ h2
    _ = Nat.card p' * Nat.card (q ⧸ p') := Nat.mul_comm _ _
    _ = Nat.card q := (Submodule.card_eq_card_quotient_mul_card p').symm

/-- A chain of `n + 1` submodules of a finite module forces `2 ^ n ≤ card`. -/
theorem two_pow_le_card_of_strictMono {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Finite M] : ∀ {n : ℕ} (f : Fin (n + 1) → Submodule R M), StrictMono f →
      2 ^ n ≤ Nat.card (f (Fin.last n)) := by
  intro n
  induction n with
  | zero =>
    intro f _
    have h1 : Nonempty (f (Fin.last 0)) := ⟨0⟩
    have h2 : Finite (f (Fin.last 0)) := Subtype.finite
    rw [pow_zero]
    exact Nat.card_pos
  | succ k ih =>
    intro f hf
    have hk := ih (fun i => f i.castSucc)
      (fun i j hij => hf (Fin.castSucc_lt_castSucc_iff.mpr hij))
    have hlt : f (Fin.last k).castSucc < f (Fin.last (k + 1)) :=
      hf (Fin.castSucc_lt_last _)
    calc 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      _ ≤ 2 * Nat.card (f (Fin.last k).castSucc) := Nat.mul_le_mul_left _ hk
      _ ≤ Nat.card (f (Fin.last (k + 1))) := two_mul_card_le_card_of_lt hlt

/-- **Upper bound on the length of a finite module from its cardinality.** -/
theorem length_le_of_card_lt_two_pow {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Finite M] {n : ℕ} (h : Nat.card M < 2 ^ (n + 1)) : Module.length R M ≤ n := by
  by_contra hc
  rw [not_le] at hc
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ Module.length R M := Order.add_one_le_of_lt hc
  have : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ Order.krullDim (Submodule R M) := by
    rw [← Module.coe_length]
    exact_mod_cast hle
  obtain ⟨l, hl⟩ := Order.le_krullDim_iff.mp this
  have hstrict : StrictMono (fun i : Fin (n + 1 + 1) => l (Fin.cast (by rw [hl]) i)) := by
    intro i j hij
    exact l.strictMono (by exact hij)
  have := two_pow_le_card_of_strictMono (fun i : Fin (n + 1 + 1) => l (Fin.cast (by rw [hl]) i))
    hstrict
  have hsub : Nat.card (l (Fin.cast (by rw [hl]) (Fin.last (n + 1)))) ≤ Nat.card M :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  exact absurd h (not_lt.mpr (le_trans this hsub))

/-- A nontrivial module has length at least `1`. -/
theorem one_le_length {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [Nontrivial M] :
    1 ≤ Module.length R M := by
  simpa using Order.add_one_le_of_lt (Module.length_pos (R := R) (M := M))

/-- A **nontrivial finite module with fewer than four elements is simple**, so has length `1`. -/
theorem length_eq_one_of_card_lt_four {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Finite M] [Nontrivial M] (h : Nat.card M < 4) : Module.length R M = 1 := by
  refine le_antisymm ?_ one_le_length
  have := length_le_of_card_lt_two_pow (R := R) (M := M) (n := 1) (by simpa using h)
  simpa using this

/-! ### A module of prime cardinality is simple

The missing half of Lagrange's theorem for `Submodule`: Mathlib has `Subgroup.eq_top_of_card_eq`
multiplicatively (and `AddSubgroup.eq_top_of_card_eq` via `to_additive`), but nothing directly for
`Submodule`.  `Submodule.card_eq_card_quotient_mul_card` (`Mathlib.LinearAlgebra.Quotient.Card`)
already supplies Lagrange itself; the rest is bookkeeping. -/

/-- **A module of prime cardinality is simple.** Any submodule `N` has `Nat.card N ∣ p` by
Lagrange, hence `Nat.card N = 1` (so `N = ⊥`, both sides Subsingleton) or `Nat.card N = p` (so the
quotient `M ⧸ N` is a Subsingleton, giving `N = ⊤`). -/
theorem isSimpleModule_of_natCard_prime {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {p : ℕ} (hp : p.Prime) (h : Nat.card M = p) : IsSimpleModule R M := by
  have hfin : Finite M := Nat.finite_of_card_ne_zero (h ▸ hp.ne_zero)
  have hnt : Nontrivial M := Finite.one_lt_card_iff_nontrivial.mp (h ▸ hp.one_lt)
  rw [isSimpleModule_iff]
  refine ⟨fun N => ?_⟩
  have hcard : Nat.card N * Nat.card (M ⧸ N) = p := h ▸ (Submodule.card_eq_card_quotient_mul_card
    N).symm
  rcases (Nat.Prime.eq_one_or_self_of_dvd hp _ ⟨_, hcard.symm⟩) with h1 | hN
  · left
    have hsub : Subsingleton N := Nat.card_eq_one_iff_unique.mp h1 |>.1
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact Subtype.ext_iff.mp (hsub.allEq (⟨x, hx⟩ : N) ⟨0, N.zero_mem⟩)
  · right
    have hq1 : Nat.card (M ⧸ N) = 1 := by
      have hppos : 0 < p := hp.pos
      rw [hN] at hcard
      exact Nat.eq_of_mul_eq_mul_left hppos (by rw [hcard, mul_one])
    have hsub : Subsingleton (M ⧸ N) := Nat.card_eq_one_iff_unique.mp hq1 |>.1
    rw [Submodule.eq_top_iff']
    intro x
    have : (Submodule.Quotient.mk x : M ⧸ N) = Submodule.Quotient.mk 0 := hsub.allEq _ _
    simpa using (Submodule.Quotient.eq N).mp this

end DartLean
