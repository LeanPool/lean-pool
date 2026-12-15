/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingMetaProperty
public import LeanPool.Dart.Proofs.Rings.R57.ULift
public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.SimpleRing.Field
public import Mathlib.RingTheory.SimpleRing.Congr
public import Mathlib.RingTheory.Valuation.ValuationRing

/-! # Generic `MP11` ("is a local property") refuters and bridges

`MP11` (`METAPROP_000011`) reads
```
∀ {R : Type u} [CommRing R] [Nontrivial R],
  (∀ 𝔭 : Ideal R, [𝔭.IsPrime] → P.left (Localization.AtPrime 𝔭)) → P.left R
```
i.e. *if every stalk `R_𝔭` has `P`, then `R` has `P`* — descent along `Spec`, **not** ascent.

`[Nontrivial R]` is required: a subsingleton ring has *no prime ideals at all*
(`Ideal.IsPrime.ne_top` versus `Subsingleton (Ideal R)`), so without this guard `MP11`'s
hypothesis was vacuously true on the zero ring, giving a free, content-free refutation for any
`P` failing on the zero ring.

The conclusion is about a commutative ring, so a property enjoyed by *every* commutative ring
still gets `MP11` for free, with the hypothesis unused (`MP11_of_forall_isMulCommutative`) —
the same degeneracy exploited by `MP9_of_forall_isMulCommutative` and
`MP10_of_forall_isMulCommutative`.

DART records `METAPROP_000011` for exactly one property (`PROP_000114`), so everything built on
this file is otherwise a DART-unrecorded finding. -/

@[expose] public section

universe u

namespace DartLean



/-- **`MP11` for a property enjoyed by *every* commutative ring.**  `MP11`'s conclusion is about
a `CommRing R`, so a property that all commutative rings have holds there with the "all stalks"
hypothesis left completely unused.

Degenerate as a metaproperty, but it is exactly why `MP11` holds for e.g. "semicommutative",
"reversible", "duo", "Ore ring" or "involutive" — the same degeneracy that
`MP9_of_forall_isMulCommutative` and `MP10_of_forall_isMulCommutative` exploit. -/
theorem MP11_of_forall_isMulCommutative (P : RingProperty)
    (h : ∀ (R : Type u) [Ring R], IsMulCommutative R → P.toPred R) : MP11 P := by
  dsimp [MP11, RingProperty.left]
  intro R _ _ _
  exact h _ ⟨⟨fun a b ↦ mul_comm a b⟩⟩

/-! ### Descent from maximal ideals

Mathlib's local-property machinery is invariably phrased over **maximal** ideals
(`Ideal.eq_of_localization_maximal`, `Module.eq_zero_of_localization_maximal`,
`RingHom.OfLocalizationMaximal`, …), whereas `MP11` hypothesizes `P` at **all primes**.  Since a
maximal ideal is prime, the maximal-ideal form is the *stronger* hypothesis to discharge and the
*weaker* one to assume, so every Mathlib `…_of_localization_maximal` lemma feeds `MP11` directly.
`MP11_of_maximal` is that bridge. -/

/-- **`MP11` from a maximal-ideal descent statement.**  `MP11`'s hypothesis ranges over all
primes, and every maximal ideal is prime (`Ideal.IsMaximal.isPrime`), so it suffices to descend
from the localizations at maximal ideals.  This is the shape of Mathlib's
`RingHom.OfLocalizationMaximal` and of every `…_of_localization_maximal` lemma. -/
theorem MP11_of_maximal (P : RingProperty)
    (h : ∀ {R : Type u} [CommRing R],
      (∀ (𝔪 : Ideal R) [𝔪.IsMaximal], P.left (Localization.AtPrime 𝔪)) → P.left R) :
    MP11 P := by
  dsimp [MP11, RingProperty.left]
  intro R _ _ H
  exact h fun 𝔪 h𝔪 => @H 𝔪 h𝔪.isPrime

/-- **An element vanishing in every localization at a maximal ideal is zero.**  The elementwise
form of `Ideal.eq_of_localization_maximal`, obtained from `Ideal.mem_of_localization_maximal` at
`J = ⊥`.

This is the workhorse for the "elementwise identity" family of `MP11` proofs: reducedness
(`MP11_P10`), semiprimeness (`MP11_P11`) and Booleanness (`MP11_P152`) are all of the form
"`f a = 0` for a polynomial expression `f`", and each such identity may be checked stalkwise. -/
theorem eq_zero_of_localization_atPrime_maximal {R : Type u} [CommRing R] {x : R}
    (h : ∀ (𝔪 : Ideal R) [𝔪.IsMaximal], algebraMap R (Localization.AtPrime 𝔪) x = 0) :
    x = 0 := by
  have hx : x ∈ (⊥ : Ideal R) :=
    Ideal.mem_of_localization_maximal fun P hP => by
      rw [Ideal.map_bot]
      simpa using @h P hP
  simpa using hx

/-! ### The Boolean-ring witness: every stalk of a Boolean ring is `𝔽₂`

The single most productive `MP11` refutation.  A Boolean ring `B` (`∀ a, a * a = a`) has
`B_𝔭 ≅ 𝔽₂` — in particular a **field** — at *every* prime `𝔭`, because localizations of Boolean
rings are Boolean and a Boolean local ring has only the idempotents `0` and `1`.

So for **any** property `P` that holds for all fields, `MP11 P` forces `P` to hold for every
Boolean ring.  Taking `B = ∏_{n ∈ ℕ} 𝔽₂` — which is not Noetherian, not Artinian, not a domain,
not local, of infinite Krull-dimension-free ideal lattice — refutes `MP11` for the whole
finiteness / chain-condition / regularity family at once.

This is the `MP11` analogue of `CornerZero.lean`'s `e = 0` engine: one witness, many properties.
-/

/-- In a local ring the only idempotents are `0` and `1`: `a * (1 - a) = 0` and one of `a`,
`1 - a` is a unit (`IsLocalRing.isUnit_or_isUnit_one_sub_self`). -/
theorem IsIdempotentElem.eq_zero_or_one_of_isLocalRing {K : Type u} [CommRing K] [IsLocalRing K]
    {a : K} (hi : IsIdempotentElem a) : a = 0 ∨ a = 1 := by
  have hz : a * (1 - a) = 0 := by rw [mul_sub, mul_one, hi]; ring
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with hu | hu
  · exact Or.inr (sub_eq_zero.mp (hu.mul_right_eq_zero.mp hz)).symm
  · exact Or.inl (hu.mul_right_eq_zero.mp (by rw [mul_comm]; exact hz))

/-- **A Boolean local ring is `𝔽₂`** (in particular a field): every element is idempotent, and in
a local ring an idempotent is `0` or `1`. -/
theorem isField_of_boolean_of_isLocalRing {K : Type u} [CommRing K] [IsLocalRing K]
    (h : ∀ a : K, a * a = a) : IsField K := by
  refine ⟨exists_pair_ne K, mul_comm, fun {a} ha => ?_⟩
  rcases IsIdempotentElem.eq_zero_or_one_of_isLocalRing (a := a) (h a) with rfl | rfl
  · exact absurd rfl ha
  · exact ⟨1, by ring⟩

/-- Stalks of a Boolean ring are Boolean (cross-multiply, `MP9_P152`). -/
theorem boolean_localizationAtPrime {B : Type u} [CommRing B] (hB : ∀ a : B, a * a = a)
    (𝔭 : Ideal B) [𝔭.IsPrime] (z : Localization.AtPrime 𝔭) : z * z = z := by
  induction z using Localization.induction_on with
  | _ y =>
    obtain ⟨r, s⟩ := y
    have hs : s * s = s := Subtype.ext (hB s.val)
    change Localization.mk r s * Localization.mk r s = Localization.mk r s
    rw [Localization.mk_mul, hB r, hs]

/-- **Every stalk of a Boolean ring is a field.**  `Localization.AtPrime 𝔭` is Boolean
(`boolean_localizationAtPrime`) and local, so `isField_of_boolean_of_isLocalRing` applies. -/
theorem isField_localizationAtPrime_of_boolean {B : Type u} [CommRing B]
    (hB : ∀ a : B, a * a = a) (𝔭 : Ideal B) [𝔭.IsPrime] :
    IsField (Localization.AtPrime 𝔭) :=
  isField_of_boolean_of_isLocalRing (boolean_localizationAtPrime hB 𝔭)

/-- **The Boolean-witness `MP11` refutation.**  If `P` holds for every field and fails for some
Boolean ring `B`, then `MP11 P` is false: every stalk `B_𝔭` is a field
(`isField_localizationAtPrime_of_boolean`), so `MP11 P` would force `P B`.

Instantiate with `B = ULift (ℕ → ZMod 2)` to refute `MP11` for every finiteness or chain
condition (Noetherian, Artinian, regular, semisimple, …) and for every property forcing the ring
to be a domain, local, or of finite Krull dimension. -/
theorem not_MP11_of_boolean_witness {P : RingProperty} {B : Type u} [CommRing B] [Nontrivial B]
    (hB : ∀ a : B, a * a = a)
    (hfield : ∀ {K : Type u} [CommRing K], IsField K → P.toPred K)
    (hnot : ¬ P.toPred B) : ¬ MP11 P := fun hmp =>
  hnot (hmp fun 𝔭 => hfield (isField_localizationAtPrime_of_boolean hB 𝔭))

/-- **`BooleanWitness` is not Artinian.**  A commutative Artinian ring is Noetherian
(Akizuki–Hopkins), and `not_isNoetherianRing_booleanWitness`. -/
theorem not_isArtinianRing_booleanWitness : ¬ IsArtinianRing BooleanWitness.{u} := by
  intro h
  exact not_isNoetherianRing_booleanWitness inferInstance

/-! ### Sharpening the engine: every stalk of a Boolean ring is **finite**

`isField_localizationAtPrime_of_boolean` only records that `B_𝔭` is a field, which is not enough
for cardinality properties (`PROP_000043` "finite", `PROP_000149` "countable"), since `ℚ` is a
field.  But a Boolean local ring is literally `𝔽₂`: *every* element is idempotent, hence `0` or
`1`.  So the stalks are finite of cardinality ≤ 2, and the engine below applies to any property
that merely holds for **finite** fields. -/

/-- In a Boolean local ring, every element is `0` or `1`. -/
theorem eq_zero_or_one_of_boolean_of_isLocalRing {K : Type u} [CommRing K] [IsLocalRing K]
    (h : ∀ a : K, a * a = a) (a : K) : a = 0 ∨ a = 1 :=
  IsIdempotentElem.eq_zero_or_one_of_isLocalRing (h a)

/-- **A Boolean local ring is finite** — it is `𝔽₂`.  `Bool → K`, `false ↦ 0`, `true ↦ 1`, is
surjective by `eq_zero_or_one_of_boolean_of_isLocalRing`. -/
theorem finite_of_boolean_of_isLocalRing {K : Type u} [CommRing K] [IsLocalRing K]
    (h : ∀ a : K, a * a = a) : Finite K :=
  Finite.of_surjective (fun b : Bool => if b then (1 : K) else 0) fun a => by
    rcases eq_zero_or_one_of_boolean_of_isLocalRing h a with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

/-- **Every stalk of a Boolean ring is a finite field** (namely `𝔽₂`). -/
theorem finite_localizationAtPrime_of_boolean {B : Type u} [CommRing B]
    (hB : ∀ a : B, a * a = a) (𝔭 : Ideal B) [𝔭.IsPrime] :
    Finite (Localization.AtPrime 𝔭) := by
  refine finite_of_boolean_of_isLocalRing fun z => ?_
  induction z using Localization.induction_on with
  | _ y =>
    obtain ⟨r, s⟩ := y
    have hs : s * s = s := Subtype.ext (hB s.val)
    change Localization.mk r s * Localization.mk r s = Localization.mk r s
    rw [Localization.mk_mul, hB r, hs]

/-- **The Boolean-witness `MP11` refutation, finite-stalk form.**  Strictly stronger than
`not_MP11_of_boolean_witness`: the property only has to be known for *finite* fields, since every
stalk of a Boolean ring is `𝔽₂`.  This is what settles the cardinality properties
(`PROP_000043` "finite", `PROP_000149` "countable"), for which the plain field hypothesis is
false. -/
theorem not_MP11_of_boolean_witness_finite {P : RingProperty} {B : Type u} [CommRing B]
    [Nontrivial B]
    (hB : ∀ a : B, a * a = a)
    (hfield : ∀ {K : Type u} [CommRing K], IsField K → Finite K → P.toPred K)
    (hnot : ¬ P.toPred B) : ¬ MP11 P := fun hmp =>
  hnot (hmp fun 𝔭 => hfield (isField_localizationAtPrime_of_boolean hB 𝔭)
    (finite_localizationAtPrime_of_boolean hB 𝔭))

/-! ### The coordinate idempotents of `BooleanWitness`

`BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` carries an infinite family of pairwise orthogonal nonzero
idempotents `e n = Pi.single n 1`.  This is the second half of the engine: besides the two chain
conditions above, it refutes every property of "indecomposability" flavour (connected, local,
domain, prime, uniform, uniserial, …), because a *field* has all of them. -/

/-- The `n`-th coordinate idempotent of `BooleanWitness`: the indicator of `{n}`. -/
def booleanWitnessIdem (n : ℕ) : BooleanWitness.{u} := ULift.up (Pi.single n 1)

@[simp] theorem booleanWitnessIdem_down (n : ℕ) :
    (booleanWitnessIdem.{u} n).down = Pi.single n (1 : ZMod 2) := rfl

theorem booleanWitnessIdem_ne_zero (n : ℕ) : booleanWitnessIdem.{u} n ≠ 0 := fun h => by
  have := congrFun (congrArg ULift.down h) n
  simp at this

theorem booleanWitnessIdem_isIdempotentElem (n : ℕ) :
    IsIdempotentElem (booleanWitnessIdem.{u} n) :=
  BooleanWitness.boolean _

/-- Distinct coordinate idempotents of `BooleanWitness` are orthogonal. -/
theorem booleanWitnessIdem_mul_eq_zero {m n : ℕ} (h : m ≠ n) :
    booleanWitnessIdem.{u} m * booleanWitnessIdem.{u} n = 0 := by
  refine ULift.ext (funext fun i => ?_)
  change (Pi.single m 1 : ℕ → ZMod 2) i * (Pi.single n 1 : ℕ → ZMod 2) i = 0
  simp only [Pi.single_apply]
  rcases eq_or_ne i m with rfl | hi
  · simp [h]
  · simp [hi]

theorem booleanWitnessIdem_ne_one (n : ℕ) : booleanWitnessIdem.{u} n ≠ 1 := fun h => by
  have := congrFun (congrArg ULift.down h) (n + 1)
  simp at this

/-- **`BooleanWitness` has a nontrivial idempotent**, so it is not connected, not local, not a
domain, not prime and not uniform — while every field is all of these. -/
theorem not_isDomain_booleanWitness : ¬ IsDomain BooleanWitness.{u} := fun _ => by
  rcases mul_eq_zero.mp (booleanWitnessIdem_mul_eq_zero.{u} (m := 0) (n := 1) (by decide)) with
    h | h
  · exact booleanWitnessIdem_ne_zero 0 h
  · exact booleanWitnessIdem_ne_zero 1 h

/-- **`BooleanWitness` is not local.**  A Boolean local ring is a field
(`isField_of_boolean_of_isLocalRing`), hence a domain — contradicting
`not_isDomain_booleanWitness`. -/
theorem not_isLocalRing_booleanWitness : ¬ IsLocalRing BooleanWitness.{u} := fun _ => by
  let _ : Field BooleanWitness.{u} :=
    (isField_of_boolean_of_isLocalRing BooleanWitness.boolean).toField
  exact not_isDomain_booleanWitness inferInstance

/-- **`BooleanWitness` is not finite**: `ℕ → 𝔽₂` is infinite. -/
theorem not_finite_booleanWitness : ¬ Finite BooleanWitness.{u} := fun _ =>
  have : Finite (ℕ → ZMod 2) := Finite.of_equiv _ Equiv.ulift
  not_finite (ℕ → ZMod 2)

/-- **`BooleanWitness` is not countable**: `ℕ → 𝔽₂` surjects onto `Set ℕ`, and `#(Set ℕ) = 2^ℵ₀ >
ℵ₀` by Cantor's theorem. -/
theorem not_countable_booleanWitness : ¬ Countable BooleanWitness.{u} := by
  classical
  intro h
  have h2 : Countable (ℕ → ZMod 2) := Countable.of_equiv _ Equiv.ulift
  have hs : Countable (Set ℕ) := by
    refine Function.Surjective.countable (f := fun g : ℕ → ZMod 2 => {n | g n = 1}) ?_
    intro s
    refine ⟨fun n => if n ∈ s then 1 else 0, ?_⟩
    ext n
    by_cases hn : n ∈ s <;> simp [hn]
  have h1 : Cardinal.mk (Set ℕ) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [Cardinal.mk_set, Cardinal.mk_nat] at h1
  exact absurd h1 (not_le.mpr (Cardinal.cantor _))

/-- The coordinate idempotents form an infinite family of nonzero orthogonal idempotents — the
direct refutation of `PROP_000039` ("no infinite set of orthogonal idempotents") on the
witness. -/
theorem booleanWitnessIdem_orthogonalIdempotents :
    OrthogonalIdempotents (booleanWitnessIdem.{u}) :=
  ⟨booleanWitnessIdem_isIdempotentElem, fun _ _ hij => booleanWitnessIdem_mul_eq_zero hij⟩

/-- **`BooleanWitness` is not a field** — it is not even a domain. -/
theorem not_isField_booleanWitness : ¬ IsField BooleanWitness.{u} := fun h => by
  let _ : Field BooleanWitness.{u} := h.toField
  exact not_isDomain_booleanWitness inferInstance

/-- **`BooleanWitness` is not simple**: a commutative simple ring is a field
(`isSimpleRing_iff_isField`). -/
theorem not_isSimpleRing_booleanWitness : ¬ IsSimpleRing BooleanWitness.{u} := fun h =>
  not_isField_booleanWitness ((isSimpleRing_iff_isField BooleanWitness.{u}).mp h)

/-- **`BooleanWitness` is not a (pre)valuation ring**: `e₀` and `e₁` are incomparable for
divisibility, since `e₀ * c = e₁` forces `e₁ = e₁ * e₁ = c * (e₀ * e₁) = 0`. -/
theorem not_preValuationRing_booleanWitness : ¬ PreValuationRing BooleanWitness.{u} := fun h => by
  obtain ⟨c, hc | hc⟩ := h.cond' (booleanWitnessIdem.{u} 0) (booleanWitnessIdem.{u} 1)
  · refine booleanWitnessIdem_ne_zero 1 ?_
    calc booleanWitnessIdem.{u} 1
        = booleanWitnessIdem.{u} 1 * booleanWitnessIdem.{u} 1 :=
          (booleanWitnessIdem_isIdempotentElem 1).symm
      _ = c * (booleanWitnessIdem.{u} 0 * booleanWitnessIdem.{u} 1) := by rw [← hc]; ring
      _ = 0 := by rw [booleanWitnessIdem_mul_eq_zero (by decide), mul_zero]
  · refine booleanWitnessIdem_ne_zero 0 ?_
    calc booleanWitnessIdem.{u} 0
        = booleanWitnessIdem.{u} 0 * booleanWitnessIdem.{u} 0 :=
          (booleanWitnessIdem_isIdempotentElem 0).symm
      _ = c * (booleanWitnessIdem.{u} 1 * booleanWitnessIdem.{u} 0) := by rw [← hc]; ring
      _ = 0 := by rw [booleanWitnessIdem_mul_eq_zero (by decide), mul_zero]

/-- The principal ideal generated by a coordinate idempotent is nonzero. -/
theorem booleanWitnessIdem_span_ne_bot (n : ℕ) :
    Ideal.span {booleanWitnessIdem.{u} n} ≠ ⊥ := fun h =>
  booleanWitnessIdem_ne_zero n (Ideal.span_singleton_eq_bot.mp h)

/-- **The principal ideals of distinct coordinate idempotents are incomparable**, so the ideal
lattice of `BooleanWitness` is not a chain (`PROP_000076`). -/
theorem booleanWitnessIdem_span_not_le {m n : ℕ} (hmn : m ≠ n) :
    ¬ (Ideal.span {booleanWitnessIdem.{u} m} ≤ Ideal.span {booleanWitnessIdem.{u} n}) := by
  intro hle
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self _))
  refine booleanWitnessIdem_ne_zero m ?_
  calc booleanWitnessIdem.{u} m
      = booleanWitnessIdem.{u} m * booleanWitnessIdem.{u} m :=
        (booleanWitnessIdem_isIdempotentElem m).symm
    _ = c * (booleanWitnessIdem.{u} n * booleanWitnessIdem.{u} m) := by rw [← hc]; ring
    _ = 0 := by rw [booleanWitnessIdem_mul_eq_zero (Ne.symm hmn), mul_zero]

/-- **The principal ideals of distinct coordinate idempotents meet in `⊥`**, so `BooleanWitness`
is not uniform (`PROP_000105`). -/
theorem booleanWitnessIdem_span_inf_eq_bot {m n : ℕ} (hmn : m ≠ n) :
    Ideal.span {booleanWitnessIdem.{u} m} ⊓ Ideal.span {booleanWitnessIdem.{u} n} = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hx.1
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hx.2
  have hxe : x * booleanWitnessIdem.{u} m = x := by
    rw [← ha, mul_assoc, booleanWitnessIdem_isIdempotentElem]
  have : x = 0 := by
    rw [← hxe, ← hb, mul_assoc, booleanWitnessIdem_mul_eq_zero (Ne.symm hmn), mul_zero]
  simp [this]

/-! ### Annihilators of the coordinate idempotents

`a * e_i = 0` is exactly "`a` vanishes in coordinate `i`", so the annihilator of
`{e_i : i ∈ s}` is the ideal of functions supported off `s`.  Taking `s = [n, ∞)` gives a strictly
**increasing** chain of annihilators, and `s = [0, n)` a strictly **decreasing** one — the two
refutations of the annihilator chain conditions (`PROP_000089`, `PROP_000090`). -/

/-- `a * e_i = 0` iff `a` vanishes in coordinate `i`. -/
theorem mul_booleanWitnessIdem_eq_zero_iff (a : BooleanWitness.{u}) (i : ℕ) :
    a * booleanWitnessIdem.{u} i = 0 ↔ a.down i = 0 := by
  constructor
  · intro h
    have := congrFun (congrArg ULift.down h) i
    simpa using this
  · intro h
    refine ULift.ext (funext fun j => ?_)
    change a.down j * (Pi.single i 1 : ℕ → ZMod 2) j = 0
    simp only [Pi.single_apply]
    rcases eq_or_ne j i with rfl | hj
    · simp [h]
    · simp [hj]

/-- The annihilator, as a *set*, of the family of coordinate idempotents indexed by `s`.  Written
in exactly the shape `PROP_000089`/`PROP_000090` demand of an annihilator. -/
def booleanWitnessAnn (s : Set ℕ) : Set BooleanWitness.{u} :=
  {a : BooleanWitness.{u} | ∀ x ∈ booleanWitnessIdem.{u} '' s, a * x = 0}

theorem mem_booleanWitnessAnn {s : Set ℕ} {a : BooleanWitness.{u}} :
    a ∈ booleanWitnessAnn.{u} s ↔ ∀ i ∈ s, a.down i = 0 := by
  constructor
  · intro h i hi
    exact (mul_booleanWitnessIdem_eq_zero_iff a i).mp (h _ ⟨i, hi, rfl⟩)
  · rintro h x ⟨i, hi, rfl⟩
    exact (mul_booleanWitnessIdem_eq_zero_iff a i).mpr (h i hi)

theorem booleanWitnessAnn_mono {s t : Set ℕ} (h : s ⊆ t) :
    booleanWitnessAnn.{u} t ⊆ booleanWitnessAnn.{u} s := fun _ ha =>
  mem_booleanWitnessAnn.mpr fun i hi => mem_booleanWitnessAnn.mp ha i (h hi)

theorem booleanWitnessIdem_mem_ann {s : Set ℕ} {n : ℕ} (h : n ∉ s) :
    booleanWitnessIdem.{u} n ∈ booleanWitnessAnn.{u} s :=
  mem_booleanWitnessAnn.mpr fun i hi => by
    have hne : i ≠ n := fun hc => h (hc ▸ hi)
    simp [hne]

theorem booleanWitnessIdem_notMem_ann {s : Set ℕ} {n : ℕ} (h : n ∈ s) :
    booleanWitnessIdem.{u} n ∉ booleanWitnessAnn.{u} s := fun hc => by
  have := mem_booleanWitnessAnn.mp hc n h
  simp at this

/-- The ideal of elements of `BooleanWitness` vanishing in coordinate `i` — the annihilator of the
single idempotent `e_i`. -/
def booleanWitnessCoord (i : ℕ) : Ideal BooleanWitness.{u} where
  carrier := {a : BooleanWitness.{u} | a.down i = 0}
  add_mem' ha hb := by simp_all [ULift.add_down]
  zero_mem' := rfl
  smul_mem' c a ha := by
    change (c * a).down i = 0
    simp_all [ULift.mul_down]

@[simp] theorem mem_booleanWitnessCoord {i : ℕ} {a : BooleanWitness.{u}} :
    a ∈ booleanWitnessCoord.{u} i ↔ a.down i = 0 := Iff.rfl

theorem booleanWitnessIdem_mem_coord {i n : ℕ} (h : n ≠ i) :
    booleanWitnessIdem.{u} n ∈ booleanWitnessCoord.{u} i := by
  simp [booleanWitnessCoord, booleanWitnessIdem, Ne.symm h]

theorem booleanWitnessIdem_notMem_coord (n : ℕ) :
    booleanWitnessIdem.{u} n ∉ booleanWitnessCoord.{u} n := by
  simp [booleanWitnessCoord, booleanWitnessIdem]

/-- `(e_i)` meets the annihilator of `e_i` in `⊥`: if `x = a * e_i` then `x * e_i = x`, while
`x ∈ booleanWitnessCoord i` says `x * e_i = 0`.  This is the disjointness that makes the coordinate
idempotents an infinite **independent** family (`PROP_000085`). -/
theorem booleanWitnessIdem_span_inf_coord_eq_bot (i : ℕ) :
    Ideal.span {booleanWitnessIdem.{u} i} ⊓ booleanWitnessCoord.{u} i = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hx.1
  have h1 : x * booleanWitnessIdem.{u} i = x := by
    rw [← ha, mul_assoc, booleanWitnessIdem_isIdempotentElem]
  have h2 : x * booleanWitnessIdem.{u} i = 0 :=
    (mul_booleanWitnessIdem_eq_zero_iff x i).mpr (mem_booleanWitnessCoord.mp hx.2)
  have hx0 : x = 0 := by rw [← h1, h2]
  simp [hx0]

/-! ### The Jacobson radical of a Boolean ring is `⊥`

If `x ∈ J(R)` then `1 - x` is a unit, and `(1 - x) * x = x - x² = 0` in a Boolean ring, so `x = 0`.
Consequently `R ⧸ J(R) ≅ R`, and every "`R ⧸ J(R)` is Artinian / simple"-flavoured property
(`PROP_000020`, `PROP_000024`, `PROP_000029`, `PROP_000030`, `PROP_000082`) fails on
`BooleanWitness` for exactly the same reason the ungraded version does. -/

/-- **A Boolean ring is semiprimitive**: `J(R) = ⊥`. -/
theorem jacobson_eq_bot_of_boolean {R : Type u} [CommRing R] (h : ∀ a : R, a * a = a) :
    Ring.jacobson R = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  have h1 : IsUnit (x * (-1) + 1) := Ring.mem_jacobson_iff.mp hx (-1)
  have h3 : x * (-1) + 1 = 1 - x := by ring
  rw [h3] at h1
  have h2 : (1 - x) * x = 0 := by
    have hx2 := h x
    linear_combination -hx2
  simpa using h1.mul_right_eq_zero.mp h2

/-- `BooleanWitness ⧸ J` is `BooleanWitness` itself, since `J = ⊥`. -/
noncomputable def booleanWitnessQuotJacobsonEquiv :
    (BooleanWitness.{u} ⧸ Ring.jacobson BooleanWitness.{u}) ≃+* BooleanWitness.{u} :=
  (Ideal.quotEquivOfEq (jacobson_eq_bot_of_boolean BooleanWitness.boolean)).trans
    (RingEquiv.quotientBot _)

/-- **`BooleanWitness ⧸ J` is not Artinian** — it *is* `BooleanWitness`. -/
theorem not_isArtinianRing_quot_jacobson_booleanWitness :
    ¬ IsArtinianRing (BooleanWitness.{u} ⧸ Ring.jacobson BooleanWitness.{u}) := fun _ =>
  not_isArtinianRing_booleanWitness
    (RingEquiv.isArtinianRing booleanWitnessQuotJacobsonEquiv.{u})

/-- **`BooleanWitness ⧸ J` is not simple** — it *is* `BooleanWitness`. -/
theorem not_isSimpleRing_quot_jacobson_booleanWitness :
    ¬ IsSimpleRing (BooleanWitness.{u} ⧸ Ring.jacobson BooleanWitness.{u}) := fun h =>
  not_isSimpleRing_booleanWitness
    (IsSimpleRing.of_ringEquiv booleanWitnessQuotJacobsonEquiv.{u} h)

/-- For a field, `K ⧸ J(K) ≅ K` is simple — the positive half of the `PROP_000029`/`PROP_000030`
refutations. -/
theorem isSimpleRing_quot_jacobson_of_isField (K : Type u) [CommRing K] (hK : IsField K) :
    IsSimpleRing (K ⧸ Ring.jacobson K) := by
  let _ : Field K := hK.toField
  have hj : Ring.jacobson K = ⊥ := IsSemisimpleModule.jacobson_eq_bot K K
  exact IsSimpleRing.of_ringEquiv
    ((RingEquiv.quotientBot K).symm.trans (Ideal.quotEquivOfEq hj.symm)) inferInstance

/-! ### A strictly increasing chain of **principal** ideals

`t_n`, the indicator of `[0, n)`, is idempotent and `t_m * t_n = t_m` for `m ≤ n`, so the principal
ideals `(t_n)` form a strictly increasing chain.  This refutes ACCP (`PROP_000088`) — and it is the
sharpest form of "`BooleanWitness` is not Noetherian", since the chain consists of *principal*
ideals. -/

/-- The truncation idempotent of `BooleanWitness`: the indicator of `[0, n)`. -/
def booleanWitnessTrunc (n : ℕ) : BooleanWitness.{u} :=
  ULift.up (fun i => if i < n then 1 else 0)

@[simp] theorem booleanWitnessTrunc_down (n i : ℕ) :
    (booleanWitnessTrunc.{u} n).down i = if i < n then (1 : ZMod 2) else 0 := rfl

theorem booleanWitnessTrunc_mul_of_le {m n : ℕ} (h : m ≤ n) :
    booleanWitnessTrunc.{u} m * booleanWitnessTrunc.{u} n = booleanWitnessTrunc.{u} m := by
  refine ULift.ext (funext fun i => ?_)
  change (if i < m then (1 : ZMod 2) else 0) * (if i < n then (1 : ZMod 2) else 0)
      = if i < m then (1 : ZMod 2) else 0
  by_cases hi : i < m
  · have : i < n := lt_of_lt_of_le hi h
    simp [hi, this]
  · simp [hi]

theorem booleanWitnessTrunc_span_le {m n : ℕ} (h : m ≤ n) :
    Ideal.span {booleanWitnessTrunc.{u} m} ≤ Ideal.span {booleanWitnessTrunc.{u} n} :=
  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (Ideal.mem_span_singleton'.mpr ⟨booleanWitnessTrunc.{u} m, booleanWitnessTrunc_mul_of_le h⟩))

theorem booleanWitnessTrunc_span_ne (n : ℕ) :
    Ideal.span {booleanWitnessTrunc.{u} n} ≠ Ideal.span {booleanWitnessTrunc.{u} (n + 1)} := by
  intro hc
  have hmem : booleanWitnessTrunc.{u} (n + 1) ∈ Ideal.span {booleanWitnessTrunc.{u} n} := by
    rw [hc]; exact Ideal.mem_span_singleton_self _
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
  have := congrFun (congrArg ULift.down ha) n
  simp at this

/-- The coordinate ideals cut out `⊥`: an element vanishing in every coordinate is `0`. -/
theorem iInf_booleanWitnessCoord : (⨅ i : ℕ, booleanWitnessCoord.{u} i) = ⊥ := by
  refine le_antisymm (fun a ha => ?_) bot_le
  have h : ∀ i, a.down i = 0 := fun i => Submodule.mem_iInf _ |>.mp ha i
  have : a = 0 := ULift.ext (funext h)
  simp [this]

end DartLean
