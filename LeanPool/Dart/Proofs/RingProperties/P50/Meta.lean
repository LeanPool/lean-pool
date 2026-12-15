/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingMetaProperty
public import LeanPool.Dart.Proofs.RingProperties.P50.Def
public import LeanPool.Dart.Proofs.Radicals.JacobsonQuotient
public import LeanPool.Dart.Proofs.Regular.MatrixSemiregular
public import LeanPool.Dart.Proofs.Products.PiIdealLattice
public import LeanPool.Dart.Proofs.PowerSeries.PowerSeriesRegular

/-! # Metaproperties of `P50` (semiregular rings)

DART records `MP1` (Morita invariance), `MP2` (matrix rings) and `MP8` (full-idempotent
corners); all three are proved here, together with the stronger unconditional `MP7`.

`MP7`/`MP8` come from Nicholson's elementwise criterion (below), `MP2` from the Peirce-corner
induction of `DartLean/Slop/Regular/MatrixSemiregular.lean`, and `MP1` is then free from `MP2` +
    `MP8`
via `MP1_of_MP2_and_MP8` — no `IsMoritaEquivalent` theory is
needed anywhere.

The corner metaproperties run entirely through Nicholson's elementwise criterion
`IsSemiregularRing`
(`DartLean/Slop/Regular/Semiregular.lean`), in both directions:

* `isSemiregularRing_of_p50` — the `P50 ⟹ (2′)` half of Nicholson–Yousif's Lemma B.40, whose
  delicate step (`exists_isIdempotentElem_mem_span_of_lift`) conjugates an arbitrary lift of an
  idempotent into the principal left ideal it has to live in;
* `IsSemiregularRing.corner` — the criterion restricts to `eRe` in three lines, because the
  witness `g ∈ R q` for `q ∈ eRe` automatically satisfies `g e = g`, so `e g` is already an
  idempotent of `eRe` doing the job;
* `p50_of_isSemiregularRing` — Lemma B.40's other half, already in the repository.

Note this needs neither `hfull` nor any Morita machinery; in particular it does *not* factor
through `P47`'s own corner metaproperty (corners of exchange rings are exchange), which says
nothing about the two extra ingredients semiregularity needs. -/

@[expose] public section

namespace DartLean



/-- **A corner `eRe` of a semiregular ring is semiregular**, for an *arbitrary* idempotent `e`.

Transfer through Nicholson's elementwise criterion: `isSemiregularRing_of_p50` converts `P50 R`
into the criterion, `IsSemiregularRing.corner` restricts it to `eRe`, and
`p50_of_isSemiregularRing` converts back.  DART records only the weaker `MP8`. -/
@[dart_metaproperty]
theorem MP7_P50 : MP7 P50 := by
  dsimp [MP7, P50, RingProperty.left]
  intro R _ e idem hR
  exact p50_of_isSemiregularRing ((isSemiregularRing_of_p50 hR).corner idem)

/-- **Semiregularity passes to matrix rings `M_n(R)`, `n > 0`.**

`P50.matrix` (`DartLean/Slop/Regular/MatrixSemiregular.lean`): a Peirce-corner induction on `n`,
    exactly
the shape of Han–Nicholson's argument for clean rings in `DartLean/Slop/Regular/CleanMatrix.lean`.
    The
new ingredient is `p50_of_corners` — semiregularity glues across two complementary corners once
the radical quotient is known to be von Neumann regular, which for `Mₙ(R)` is free from
`MP2_P14` and `Mₙ(R) ⧸ J(Mₙ(R)) ≅ Mₙ(R ⧸ J(R))`. -/
@[dart_metaproperty]
theorem MP2_P50 : MP2 P50 := by
  dsimp [MP2, RingProperty.left]
  intro R _ n hn hR
  exact P50.matrix hR n hn

/-! ## Products (`MP5`/`MP6`) — **TRUE, and true for arbitrary products**

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000050`). -/

/-- **An arbitrary product of semiregular rings is semiregular.**

Both halves of `P50 = lift/rad ∧ (R ⧸ J) von Neumann regular` are purely coordinatewise, and the
one global input — `J(∏ᵢ Rᵢ) = ∏ᵢ J(Rᵢ)` — is available with **no finiteness hypothesis**
(`PiIdeal.jacobson_pi`), together with the induced
`(∏ᵢRᵢ) ⧸ J ≃+* ∏ᵢ (Rᵢ ⧸ J(Rᵢ))` (`PiIdeal.piQuotJacobsonEquiv`):

* **lift/rad**: `x·x - x ∈ J(∏Rᵢ)` means `xᵢ·xᵢ - xᵢ ∈ J(Rᵢ)` in every coordinate, so each factor
  produces an idempotent `eᵢ` congruent to `xᵢ`; the tuple `(eᵢ)ᵢ` is idempotent and congruent to
  `x` mod `J`.  This is the same levelwise idempotent-lifting mechanism used for `P26`.
* **von Neumann regularity**: `x = x·y·x` is solved independently in each coordinate, so the
  property transfers to arbitrary products for the same reason the Ore condition does
  (`DartLean/Slop/Products/PiOre.lean`) — a purely coordinatewise-witnessed condition, no uniform
    bound to
  keep, only `Classical.choice`.

Contrast the chain-condition neighbours (`P20`, `P82`, `P21` and `P22`), where
`MP5` holds but `MP6` fails because a *bound* — a nilpotency index — has to be uniform across
coordinates. -/
@[dart_metaproperty]
theorem MP6_P50 : MP6.{u} P50 := by
  classical
  dsimp [MP6, P50, RingProperty.left]
  intro ι _ R _ h
  refine ⟨?_, ?_⟩
  · rw [P50.liftRad_iff]
    intro x hx
    rw [PiIdeal.jacobson_pi, Ideal.mem_pi] at hx
    have hxi : ∀ i, x i * x i - x i ∈ Ring.jacobson (R i) := fun i => by simpa using hx i
    choose e he hem using fun i => (P50.liftRad_iff.mp (h i).1) (x i) (hxi i)
    refine ⟨e, funext fun i => he i, ?_⟩
    rw [PiIdeal.jacobson_pi]
    exact (Ideal.mem_pi _ _).mpr fun i => by simpa using hem i
  · have hreg : IsVonNeumannRegular (∀ i, (R i ⧸ Ring.jacobson (R i))) := by
      intro x
      choose y hy using fun i => (h i).2 (x i)
      exact ⟨y, funext hy⟩
    exact P14.well_defined PiIdeal.piQuotJacobsonEquiv.symm hreg

/-! ## Quotients (`MP4`) -/

/-- **Quotients of a semiregular ring are semiregular.**  DART-unrecorded (`METAPROP_000004` has
no record for `PROP_000050`).

Neither conjunct of `P50 = ` "idempotents lift mod `J(R)`" `∧` "`R ⧸ J(R)` von Neumann regular"
transfers along a surjection on its own: `J(S)` can be strictly larger than `f(J(R))` (the
`ℚ[X₀, X₁, …] ↠ ℚ[x]_(x)` example in `DartLean/Slop/Radicals/JacobsonQuotient.lean`, which is
    exactly what
refutes `MP4` for `P21`/`P22`/`P26`/`P97`/`P128`).  What *does* transfer, by inspection, is
Nicholson's **elementwise** criterion `IsSemiregularRing`
(`DartLean/Slop/Regular/Semiregular.lean`): "for every `x` there is an idempotent `e ∈ Rx` with
`x(1 - e) ∈ J(R)`".  Both clauses are positive statements about a witness, and `f(J(R)) ⊆ J(S)`
is hypothesis-free (`JacobsonQuotient.map_jacobson_le`), so pushing the witness forward works —
`JacobsonQuotient.isSemiregularRing`, established in the `MP3`/`MP4` toolkit.

The properness hypothesis `I ≠ ⊤` is never used: the statement holds for every surjective ring
hom, the zero ring included (it is semiregular).  Nicholson, *Semiregular modules and rings*,
Canad. J. Math. **28** (1976) 1105–1120. -/
@[dart_metaproperty]
theorem MP4_P50 : MP4 P50 := by
  dsimp [MP4, P50, RingProperty.left]
  intro R _ I _ hR
  have : RingHomSurjective I.ringCon.mk' := ⟨I.ringCon.mk'_surjective⟩
  exact p50_of_isSemiregularRing
    (JacobsonQuotient.isSemiregularRing I.ringCon.mk' (isSemiregularRing_of_p50 hR))

/-! ### Power series rings (`MP14`) — **TRUE**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000050`).

`P50` is *by definition* a statement about `R ⧸ J(R)` plus lifting of idempotents modulo `J(R)`,
and `R⟦X⟧` is the archetypal ring for which both halves are inherited from `R`:

* `R⟦X⟧ ⧸ J(R⟦X⟧) ≅ R ⧸ J(R)` (`powerSeriesQuotJacobsonEquiv`, from
  `mem_jacobson_powerSeries_iff : f ∈ J(R⟦X⟧) ↔ constantCoeff f ∈ J(R)`), so the von Neumann
  regular conjunct transports along a ring isomorphism;
* idempotents lift modulo `J(R⟦X⟧)` with no work: lift the constant coefficient in `R` and apply
  the ring-hom section `C : R →+* R⟦X⟧`.

Nicholson's definition of a semiregular ring (*Lifting idempotents and exchange rings*, Trans.
Amer. Math. Soc. **229** (1977) 269–278, p. 271; also *Semiregular modules and rings*,
Canad. J. Math. **28** (1976) 1105–1120) is exactly this pair of conditions, so the statement
"`R` semiregular ⟹ `R⟦X⟧` semiregular" is
classical.  Contrast `MP12 P50`, DART-recorded **false**: `J(R[X])` is *nil* (Amitsur), so
`R[X] ⧸ J(R[X])` is not the quotient of `R` and nothing transports.

Note the argument never uses `Nontrivial` and never uses regularity of `R` itself — only of
`R ⧸ J(R)`. -/

open PowerSeries in
/-- **Power series rings over a semiregular ring are semiregular.** -/
@[dart_metaproperty]
theorem MP14_P50 : MP14 P50 := by
  dsimp [MP14, P50, RingProperty.left]
  intro R _ hR
  obtain ⟨hlift, hreg⟩ := hR
  refine ⟨?_, P14.well_defined powerSeriesQuotJacobsonEquiv.symm hreg⟩
  rw [P50.liftRad_iff] at hlift ⊢
  intro x hx
  have hx0 : constantCoeff x * constantCoeff x - constantCoeff x ∈ Ring.jacobson R := by
    have h := mem_jacobson_powerSeries_iff.mp hx
    simpa using h
  obtain ⟨e, he, hem⟩ := hlift _ hx0
  refine ⟨C e, by rw [← map_mul, he], ?_⟩
  rw [mem_jacobson_powerSeries_iff]
  simpa using hem

open AdicCompletion in
/-- **`MP13` (adic completion) holds for `P50`** (semiregular), DART-unrecorded.
`ker (R̂ → R ⧸ I) ⊆ J(R̂)` gives `R̂ ⧸ J(R̂) ≃+* (R ⧸ I) ⧸ J(R ⧸ I)`
(`NCAdicCompletion.quotJacobsonEquiv`); `R ⧸ I` is semiregular (`MP4_P50`), so the von Neumann
regular part transfers, and an idempotent of `R̂ ⧸ J(R̂)` lifts first to `R ⧸ I` and then to `R̂`
(`NCAdicCompletion.exists_isIdempotentElem_evalOneRingHom_eq`). -/
@[dart_metaproperty]
theorem MP13_P50.{u} : MP13.{u} P50 := by
  intro R _ I _ hI hR
  have hQ : P50.left (R ⧸ I) := NCAdicCompletion.left_quotient_of_MP4 MP4_P50 I hI hR
  set Φ := NCAdicCompletion.quotJacobsonEquiv I
  have hΦ : ∀ y : NCAdicCompletion I R, Φ (Ideal.Quotient.mk _ y) =
      Ideal.Quotient.mk _ (NCAdicCompletion.evalOneRingHom I y) := fun y => rfl
  refine ⟨fun x hx => ?_, P14.well_defined Φ.symm hQ.2⟩
  have hx' : IsIdempotentElem
      (Ideal.Quotient.mk (Ring.jacobson (R ⧸ I)) (NCAdicCompletion.evalOneRingHom I x)) := by
    rw [← hΦ]; exact hx.map Φ
  obtain ⟨f, hf, hfx⟩ := hQ.1 _ hx'
  obtain ⟨e, he, hee⟩ := NCAdicCompletion.exists_isIdempotentElem_evalOneRingHom_eq I hf
  refine ⟨e, he, Φ.injective ?_⟩
  rw [hΦ, hΦ, hee, hfx]

section MP16

local notation "X" => FreeRing.of

open scoped Classical in
/-- **Equational class** (`MP16`): `P50` is the class of nontrivial rings satisfying one
equation system (variables numbered in order of quantification, `X 0` outermost): for every `b`
there are `y` and an idempotent `e` with `b - byb ∈ J(R)` and `e - by ∈ J(R)`, membership
`d ∈ J(R)` being encoded as `∀ r, 1 + r d` is a unit. An idempotent `xBar` of `R/J` lifts to
`e + e x (1 - e)`. -/
@[dart_metaproperty]
theorem MP16_P50 : MP16 P50 := by
  refine ⟨{.all (.ex (.ex (.all (.ex (.ex (.eqs {X 2 * X 2 - X 2,
    (1 + X 3 * (X 0 - X 0 * X 1 * X 0)) * X 4 - 1, X 4 * (1 + X 3 * (X 0 - X 0 * X 1 * X 0)) - 1,
    (1 + X 3 * (X 2 - X 0 * X 1)) * X 5 - 1, X 5 * (1 + X 3 * (X 2 - X 0 * X 1)) - 1}))))))},
    fun {R} _ _ ↦ ?_⟩
  let q := Ideal.Quotient.mk (Ring.jacobson R)
  have key : P50.left R ↔
      ∀ b : R, ∃ y e, e * e = e ∧ b - b * y * b ∈ Ring.jacobson R ∧ e - b * y ∈ Ring.jacobson R :=
        by
    change (P50.LiftRad R ∧ P14 (R ⧸ Ring.jacobson R)) ↔ _
    refine ⟨fun ⟨hl, hr⟩ b ↦ ?_, fun h ↦ ⟨fun x hx ↦ ?_, fun x ↦ ?_⟩⟩
    · have hr' : ∀ x : R ⧸ Ring.jacobson R, ∃ y, x = x * y * x := hr
      obtain ⟨y, hy⟩ := hr' (q b)
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hidem : IsIdempotentElem (q (b * y)) := by
        change q (b * y) * q (b * y) = q (b * y)
        rw [map_mul, ← mul_assoc, ← hy]
      obtain ⟨e, he, hee⟩ := hl (b * y) hidem
      exact ⟨y, e, he, Ideal.Quotient.eq.mp (by simpa [q] using hy), Ideal.Quotient.eq.mp hee⟩
    · obtain ⟨y, e, he, hb, hey⟩ := h x
      have hxyx : q x * q y * q x = q x := by
        have := Ideal.Quotient.eq.mpr hb
        rw [map_mul, map_mul] at this
        exact this.symm
      have hxx : q x * q x = q x := hx
      have he' : q e = q x * q y := by rw [Ideal.Quotient.eq.mpr hey, map_mul]
      refine ⟨e + e * x * (1 - e), ?_, ?_⟩
      · have h0 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
        change (e + e * x * (1 - e)) * (e + e * x * (1 - e)) = e + e * x * (1 - e)
        calc (e + e * x * (1 - e)) * (e + e * x * (1 - e))
            = e * e + e * e * x * (1 - e) + e * x * ((1 - e) * e)
              + e * x * ((1 - e) * e) * x * (1 - e) := by noncomm_ring
          _ = e + e * x * (1 - e) := by rw [he, h0]; noncomm_ring
      · rw [map_add, map_mul, map_mul, map_sub, map_one, he', hxyx, mul_sub, mul_one, ← mul_assoc,
          hxx]
        abel
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, e, -, hb, -⟩ := h a
      exact ⟨q y, by simpa [q] using Ideal.Quotient.eq.mpr hb⟩
  simp only [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left, isUnit_iff_exists] at key
  have key' : P50.left R ↔ ∀ b : R, ∃ y e, ∀ r : R, e * e = e ∧
      ∃ w, (1 + r * (b - b * y * b)) * w = 1 ∧ w * (1 + r * (b - b * y * b)) = 1 ∧
        ∃ v, (1 + r * (e - b * y)) * v = 1 ∧ v * (1 + r * (e - b * y)) = 1 := by
    rw [key]
    refine forall_congr' fun b ↦ exists_congr fun y ↦ exists_congr fun e ↦
      ⟨fun ⟨he, h1, h2⟩ r ↦ ?_, fun h ↦ ⟨(h 0).1, fun r ↦ ?_, fun r ↦ ?_⟩⟩
    · obtain ⟨w, hw⟩ := h1 r
      obtain ⟨v, hv⟩ := h2 r
      exact ⟨he, w, hw.1, hw.2, v, hv⟩
    · obtain ⟨-, w, h1, h2, -⟩ := h r
      exact ⟨w, h1, h2⟩
    · obtain ⟨-, -, -, -, v, hv⟩ := h r
      exact ⟨v, hv⟩
  simpa [EquationSystem.Realize, Fin.snoc, sub_eq_zero] using key'

end MP16

end DartLean
