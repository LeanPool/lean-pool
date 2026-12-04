/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingMetaProperty
public import LeanPool.Dart.Proofs.RingProperties.P25.Def
public import LeanPool.Dart.Proofs.RingProperties.P24.Meta
public import LeanPool.Dart.Proofs.RingProperties.P50.Meta
public import LeanPool.Dart.Proofs.RingTheorems.T102
public import LeanPool.Dart.Proofs.Regular.MatrixSemipotent
public import LeanPool.Dart.Proofs.RingProperties.P26.Meta

/-! # Metaproperties of `P25` (semiperfect rings: `P24 R ∧ LiftRad R`, i.e. `R ⧸ Ring.jacobson R`
Artinian and idempotents of `R ⧸ Ring.jacobson R` lift to `R`)

DART records `MP1` (Morita invariance), `MP2` (matrix rings) and `MP8` (full-idempotent
corners). `MP2` is proved *directly* (see `MP2_P25`, via semipotence and Nicholson's lifting
theorem), and `MP1` is then free from `MP2` + `MP8` through `DartLean.Morita`'s
`MP1_of_MP2_and_MP8`. `MP8` is proved here in the stronger, unconditional form `MP7` (the
corner `eRe` for an *arbitrary* idempotent `e`, full or not), with `MP8` following for free via the
generic `MP8_of_MP7` bridge.

## `MP7_P25`

* **`P24` half.** Reused directly from `MP7_P24`
  (`DartLean/Slop/RingProperties/P24/Meta.lean`): `R ⧸ J(R)` Artinian ⟹ semisimple ⟹ any-idempotent
  corner `ē (R ⧸ J(R)) ē` semisimple (`Corner.isSemisimpleRing`) ⟹ transport back across
  `Corner.quotJacobsonEquiv : eRe ⧸ J(eRe) ≃+* ē (R ⧸ J(R)) ē` ⟹ Artinian. No fullness needed.
* **`LiftRad` half.** Routed through semiregularity, where the lifting problem has a clean
  elementwise solution.  `T102` (`LOG_000102`) upgrades `P25 R` to `P50 R` (`R ⧸ J(R)` Artinian
  and semiprimitive, hence semisimple, hence von Neumann regular), `MP7_P50`
  (`DartLean/Slop/RingProperties/P50/Meta.lean`) restricts semiregularity to `eRe` via Nicholson's
  elementwise criterion, and its lift/rad conjunct is exactly what is wanted — `P50.LiftRad` and
  `P25.LiftRad` are the same statement, restated in each `Def.lean` only for self-containment.
  Note this does *not* need `P24 (eRe)` as an input, so the two halves stay independent. -/

@[expose] public section

universe u

namespace DartLean



/-- **A semiperfect ring is semipotent (`I₀`).** Nicholson's criterion `IsSemiregularRing`
(available because `T102` upgrades `P25` to `P50`) supplies, for each `x`, an idempotent
`e ∈ R x` with `x (1 - e) ∈ J(R)`; if `x ∉ J(R)` that idempotent cannot be `0`. -/
theorem isSemipotentRing_of_p25 {R : Type*} [Ring R] (hR : P25 R) : IsSemipotentRing R := by
  intro x hx
  obtain ⟨e, he, hemem, hsmall⟩ := isSemiregularRing_of_p50 (T102 hR) x
  refine ⟨e, he, hemem, ?_⟩
  rintro rfl
  exact hx (by simpa using hsmall)

/-- **Semiperfectness passes to matrix rings `Mₙ(R)`, `n > 0`.**

Proved directly (no Morita machinery), in the two halves DART's `PROP_000025` is built from:

* **`P24` half** — reused verbatim from `MP2_P24`, which runs through
  `matrixQuotJacobsonEquiv : Mₙ(R) ⧸ J(Mₙ(R)) ≃+* Mₙ(R ⧸ J(R))` and semisimplicity of a matrix ring
  over a semisimple ring.
* **`LiftRad` half** — `R` is semipotent (`isSemipotentRing_of_p25`), semipotence passes to `Mₙ(R)`
  by the elementary row-supported-idempotent construction `isSemipotentRing_matrix`
  (`DartLean/Slop/Regular/MatrixSemipotent.lean`), and Nicholson's lifting theorem
  `idempotentsLiftModJacobson_of_isSemipotentRing` turns semipotence plus the Artinian radical
  quotient just obtained into idempotent lifting modulo `J(Mₙ(R))`.

This is the classical fact that `Mₙ(R)` is semiperfect whenever `R` is (Lam, *FCNR*, §23; Anderson–
Fuller, *Rings and Categories of Modules*, §27), obtained here without leaving elementwise ring
theory. -/
@[dart_metaproperty]
theorem MP2_P25 : MP2 P25 := by
  dsimp [MP2, P25, RingProperty.left]
  intro R _ n hn hR
  have hart : IsArtinianRing
      (Matrix (Fin n) (Fin n) R ⧸ Ring.jacobson (Matrix (Fin n) (Fin n) R)) :=
    MP2_P24 n hn hR.1
  refine ⟨hart, ?_⟩
  have hpot : IsSemipotentRing (Matrix (Fin n) (Fin n) R) :=
    isSemipotentRing_matrix (isSemipotentRing_of_p25 hR)
  exact idempotentsLiftModJacobson_iff.mp
    (idempotentsLiftModJacobson_of_isSemipotentRing hpot hart)

/-- **The corner `eRe` for an *arbitrary* idempotent `e`.** The `P24` half is `MP7_P24`; the
`LiftRad` half comes from `MP7_P50` applied to `T102 hR` — see the module docstring.  DART
records only the weaker `MP8`. -/
@[dart_metaproperty]
theorem MP7_P25 : MP7 P25 := by
  dsimp [MP7, P25, RingProperty.left]
  intro R _ e idem hR
  exact ⟨MP7_P24 idem hR.1, (MP7_P50 idem (T102 hR)).1⟩

/-! ### Products (`MP5` true, `MP6` false)

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000025`).

`P25 = P24 ∧ LiftRad` splits cleanly along its two conjuncts, and the two halves behave
differently under *infinite* products:

* `LiftRad` is stable under **arbitrary** products (`P25.liftRad_pi` below, the `LiftRad`
  restatement of `MP6_P26`), because `Ring.jacobson (∏ R i) = ∏ Ring.jacobson (R i)` needs no
  finiteness (`PiIdeal.jacobson_pi`);
* `P24` is stable only under **finite** products (`MP5_P24`; `not_MP6_P24`).

So `MP5` holds and `MP6` fails, with the same witness that kills `P24`. -/

/-- **`LiftRad` is stable under arbitrary products.**  An idempotent of `(∏ R i) ⧸ J` is a tuple of
idempotents of the `R i ⧸ J(R i)` (`PiIdeal.piQuotJacobsonEquiv`); lift coordinatewise. -/
theorem P25.liftRad_pi {ι : Type u} [Nonempty ι] (R : ι → Type u) [∀ i, Ring (R i)]
    (hR : ∀ i, P25.LiftRad (R i)) : P25.LiftRad (∀ i, R i) := by
  intro x hx
  have h26 : ∀ i, P26.left (R i) := by
    intro i e' he'
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective e'
    obtain ⟨e, he, hez⟩ := hR i z he'
    exact ⟨e, he, hez⟩
  obtain ⟨e, he, hex⟩ := MP6_P26 R h26 _ hx
  exact ⟨e, he, hex⟩

/-- **Finite products — TRUE.**  Both halves of "semiperfect" survive: `MP5_P24` for the
semilocal half, `P25.liftRad_pi` (which is even true for infinite products) for the lift/rad
half. -/
@[dart_metaproperty]
theorem MP5_P25 : MP5.{u} P25 := by
  dsimp [MP5, P25, RingProperty.left]
  intro ι _ _ R _ hR
  exact ⟨MP5_P24 R (fun i => (hR i).1), P25.liftRad_pi R (fun i => (hR i).2)⟩

/-- **Quotient rings** (`MP4`).  DART-unrecorded (`METAPROP_000004` has no record for
`PROP_000025`).

**Semiperfect passes to quotients** (Anderson–Fuller, *Rings and Categories of Modules*, 27.?; the
statement is classical).  The two halves are handled completely differently:

* The `P24` half is `MP4_P24` verbatim.
* The `LiftRad` half does **not** transfer directly — "idempotents lift modulo `J`" is not
  preserved by quotients in general (see `P26`'s `Meta.lean`, where `MP4 P26` is refuted).  What
  saves it here is that a semiperfect ring is *semiregular* (`T102`), and semiregularity has
  Nicholson's **elementwise** criterion (`IsSemiregularRing`,
    `DartLean/Slop/Regular/Semiregular.lean`):
  for every `x` there is an idempotent `e ∈ R x` with `x (1 - e) ∈ J(R)`.  That form is visibly
  stable under a surjection `f` (`JacobsonQuotient.isSemiregularRing`: take `f e ∈ S (f x)` and use
  `f(J(R)) ⊆ J(S)`), and semiregularity gives back `LiftRad`
  (`liftRad_of_isSemiregularRing`).

So the failure of `MP4` for the lift/rad conjunct alone is repaired by the semilocal conjunct,
exactly as in the classical proof (which goes through orthogonal local idempotents instead).

`MP4`'s hypothesis `I ≠ ⊤` is not needed. -/
@[dart_metaproperty]
theorem MP4_P25 : MP4 P25 := by
  intro R _ I hI hR
  have hR' : P25.left R := hR
  have : RingHomSurjective I.ringCon.mk' := ⟨I.ringCon.mk'_surjective⟩
  have hsemireg : IsSemiregularRing R := isSemiregularRing_of_p50 (T102 hR')
  refine ⟨MP4_P24 I hI hR'.1, ?_⟩
  exact liftRad_of_isSemiregularRing
    (JacobsonQuotient.isSemiregularRing I.ringCon.mk' hsemireg)

/-! ### Power series rings (`MP14`) — **TRUE**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000025`).

`P25` is literally "`P24` (a condition on `R ⧸ J(R)`) **and** idempotents lift modulo `J(R)`",
and `R⟦X⟧` inherits both halves for free:

* `MP14_P24` for the semilocal conjunct, via `powerSeriesQuotJacobsonEquiv`
  (`R⟦X⟧ ⧸ J(R⟦X⟧) ≅ R ⧸ J(R)`);
* the lift/rad conjunct because `constantCoeff : R⟦X⟧ →+* R` has the ring-hom **section**
  `C : R →+* R⟦X⟧`, so an idempotent lifted in `R` is carried straight back up; this is exactly
  the situation of Nicholson's lifting theorem (*Lifting idempotents and exchange rings*, Trans.
  Amer. Math. Soc. **229** (1977) 269–278, Prop. 1.5, with the p. 271 remark that `J(R)` may be
  replaced by any ideal `A ⊆ J(R)` — here `A = (X) = ker (constantCoeff)`).

The proof of the second conjunct is verbatim the `MP14_P50` argument (`P25.LiftRad` and
`P50.LiftRad` are the same predicate, restated independently in each `Def.lean`).

So `R⟦X⟧` is semiperfect whenever `R` is (Nicholson op. cit.; also Han–Nicholson, *Extensions of
clean rings*, Comm. Algebra **29** (2001) 2589–2595).  Contrast `MP12 P25`, DART-recorded
**false**: `J(R[X])` is nil (Amitsur), so no such quotient identification exists for polynomials. -/
open PowerSeries in
@[dart_metaproperty]
theorem MP14_P25 : MP14 P25 := by
  dsimp [MP14, P25, RingProperty.left]
  intro R _ hR
  obtain ⟨h24, hlift⟩ := hR
  refine ⟨MP14_P24 h24, ?_⟩
  rw [P25.liftRad_iff] at hlift ⊢
  intro x hx
  have hx0 : constantCoeff x * constantCoeff x - constantCoeff x ∈ Ring.jacobson R := by
    have h := mem_jacobson_powerSeries_iff.mp hx
    simpa using h
  obtain ⟨e, he, hem⟩ := hlift _ hx0
  refine ⟨C e, by rw [← map_mul, he], ?_⟩
  rw [mem_jacobson_powerSeries_iff]
  simpa using hem

/-! ### `MP13` (adic completion) is **TRUE** for `P25` -/

/-- **`MP13` is TRUE for `P25` (semiperfect).**  DART-unrecorded.  `R̂` is semilocal
(`MP13_P24`).  For lifting: `R̂ ⧸ J(R̂) ≃+* (R ⧸ I) ⧸ J(R ⧸ I)`
(`NCAdicCompletion.quotJacobsonEquiv`), idempotents of the latter lift to `R ⧸ I`
(semiperfect by `MP4_P25`), and idempotents of `R ⧸ I` lift to `R̂`
(`NCAdicCompletion.exists_isIdempotentElem_evalOneRingHom_eq`: step by step through the
square-zero kernels of the tower). -/
@[dart_metaproperty]
theorem MP13_P25 : MP13 P25 := by
  intro R _ I _ hI hR
  obtain ⟨-, hQlift⟩ : P25.left (R ⧸ I) :=
    NCAdicCompletion.left_quotient_of_MP4 MP4_P25 I hI hR
  refine ⟨MP13_P24 I hI hR.1, ?_⟩
  intro x hx
  set φ := NCAdicCompletion.quotJacobsonEquiv I
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (φ (Ideal.Quotient.mk _ x))
  obtain ⟨f, hf, hfy⟩ := hQlift y (by rw [hy]; exact hx.map φ)
  obtain ⟨e, he, hef⟩ := NCAdicCompletion.exists_isIdempotentElem_evalOneRingHom_eq I hf
  refine ⟨e, he, φ.injective ?_⟩
  change Ideal.Quotient.mk _ (NCAdicCompletion.evalOneRingHom I e) = _
  rw [hef, hfy, hy]

end DartLean
