/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.NCAdicCompletion.Engines
public import LeanPool.Dart.RingMetaProperty
public import LeanPool.Dart.Proofs.RingProperties.P14.Def
public import LeanPool.Dart.Proofs.Framework.LocalizationMetaProperty
public import LeanPool.Dart.Proofs.Framework.LocalMetaProperty
public import LeanPool.Dart.Proofs.Framework.ZeroRingWitness
public import LeanPool.Dart.Proofs.Matrix.Corner

/-! # Metaproperties of `P14` (von Neumann regular)

DART records `MP1` (Morita invariance), `MP2` (matrix rings), `MP5`/`MP6` (finite/arbitrary
products, the former via the generic `MP5_of_MP6` bridge), and `MP7`/`MP8` (corner rings `eRe`,
the full-idempotent case via the generic `MP8_of_MP7` bridge from the stronger unconditional
`MP7`). `MP2` is proved directly below (`exists_gen_inverse`: every rectangular matrix over a
regular ring has a generalized inverse), and `MP1` is then free from `MP2` + `MP8` via
`DartLean.Morita`'s `MP1_of_MP2_and_MP8`.

`MP7` and `MP6` are both direct, and both already had their essential content sitting in
`DartLean/Slop/Regular/VonNeumannRegular.lean`/`DartLean/Slop/Matrix/Corner.lean` from earlier
    `T_<n>` work:
`Corner.isVonNeumannRegular` is exactly `MP7` unwrapped (no fullness needed), so DART's recorded
`MP8` (the full-idempotent case) is a free specialization via the generic bridge, matching the
`P14 ⟹ P6` reuse hint in the worklist but via a *stronger* route that never touches `P6`/the
Jacobson radical at all. -/

@[expose] public section

namespace DartLean



section Matrices

variable {R : Type u} [Ring R]

/-- **The one-column case of the generalized-inverse theorem.** For a column `C : Mₘₓ₁(R)` over a
von Neumann regular ring there is a row `Z : M₁ₓₘ(R)` with `C * Z * C = C`.

`(C * Z * C) i 0 = C i 0 * (∑ p, Z 0 p * C p 0)`, so what is needed is an element `u` of the
finitely generated left ideal `I = ∑ₚ R·(C p 0)` with `C i 0 * u = C i 0` for every `i` — exactly
the idempotent generator of `I` produced by `exists_idempotent_gen_of_vonNeumannRegular`, written
out as a linear combination `u = ∑ z p • C p 0` of the generators. -/
private theorem exists_col_gen_inverse (hreg : IsVonNeumannRegular R) {m : ℕ}
    (C : Matrix (Fin m) (Fin 1) R) : ∃ Z : Matrix (Fin 1) (Fin m) R, C * Z * C = C := by
  classical
  set v : Fin m → R := fun p => C p 0 with hv
  have hfg : (Ideal.span (Set.range v)).FG :=
    ⟨(Set.finite_range v).toFinset, by simp⟩
  obtain ⟨u, huI, hu⟩ := exists_idempotent_gen_of_vonNeumannRegular hreg _ hfg
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 huI
  have hu' : ∑ p, z p * C p 0 = u := by
    rw [← hz]; simp [hv, smul_eq_mul]
  set Z : Matrix (Fin 1) (Fin m) R := Matrix.of (fun _ p => z p) with hZdef
  refine ⟨Z, Matrix.ext fun i j => ?_⟩
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  calc (C * Z * C) i 0
      = C i 0 * ∑ p, z p * C p 0 := by
        simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc, hZdef]
    _ = C i 0 * u := by rw [hu']
    _ = C i 0 := hu (v i) (Ideal.subset_span ⟨i, rfl⟩)

/-- **Every rectangular matrix over a von Neumann regular ring has a generalized inverse**:
`∃ X, A * X * A = A` for `A : Mₘₓₖ(R)`. This is the matrix form of Goodearl, *Von Neumann Regular
Rings*, Theorem 1.7 (`R` regular ⟹ `Mₙ(R)` regular), proved here by the classical elementary
column induction rather than through the module-theoretic route.

Induction on the number of columns `k`. Split `A = [B | C]` (`C` the last column) and take a
generalized inverse `Y` of `B` by induction, with `E := B * Y` (so `E * B = B`). Apply the
one-column case to `D := (1 - E) * C`, giving `F := D * Z` with `F * D = D`, and set
`G := E + F * (1 - E)`. Then

* `G * B = B` (because `(1 - E) * B = 0`), and
* `G * C = E * C + F * D = E * C + D = C`,

so `G * A = A`; and `G` is visibly of the form `A * X`, namely
`G = B * (Y - Y * C * W) + C * W` with `W := Z * (1 - E)`, which is `A * X` for the matrix `X`
whose first `k` rows are `Y - Y * C * W` and whose last row is `W`. Hence `A * X * A = G * A = A`.
-/
private theorem exists_gen_inverse (hreg : IsVonNeumannRegular R) (m : ℕ) :
    ∀ (k : ℕ) (A : Matrix (Fin m) (Fin k) R), ∃ X : Matrix (Fin k) (Fin m) R, A * X * A = A := by
  intro k
  induction k with
  | zero => exact fun A => ⟨0, Matrix.ext fun _ j => Fin.elim0 j⟩
  | succ k ih =>
    intro A
    -- `A = [B | C]`, with `C` the last column; all the auxiliary matrices below are introduced
    -- as plain locals carrying their defining equation (rather than by `set`, whose let-bindings
    -- `rw` silently unfolds).
    obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin m) (Fin k) R, ∀ i j, B i j = A i j.castSucc :=
      ⟨A.submatrix id Fin.castSucc, fun _ _ => rfl⟩
    obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin m) (Fin 1) R, ∀ i j, C i j = A i (Fin.last k) :=
      ⟨Matrix.of fun i _ => A i (Fin.last k), fun _ _ => rfl⟩
    obtain ⟨Y, hY⟩ := ih B
    obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin m) (Fin m) R, E = B * Y := ⟨_, rfl⟩
    have hEB : E * B = B := by rw [hE]; exact hY
    obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin m) (Fin 1) R, D = (1 - E) * C := ⟨_, rfl⟩
    obtain ⟨Z, hZ⟩ := exists_col_gen_inverse hreg D
    obtain ⟨F, hF⟩ : ∃ F : Matrix (Fin m) (Fin m) R, F = D * Z := ⟨_, rfl⟩
    have hFD : F * D = D := by rw [hF]; exact hZ
    obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin 1) (Fin m) R, W = Z * (1 - E) := ⟨_, rfl⟩
    obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin k) (Fin m) R, U = Y - Y * C * W := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G : Matrix (Fin m) (Fin m) R, G = E + F * (1 - E) := ⟨_, rfl⟩
    have hEBzero : (1 - E) * B = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hEB, sub_self]
    have hGB : G * B = B := by
      rw [hG, Matrix.add_mul, hEB, Matrix.mul_assoc, hEBzero, Matrix.mul_zero, add_zero]
    have hGC : G * C = C := by
      rw [hG, Matrix.add_mul, Matrix.mul_assoc, ← hD, hFD, hD, Matrix.sub_mul, Matrix.one_mul]
      abel
    have hGsplit : B * U + C * W = G := by
      rw [hU, Matrix.mul_sub, ← Matrix.mul_assoc B (Y * C) W, ← Matrix.mul_assoc B Y C, ← hE,
        Matrix.mul_assoc E C W, hG, hF, Matrix.mul_assoc D Z (1 - E), ← hW, hD,
        Matrix.mul_assoc (1 - E) C W, Matrix.sub_mul, Matrix.one_mul]
      abel
    obtain ⟨X, hX1, hX2⟩ : ∃ X : Matrix (Fin (k + 1)) (Fin m) R,
        (∀ j i, X j.castSucc i = U j i) ∧ (∀ i, X (Fin.last k) i = W 0 i) :=
      ⟨Matrix.of (Fin.lastCases (fun i => W 0 i) fun j i => U j i),
        fun _ _ => by simp, fun _ => by simp⟩
    have hAX : A * X = B * U + C * W := by
      refine Matrix.ext fun i l => ?_
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.add_apply, Matrix.mul_apply,
        Matrix.mul_apply, Fin.sum_univ_one]
      simp [hX1, hX2, hB, hC]
    have hGA : G * A = A := by
      refine Matrix.ext fun i j => ?_
      induction j using Fin.lastCases with
      | last =>
        have h := congrFun (congrFun hGC i) 0
        rw [Matrix.mul_apply] at h ⊢
        simpa [hC] using h
      | cast j =>
        have h := congrFun (congrFun hGB i) j
        rw [Matrix.mul_apply] at h ⊢
        simpa [hB] using h
    exact ⟨X, by rw [hAX, hGsplit, hGA]⟩

end Matrices

/-- **Matrix rings.** Direct, with no Morita theory: `Mₙ(R)` is von Neumann regular whenever `R`
is (Goodearl, *Von Neumann Regular Rings*, Theorem 1.7; Lam, *A First Course in Noncommutative
Rings*, GTM 131, (4.x)). This is the square case of `exists_gen_inverse` above. -/
@[dart_metaproperty]
theorem MP2_P14 : MP2 P14 := by
  dsimp [MP2, P14, RingProperty.left]
  intro R _ n _ hR A
  obtain ⟨X, hX⟩ := exists_gen_inverse hR n n A
  exact ⟨X, hX.symm⟩

/-- **The corner `eRe` for an arbitrary idempotent.** `Corner.isVonNeumannRegular`, proved earlier
for `T574`/`P14`'s own theory, is exactly this fact with *no* fullness hypothesis on `e`.

DART records only `METAPROP_000008` (the full-idempotent case) for `PROP_000014`; this is the
stronger, unconditional statement. -/
@[dart_metaproperty]
theorem MP7_P14 : MP7 P14 := by
  dsimp [MP7, P14, RingProperty.left]
  intro R _ e idem hR
  exact Corner.isVonNeumannRegular idem hR

/-- **Quotients.** Regularity transports along any surjective ring hom: given `x` in the
quotient, lift a preimage `r` along the surjective quotient map `I.ringCon.mk'`, and push a weak
inverse of `r` in `R` through the same map.

`I ≠ ⊤` is never used (`_` in the `intro` below) — the unconditional version is a genuine free
upgrade over DART's own `METAPROP_000004` wording. -/
@[dart_metaproperty]
theorem MP4_P14 : MP4 P14 := by
  dsimp [MP4, P14, RingProperty.left]
  intro R _ I _ h x
  obtain ⟨r, rfl⟩ := I.ringCon.mk'_surjective x
  obtain ⟨y, hy⟩ := h r
  exact ⟨I.ringCon.mk' y, by rw [← map_mul, ← map_mul, ← hy]⟩

/-- **The center.** `isVonNeumannRegular_center` (`DartLean/Slop/Regular/VonNeumannRegular.lean`) is
exactly this fact, unwrapped — a genuine theorem (not a trivial specialization), classically due
to Goodearl/Lam; see that file for the argument. -/
@[dart_metaproperty]
theorem MP10_P14 : MP10 P14 := by
  dsimp [MP10, P14, RingProperty.left]
  intro R _ h
  exact isVonNeumannRegular_center h

/-! ### Localizations (`MP9`) -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000014`).

Regularity localizes with no hypotheses at all: `Localization S` is a surjective image of `R`
by `surjective_algebraMap_localization_of_isVonNeumannRegular`, and regularity passes to surjective
images (the same one-line transport as `MP4_P14`).  Goodearl, *Von Neumann Regular Rings*,
2nd ed., Ch. 1. -/
@[dart_metaproperty]
theorem MP9_P14 : MP9 P14 := by
  dsimp [MP9, P14, RingProperty.left]
  intro R _ S _ h z
  obtain ⟨r, rfl⟩ := surjective_algebraMap_localization_of_isVonNeumannRegular h S z
  obtain ⟨y, hy⟩ := h r
  exact ⟨algebraMap R (Localization S) y, by rw [← map_mul, ← map_mul, ← hy]⟩

/-! ## `MP15` (finitely generated algebras) is **FALSE** for `P14` — derived by the closure

DART-unrecorded (`METAPROP_000015` has no record for `PROP_000014`).

**Rule I.** `MP15` is *strictly stronger* than `MP12` and `MP4` restricted to commutative
rings: both `R[X]` and every quotient `R ⧸ I` are finite-type `R`-algebras (and `MP15`, unlike
`MP4`, has no properness hypothesis on `I`). So any **commutative** counterexample to either
metaproperty is automatically a counterexample to `MP15`.  DART records `METAPROP_000012`
    (polynomial rings) **false** for
`PROP_000014`, with a commutative witness available.

**Witness: `k` any field, `A = k[X]`.**  `A` is a finite-type `k`-algebra, `k` is von Neumann
regular, and `X = X * a * X = a * X²` is impossible by degree, so `A` is not.  (Equivalently: a
commutative von Neumann regular ring has Krull dimension `0`, while `dim k[X] = 1`.)

Generic machinery: `DartLean/Slop/Framework/FiniteTypeMetaProperty.lean` (`not_MP15_of_polynomial`,
`not_MP15_of_quotient`, `not_MP15_of_fails_on_subsingleton`). -/

/-- **Von Neumann regularity is a local property** (for commutative rings).  DART-unrecorded
(`METAPROP_000011` has no record for `PROP_000014`).

For a commutative ring, `IsVonNeumannRegular R` says exactly that `(a) = (a²)` for every `a`
(from `a = a * y * a = a² y` and, trivially, `a² ∈ (a)`).  Ideal equality is checked stalkwise
(`Ideal.eq_of_localization_maximal`) and extension of a principal ideal is principal
(`Ideal.map_span`), so the hypothesis "`R_𝔪` is von Neumann regular for every maximal `𝔪`" gives
`(a)·R_𝔪 = (a²)·R_𝔪` for all `𝔪`, hence `(a) = (a²)` in `R`, hence `a = a * c * a`.

Equivalently: a commutative ring is von Neumann regular iff every localization at a maximal ideal
is a field.  Goodearl, *Von Neumann Regular Rings*, 2nd ed., Ch. 1; Bourbaki, *Commutative
Algebra* II §5 (absolutely flat rings).

Note the trivial ring is von Neumann regular, so the generic
`not_MP11_of_fails_on_subsingleton` refutation does not apply. -/
@[dart_metaproperty]
theorem MP11_P14 : MP11 P14 :=
  MP11_of_maximal P14 fun {R} _ H a => by
    have hspan : Ideal.span {a} = Ideal.span {a * a} := by
      refine Ideal.eq_of_localization_maximal fun P hP => ?_
      rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, map_mul]
      set b := algebraMap R (Localization.AtPrime P) a with hb
      obtain ⟨c, hc⟩ := @H P hP b
      refine le_antisymm ?_ ?_
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        exact Ideal.mem_span_singleton.mpr ⟨c, by linear_combination hc⟩
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        exact Ideal.mem_span_singleton.mpr ⟨b, rfl⟩
    have hmem : a ∈ Ideal.span ({a * a} : Set R) := by
      rw [← hspan]; exact Ideal.subset_span rfl
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨c, by linear_combination hc⟩

/-! ### Power series rings (`MP14`) — REFUTED

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000014`).  `MP14 P14` is **false**
    for the most robust possible reason: *no* power series ring
over a nontrivial ring is von Neumann regular.  `X = X * y * X` would say
`X = X * (y * X)` with `y * X` of vanishing constant coefficient, and comparing the coefficient of
`X¹` gives `1 = 0` (`not_isVonNeumannRegular_powerSeries`,
`DartLean/Slop/PowerSeries/PowerSeriesRegular.lean`).  A field is already a witness.

Equivalently and more conceptually: von Neumann regular rings are semiprimitive (`P14 ⟹ P6`),
whereas `X ∈ J(R⟦X⟧) ≠ ⊥` always (`X_mem_jacobson_powerSeries`) — the same mechanism that refutes
`MP14` for `P6`/`P21`/`P22`.  DART already records `MP12 P14` false, so both extension
columns fail for regularity.

Goodearl, *Von Neumann Regular Rings*, 2nd ed. (Krieger 1991), Ch. 1: a regular ring has zero
Jacobson radical, which `R⟦X⟧` never does. -/

/-- A field is von Neumann regular (the witness half of the `MP14` refutation). -/
theorem QWitness.isVonNeumannRegular : IsVonNeumannRegular QWitness.{u} := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp⟩
  · exact ⟨x⁻¹, by rw [mul_inv_cancel₀ hx, one_mul]⟩

/-! ### `MP13` (adic completion) is **TRUE** for `P14` -/

/-- **`MP13` is TRUE for `P14` (von Neumann regular).**  DART-unrecorded.  In a von Neumann
regular ring every two-sided ideal is idempotent, so the `I`-adic completion is `R ⧸ I`
(`MP13_of_MP4_of_vnr`), again regular (`MP4_P14`). -/
@[dart_metaproperty]
theorem MP13_P14 : MP13 P14 :=
  DartLean.MP13_of_MP4_of_vnr MP4_P14 fun hA => hA

section MP16

local notation "X" => FreeRing.of

open scoped Classical in
/-- **Equational class** (`MP16`): `P14` is the class of nontrivial rings satisfying one
equation system (variables numbered in order of quantification, `X 0` outermost). -/
@[dart_metaproperty]
theorem MP16_P14 : MP16 P14 := by
  refine ⟨{.all (.ex (.eqs {X 0 * X 1 * X 0 - X 0}))}, fun {R} _ _ ↦ ?_⟩
  simp [EquationSystem.Realize, Fin.snoc, P14, IsVonNeumannRegular, sub_eq_zero, eq_comm]

end MP16

end DartLean
