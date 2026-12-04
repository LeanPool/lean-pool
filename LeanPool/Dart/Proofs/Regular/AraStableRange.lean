/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Regular.StableRange
public import LeanPool.Dart.Proofs.Regular.CamilloKhurana
public import LeanPool.Dart.Proofs.RingProperties.P45.Def
public import LeanPool.Dart.Proofs.RingProperties.P158.Def


/-!
# Ara's reduction: strongly π-regular ⟹ stable range 1, down to the nilpotent corner case

This file carries the *elementary* half of

> P. Ara, **Strongly π-regular rings have stable range one**,
> Proc. Amer. Math. Soc. **124** (1996), 3293–3298.

Ara's argument has two parts.

1. A **Fitting/Drazin decomposition** (his Theorem 3, using Azumaya's commuting witness): for
   every `a` in a strongly π-regular ring there is an idempotent `e` commuting with `a` such
   that `a * e` is invertible in `eRe` and `a * (1 - e)` is nilpotent in `(1-e)R(1-e)`.
   Concretely `a = u * (e + A)` with `u` a unit, `A` nilpotent and `e A = A e = 0`.
2. The **hard part**: nilpotent elements of corners behave well. Ara's route is
   Lemma 1 + Theorem 2 of the paper (*every nilpotent regular element of an exchange ring is
   unit-regular*, proved by an infinite exchange-property construction of right ideals), fed
   into Camillo–Yu [Trans. AMS 347 (1995), Theorem 3] or Goodearl–Menal
   [J. Pure Appl. Algebra 54 (1988), Theorem 6.1].

Everything in *this* file is part 1. Part 2 is isolated here as a predicate on `R` and
**proved** in `DartLean/Slop/Regular/AraLemma1.lean`. The file also keeps two general pieces: the
Fitting decomposition `exists_fitting` and the Peirce block-triangular unit
`isUnit_of_peirce_lower_triangular`.

* `NilpotentRegularCornerUnitRegular` — the corner form of **Ara's Theorem 2**. Every regular
  nilpotent element of a corner is unit-regular there. The proof in `AraLemma1` specializes Ara's
  exchange-ring theorem to corners of strongly π-regular rings. This is the hypothesis `T123` uses:
  `isStableRange1_of_nilpotentRegularCorner` turns it into `IsStableRange1 R`
  through Camillo–Yu's Lemma 2 and Theorem 3 (`isStableRange1_of_idempotent`,
  `isStableRange1_of_forall_regular_unitRegular`) and Ara's Theorem 3
  (`exists_unit_of_regular`).  It is provable outright when `A² = 0`
  (`exists_unit_of_regular_sq_zero`, valid in *every* ring), it follows from stable range 1
  (`nilpotentRegularCornerUnitRegular_of_isStableRange1`, so it is not a false residue), and by
  Ara–O'Meara [arXiv:1509.08862] it is false in a general ring for higher nilpotency index — so
  strong π-regularity is genuinely consumed by it.

See `DartLean/Slop/RingTheorems/T123.lean`.

## Note on the commuting witness

The commuting witness (Azumaya's theorem) is *derived* here, not assumed: `P45` is a
`SymmetricRingProperty` whose `symmetric` field (Dischinger's theorem) is proved
in this repo, so both `aᵏ = aᵏ⁺¹ y` and `aᵏ = z aᵏ⁺¹` are available, and then the classical
Drazin construction `e := aᵏ yᵏ = zᵏ aᵏ` produces an idempotent commuting with `a`. This is
independent of `DartLean/Slop/Regular/Azumaya.lean` (which is being developed for `T122`).
-/

@[expose] public section

namespace DartLean

namespace AraStableRange

universe u

variable {R : Type u} [Ring R]

/-! ## Shifting and iterating one-sided π-regularity witnesses -/

/-- The right-handed witness relation `aⁿ = aⁿ⁺¹ y` propagates to every larger exponent. -/
theorem pow_eq_pow_succ_mul_of_le {a y : R} {n : ℕ} (h : a ^ n = a ^ (n + 1) * y)
    {k : ℕ} (hk : n ≤ k) : a ^ k = a ^ (k + 1) * y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc a ^ (n + d) = a ^ d * a ^ n := by rw [← pow_add, Nat.add_comm]
    _ = a ^ d * (a ^ (n + 1) * y) := by rw [← h]
    _ = a ^ (d + (n + 1)) * y := by rw [← mul_assoc, ← pow_add]
    _ = a ^ (n + d + 1) * y := by rw [show d + (n + 1) = n + d + 1 by omega]

/-- The left-handed witness relation `aᵐ = z aᵐ⁺¹` propagates to every larger exponent. -/
theorem pow_eq_mul_pow_succ_of_le {a z : R} {m : ℕ} (h : a ^ m = z * a ^ (m + 1))
    {k : ℕ} (hk : m ≤ k) : a ^ k = z * a ^ (k + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc a ^ (m + d) = a ^ m * a ^ d := by rw [pow_add]
    _ = z * a ^ (m + 1) * a ^ d := by rw [← h]
    _ = z * a ^ (m + 1 + d) := by rw [mul_assoc, ← pow_add]
    _ = z * a ^ (m + d + 1) := by rw [show m + 1 + d = m + d + 1 by omega]

/-- Left-handed analogue of `P45.pow_eq_pow_add_mul_pow`: from `aⁿ = z aⁿ⁺¹` we get
`aⁿ = zᵏ aⁿ⁺ᵏ`. -/
theorem pow_eq_pow_mul_pow_add (a z : R) (n : ℕ) (h : a ^ n = z * a ^ (n + 1)) (k : ℕ) :
    a ^ n = z ^ k * a ^ (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : a ^ (n + k) = z * a ^ (n + k + 1) :=
      pow_eq_mul_pow_succ_of_le h (Nat.le_add_right n k)
    calc a ^ n = z ^ k * a ^ (n + k) := ih
      _ = z ^ k * (z * a ^ (n + k + 1)) := by rw [← step]
      _ = z ^ (k + 1) * a ^ (n + (k + 1)) := by
          rw [← mul_assoc, ← pow_succ, show n + k + 1 = n + (k + 1) by omega]

/-! ## Azumaya's commuting witness, via Dischinger's symmetry -/

/-- A single exponent works on both sides: in a strongly π-regular ring, for every `a` there are
`j`, `y`, `z` with `aʲ⁺¹ = aʲ⁺² y` **and** `aʲ⁺¹ = z aʲ⁺²`.

The right-handed relation is `P45` itself; the left-handed one is `P45` for `Rᵐᵒᵖ`, i.e.
Dischinger's theorem, which is `P45.symmetric` (proved in this repo). -/
theorem exists_two_sided_witness
    (H : ∀ x : R, ∃ (n : ℕ) (y : R), 0 < n ∧ x ^ n = x ^ (n + 1) * y) (a : R) :
    ∃ (j : ℕ) (y z : R), a ^ (j + 1) = a ^ (j + 1 + 1) * y ∧
      a ^ (j + 1) = z * a ^ (j + 1 + 1) := by
  obtain ⟨n, y, hn, hy⟩ := H a
  have hop : P45 Rᵐᵒᵖ := P45.symmetric (R := R) H
  obtain ⟨m, z', hm, hz'⟩ := hop (MulOpposite.op a)
  have hz : a ^ m = MulOpposite.unop z' * a ^ (m + 1) := by
    have := congrArg MulOpposite.unop hz'
    simpa using this
  have hpos : 0 < max n m := lt_of_lt_of_le hn (Nat.le_max_left n m)
  obtain ⟨j, hj⟩ : ∃ j, max n m = j + 1 := ⟨max n m - 1, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  refine ⟨j, y, MulOpposite.unop z', ?_, ?_⟩
  · exact pow_eq_pow_succ_mul_of_le hy (hj ▸ Nat.le_max_left n m)
  · exact pow_eq_mul_pow_succ_of_le hz (hj ▸ Nat.le_max_right n m)

/-- **Azumaya's theorem**, in the form needed for Fitting's lemma: in a strongly π-regular ring
every `a` admits an idempotent `e` which *commutes* with `a`, kills `aᵏ` (`aᵏ e = aᵏ`), and for
which `a * e` has a right inverse `y` in the corner (`a e y = e`).

Proof: pick a common exponent `k = j + 1` with `aᵏ = aᵏ⁺¹ y` and `aᵏ = z aᵏ⁺¹`
(`exists_two_sided_witness`). Then `zᵏ aᵏ = aᵏ yᵏ =: e` — the two products agree because each
is obtained from `zᵏ a²ᵏ yᵏ` by collapsing on one side — and `e` is idempotent. Commutation is
the computation `a e = aᵏ yᵏ⁻¹ = zᵏ⁻¹ aᵏ = e a`, using `aᵏ⁺ⁱ yⁱ = aᵏ = zⁱ aᵏ⁺ⁱ`. -/
theorem exists_commuting_idempotent
    (H : ∀ x : R, ∃ (n : ℕ) (y : R), 0 < n ∧ x ^ n = x ^ (n + 1) * y) (a : R) :
    ∃ (k : ℕ) (e y w : R), 0 < k ∧ e * e = e ∧ a * e = e * a ∧ a * e * y = e ∧
      a ^ k * e = a ^ k ∧ e = w * a := by
  obtain ⟨j, y, z, hY, hZ⟩ := exists_two_sided_witness H a
  -- the two ways of collapsing `zʲ⁺¹ a²ʲ⁺² yʲ⁺¹`
  have hYk : a ^ (j + 1) = a ^ (j + 1 + (j + 1)) * y ^ (j + 1) :=
    P45.pow_eq_pow_add_mul_pow a y (j + 1) hY (j + 1)
  have hZk : a ^ (j + 1) = z ^ (j + 1) * a ^ (j + 1 + (j + 1)) :=
    pow_eq_pow_mul_pow_add a z (j + 1) hZ (j + 1)
  have hYj : a ^ (j + 1) = a ^ (j + 1 + j) * y ^ j :=
    P45.pow_eq_pow_add_mul_pow a y (j + 1) hY j
  have hZj : a ^ (j + 1) = z ^ j * a ^ (j + 1 + j) :=
    pow_eq_pow_mul_pow_add a z (j + 1) hZ j
  have h1 : (z ^ (j + 1) * a ^ (j + 1)) * (a ^ (j + 1) * y ^ (j + 1)) = z ^ (j + 1) * a ^ (j + 1)
    := by
    calc (z ^ (j + 1) * a ^ (j + 1)) * (a ^ (j + 1) * y ^ (j + 1))
        = z ^ (j + 1) * ((a ^ (j + 1) * a ^ (j + 1)) * y ^ (j + 1)) := by noncomm_ring
      _ = z ^ (j + 1) * (a ^ (j + 1 + (j + 1)) * y ^ (j + 1)) := by rw [← pow_add]
      _ = z ^ (j + 1) * a ^ (j + 1) := by rw [← hYk]
  have h2 : (z ^ (j + 1) * a ^ (j + 1)) * (a ^ (j + 1) * y ^ (j + 1)) = a ^ (j + 1) * y ^ (j + 1)
    := by
    calc (z ^ (j + 1) * a ^ (j + 1)) * (a ^ (j + 1) * y ^ (j + 1))
        = (z ^ (j + 1) * (a ^ (j + 1) * a ^ (j + 1))) * y ^ (j + 1) := by noncomm_ring
      _ = (z ^ (j + 1) * a ^ (j + 1 + (j + 1))) * y ^ (j + 1) := by rw [← pow_add]
      _ = a ^ (j + 1) * y ^ (j + 1) := by rw [← hZk]
  have hwe : z ^ (j + 1) * a ^ (j + 1) = a ^ (j + 1) * y ^ (j + 1) := h1.symm.trans h2
  have hee : (a ^ (j + 1) * y ^ (j + 1)) * (a ^ (j + 1) * y ^ (j + 1)) = a ^ (j + 1) * y ^ (j + 1)
    := by
    calc (a ^ (j + 1) * y ^ (j + 1)) * (a ^ (j + 1) * y ^ (j + 1))
        = (z ^ (j + 1) * a ^ (j + 1)) * (a ^ (j + 1) * y ^ (j + 1)) := by rw [hwe]
      _ = a ^ (j + 1) * y ^ (j + 1) := h2
  -- `a e = aᵏ yʲ`
  have hae : a * (a ^ (j + 1) * y ^ (j + 1)) = a ^ (j + 1) * y ^ j := by
    calc a * (a ^ (j + 1) * y ^ (j + 1)) = a * (a ^ (j + 1) * (y * y ^ j)) := by
          rw [pow_succ' y j]
      _ = (a * a ^ (j + 1)) * y * y ^ j := by noncomm_ring
      _ = a ^ (j + 1 + 1) * y * y ^ j := by rw [← pow_succ' a (j + 1)]
      _ = a ^ (j + 1) * y ^ j := by rw [← hY]
  -- `e a = zʲ aᵏ`
  have hea : (a ^ (j + 1) * y ^ (j + 1)) * a = z ^ j * a ^ (j + 1) := by
    calc (a ^ (j + 1) * y ^ (j + 1)) * a = (z ^ (j + 1) * a ^ (j + 1)) * a := by rw [hwe]
      _ = z ^ (j + 1) * (a ^ (j + 1) * a) := by noncomm_ring
      _ = z ^ (j + 1) * a ^ (j + 1 + 1) := by rw [← pow_succ]
      _ = z ^ j * (z * a ^ (j + 1 + 1)) := by rw [pow_succ z j, mul_assoc]
      _ = z ^ j * a ^ (j + 1) := by rw [← hZ]
  have hbridge : a ^ (j + 1) * y ^ j = z ^ j * a ^ (j + 1) := by
    calc a ^ (j + 1) * y ^ j = (z ^ j * a ^ (j + 1 + j)) * y ^ j := by rw [← hZj]
      _ = z ^ j * (a ^ (j + 1 + j) * y ^ j) := by rw [mul_assoc]
      _ = z ^ j * a ^ (j + 1) := by rw [← hYj]
  refine ⟨j + 1, a ^ (j + 1) * y ^ (j + 1), y, z ^ (j + 1) * a ^ j, Nat.succ_pos j, hee,
    ?_, ?_, ?_, ?_⟩
  · rw [hae, hbridge, hea]
  · calc a * (a ^ (j + 1) * y ^ (j + 1)) * y = (a ^ (j + 1) * y ^ j) * y := by rw [hae]
      _ = a ^ (j + 1) * (y ^ j * y) := by rw [mul_assoc]
      _ = a ^ (j + 1) * y ^ (j + 1) := by rw [← pow_succ]
  · calc a ^ (j + 1) * (a ^ (j + 1) * y ^ (j + 1))
        = (a ^ (j + 1) * a ^ (j + 1)) * y ^ (j + 1) := by noncomm_ring
      _ = a ^ (j + 1 + (j + 1)) * y ^ (j + 1) := by rw [← pow_add]
      _ = a ^ (j + 1) := hYk.symm
  · calc a ^ (j + 1) * y ^ (j + 1) = z ^ (j + 1) * a ^ (j + 1) := hwe.symm
      _ = z ^ (j + 1) * a ^ j * a := by rw [mul_assoc, ← pow_succ]

/-! ## The Fitting decomposition -/

/-- **Fitting's lemma, ring-elementwise.** Given a commuting idempotent `e` as produced by
`exists_commuting_idempotent` and Dedekind-finiteness, `a` factors as `a = u * (e + A)` with `u`
a unit, `A = a - a e` nilpotent, and `e A = A e = 0` (so `A` lives in the corner
`(1-e)R(1-e)`).

The unit is `u = a e + (1 - e)`, whose inverse is `e y e + (1 - e)`; only a *one-sided* inverse
is visible, and Dedekind-finiteness (`hdf`) upgrades it. -/
theorem exists_fitting_of_commuting_idempotent (hdf : ∀ u v : R, u * v = 1 → v * u = 1)
    {a e y : R} {k : ℕ} (hk : 0 < k) (hee : e * e = e) (hcomm : a * e = e * a)
    (haey : a * e * y = e) (hpow : a ^ k * e = a ^ k) :
    ∃ u A : R, IsUnit u ∧ e * A = 0 ∧ A * e = 0 ∧ A ^ k = 0 ∧ a = u * (e + A) := by
  have hea : e * a = a * e := hcomm.symm
  have heae : e * (a * e) = a * e := by
    calc e * (a * e) = (e * a) * e := by noncomm_ring
      _ = a * (e * e) := by rw [hea]; noncomm_ring
      _ = a * e := by rw [hee]
  have hsq : (a * e) * (a * e) = a * (a * e) := by rw [mul_assoc a e (a * e), heae]
  -- the unit
  have hu1 : (a * e) * (e * y * e) = e := by
    calc (a * e) * (e * y * e) = a * (e * e) * y * e := by noncomm_ring
      _ = a * e * y * e := by rw [hee]
      _ = e * e := by rw [haey]
      _ = e := hee
  have hu2 : (a * e) * (1 - e) = 0 := by
    calc (a * e) * (1 - e) = a * e - a * (e * e) := by noncomm_ring
      _ = 0 := by rw [hee]; noncomm_ring
  have hu3 : (1 - e) * (e * y * e) = 0 := by
    calc (1 - e) * (e * y * e) = e * y * e - (e * e) * (y * e) := by noncomm_ring
      _ = 0 := by rw [hee]; noncomm_ring
  have hu4 : (1 - e) * (1 - e) = 1 - e := by
    calc (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
      _ = 1 - e := by rw [hee]; noncomm_ring
  have huv : (a * e + (1 - e)) * (e * y * e + (1 - e)) = 1 := by
    calc (a * e + (1 - e)) * (e * y * e + (1 - e))
        = (a * e) * (e * y * e) + (a * e) * (1 - e) + (1 - e) * (e * y * e)
            + (1 - e) * (1 - e) := by noncomm_ring
      _ = e + 0 + 0 + (1 - e) := by rw [hu1, hu2, hu3, hu4]
      _ = 1 := by noncomm_ring
  have hunit : IsUnit (a * e + (1 - e)) :=
    ⟨⟨a * e + (1 - e), e * y * e + (1 - e), huv, hdf _ _ huv⟩, rfl⟩
  refine ⟨a * e + (1 - e), a - a * e, hunit, ?_, ?_, ?_, ?_⟩
  · calc e * (a - a * e) = e * a - (e * a) * e := by noncomm_ring
      _ = a * e - (a * e) * e := by rw [hea]
      _ = a * e - a * (e * e) := by noncomm_ring
      _ = 0 := by rw [hee]; noncomm_ring
  · calc (a - a * e) * e = a * e - a * (e * e) := by noncomm_ring
      _ = 0 := by rw [hee]; noncomm_ring
  · -- `(a - a e)ᵗ⁺¹ = aᵗ⁺¹ - aᵗ⁺¹ e`, then use `aᵏ e = aᵏ`
    have hstep : ∀ t : ℕ, (a - a * e) ^ (t + 1) = a ^ (t + 1) - a ^ (t + 1) * e := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        calc (a - a * e) ^ (t + 1 + 1) = (a - a * e) ^ (t + 1) * (a - a * e) := by rw [pow_succ]
          _ = (a ^ (t + 1) - a ^ (t + 1) * e) * (a - a * e) := by rw [ih]
          _ = a ^ (t + 1) * a - a ^ (t + 1) * (a * e) - a ^ (t + 1) * (e * a)
                + a ^ (t + 1) * ((e * a) * e) := by noncomm_ring
          _ = a ^ (t + 1) * a - a ^ (t + 1) * (a * e) - a ^ (t + 1) * (a * e)
                + a ^ (t + 1) * ((a * e) * e) := by rw [hea]
          _ = a ^ (t + 1) * a - a ^ (t + 1) * (a * e) - a ^ (t + 1) * (a * e)
                + a ^ (t + 1) * (a * (e * e)) := by noncomm_ring
          _ = a ^ (t + 1 + 1) - a ^ (t + 1 + 1) * e := by
              rw [hee, pow_succ a (t + 1)]; noncomm_ring
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_pos hk).symm⟩
    rw [hstep t, hpow, sub_self]
  · symm
    calc (a * e + (1 - e)) * (e + (a - a * e))
        = a * (e * e) + a * (e * a) - (a * e) * (a * e) + e - e * e + a - e * a - a * e
            + e * (a * e) := by noncomm_ring
      _ = a * e + a * (a * e) - a * (a * e) + e - e + a - a * e - a * e + a * e := by
          rw [hee, hea, hsq, heae]
      _ = a := by noncomm_ring

/-- The packaged Fitting decomposition in a strongly π-regular ring. -/
theorem exists_fitting
    (H : ∀ x : R, ∃ (n : ℕ) (y : R), 0 < n ∧ x ^ n = x ^ (n + 1) * y) (a : R) :
    ∃ e u A : R, e * e = e ∧ IsUnit u ∧ e * A = 0 ∧ A * e = 0 ∧ IsNilpotent A ∧
      a = u * (e + A) := by
  obtain ⟨k, e, y, _w, hk, hee, hcomm, haey, hpow, _hew⟩ := exists_commuting_idempotent H a
  obtain ⟨u, A, hu, heA, hAe, hAnil, hfact⟩ :=
    exists_fitting_of_commuting_idempotent (P45.mul_eq_one_comm H) hk hee hcomm haey hpow
  exact ⟨e, u, A, hee, hu, heA, hAe, ⟨k, hAnil⟩, hfact⟩

/-! ## The Peirce block-triangular unit -/

/-- A lower block-triangular element of `R` with invertible diagonal blocks is a unit.

With `f := 1 - e`, the hypotheses say `N` is the `fRe` block, `D` the `fRf` block, and `V` is a
two-sided inverse of `D` *inside* `fRf`. The inverse of `e + N + D` is `e - V N + V`. -/
theorem isUnit_of_peirce_lower_triangular {e N D V : R} (hee : e * e = e)
    (hN : (1 - e) * N * e = N) (hD : (1 - e) * D * (1 - e) = D)
    (hV : (1 - e) * V * (1 - e) = V) (hDV : D * V = 1 - e) (hVD : V * D = 1 - e) :
    IsUnit (e + N + D) := by
  have hff : (1 - e) * (1 - e) = 1 - e := by
    calc (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
      _ = 1 - e := by rw [hee]; noncomm_ring
  have hef : e * (1 - e) = 0 := by
    calc e * (1 - e) = e - e * e := by noncomm_ring
      _ = 0 := by rw [hee]; noncomm_ring
  have hfe : (1 - e) * e = 0 := by
    calc (1 - e) * e = e - e * e := by noncomm_ring
      _ = 0 := by rw [hee]; noncomm_ring
  -- block identities
  have hfN : (1 - e) * N = N := by
    calc (1 - e) * N = (1 - e) * ((1 - e) * N * e) := by rw [hN]
      _ = ((1 - e) * (1 - e)) * N * e := by noncomm_ring
      _ = N := by rw [hff, hN]
  have hNe : N * e = N := by
    calc N * e = ((1 - e) * N * e) * e := by rw [hN]
      _ = (1 - e) * N * (e * e) := by noncomm_ring
      _ = N := by rw [hee, hN]
  have heN : e * N = 0 := by
    calc e * N = e * ((1 - e) * N * e) := by rw [hN]
      _ = (e * (1 - e)) * N * e := by noncomm_ring
      _ = 0 := by rw [hef]; noncomm_ring
  have hfD : (1 - e) * D = D := by
    calc (1 - e) * D = (1 - e) * ((1 - e) * D * (1 - e)) := by rw [hD]
      _ = ((1 - e) * (1 - e)) * D * (1 - e) := by noncomm_ring
      _ = D := by rw [hff, hD]
  have hDe : D * e = 0 := by
    calc D * e = ((1 - e) * D * (1 - e)) * e := by rw [hD]
      _ = (1 - e) * D * ((1 - e) * e) := by noncomm_ring
      _ = 0 := by rw [hfe]; noncomm_ring
  have heV : e * V = 0 := by
    calc e * V = e * ((1 - e) * V * (1 - e)) := by rw [hV]
      _ = (e * (1 - e)) * V * (1 - e) := by noncomm_ring
      _ = 0 := by rw [hef]; noncomm_ring
  have hVe : V * e = 0 := by
    calc V * e = ((1 - e) * V * (1 - e)) * e := by rw [hV]
      _ = (1 - e) * V * ((1 - e) * e) := by noncomm_ring
      _ = 0 := by rw [hfe]; noncomm_ring
  have hNV : N * V = 0 := by
    calc N * V = (N * e) * V := by rw [hNe]
      _ = N * (e * V) := by noncomm_ring
      _ = 0 := by rw [heV]; noncomm_ring
  have hNN : N * N = 0 := by
    calc N * N = (N * e) * ((1 - e) * N) := by rw [hNe, hfN]
      _ = N * (e * (1 - e)) * N := by noncomm_ring
      _ = 0 := by rw [hef]; noncomm_ring
  have hND : N * D = 0 := by
    calc N * D = (N * e) * ((1 - e) * D) := by rw [hNe, hfD]
      _ = N * (e * (1 - e)) * D := by noncomm_ring
      _ = 0 := by rw [hef]; noncomm_ring
  refine ⟨⟨e + N + D, e - V * N + V, ?_, ?_⟩, rfl⟩
  · calc (e + N + D) * (e - V * N + V)
        = (e * e + N * e + D * e) - ((e * V) * N + (N * V) * N + (D * V) * N)
            + (e * V + N * V + D * V) := by noncomm_ring
      _ = (e + N + 0) - (0 * N + 0 * N + (1 - e) * N) + (0 + 0 + (1 - e)) := by
          rw [hee, hNe, hDe, heV, hNV, hDV]
      _ = e + N - N + (1 - e) := by rw [hfN]; noncomm_ring
      _ = 1 := by noncomm_ring
  · calc (e - V * N + V) * (e + N + D)
        = (e * e + e * N + e * D) - (V * (N * e) + V * (N * N) + V * (N * D))
            + (V * e + V * N + V * D) := by noncomm_ring
      _ = (e + 0 + e * D) - (V * N + V * 0 + V * 0) + (0 + V * N + (1 - e)) := by
          rw [hee, heN, hNe, hNN, hND, hVe, hVD]
      _ = e + e * D - V * N + V * N + (1 - e) := by noncomm_ring
      _ = 1 := by
          have hzero : e * D = 0 := by
            calc e * D = e * ((1 - e) * D) := by rw [hfD]
              _ = (e * (1 - e)) * D := by noncomm_ring
              _ = 0 := by rw [hef]; noncomm_ring
          rw [hzero]; noncomm_ring

/-! ## Camillo–Yu: stable range 1 from unit-regularity of the regular elements

Asking the stable-range-1 condition of *every* nilpotent of a corner would be more than Ara's
proof needs, and more than is true in a general ring: by `exists_unit_of_isStableRange1_elem`
below, a nilpotent satisfying the stable-range-1 condition and happening to be von Neumann regular
is automatically unit-regular, and Ara–O'Meara [*The nilpotent regular element problem*,
arXiv:1509.08862] exhibit a ring with a regular nilpotent element that is **not** unit-regular.

This section therefore follows the sharper route of Ara's own Theorem 4:

* Camillo–Yu [Trans. Amer. Math. Soc. **347** (1995), Lemma 2 and Theorem 3] reduce stable
  range 1 for an exchange ring to the unit-regularity of its *regular* elements;
* Ara's Theorem 3 (Fitting) reduces that to the unit-regularity of the *regular nilpotent*
  elements of the corners — his Theorem 2, isolated here as
  `NilpotentRegularCornerUnitRegular`.

Everything in this section is elementwise algebra; the exchange property is not
assumed but *derived*, in the only form Camillo–Yu's Lemma 2 uses (Nicholson's left-handed
criterion (4), `exists_left_witnesses`), directly from the Azumaya/Drazin idempotent.
-/

/-- The complementary Fitting block is nilpotent: if `e` is an idempotent commuting with `a` and
`aᵏ e = aᵏ`, then `(a - a e)ᵏ = 0`. -/
theorem sub_mul_pow_eq_zero {a e : R} {k : ℕ} (hk : 0 < k) (hee : e * e = e)
    (hcomm : a * e = e * a) (hpow : a ^ k * e = a ^ k) : (a - a * e) ^ k = 0 := by
  have hea : e * a = a * e := hcomm.symm
  have hstep : ∀ t : ℕ, (a - a * e) ^ (t + 1) = a ^ (t + 1) - a ^ (t + 1) * e := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc (a - a * e) ^ (t + 1 + 1) = (a - a * e) ^ (t + 1) * (a - a * e) := by rw [pow_succ]
        _ = (a ^ (t + 1) - a ^ (t + 1) * e) * (a - a * e) := by rw [ih]
        _ = a ^ (t + 1) * a - a ^ (t + 1) * (a * e) - a ^ (t + 1) * (e * a)
              + a ^ (t + 1) * ((e * a) * e) := by noncomm_ring
        _ = a ^ (t + 1) * a - a ^ (t + 1) * (a * e) - a ^ (t + 1) * (a * e)
              + a ^ (t + 1) * ((a * e) * e) := by rw [hea]
        _ = a ^ (t + 1) * a - a ^ (t + 1) * (a * e) - a ^ (t + 1) * (a * e)
              + a ^ (t + 1) * (a * (e * e)) := by noncomm_ring
        _ = a ^ (t + 1 + 1) - a ^ (t + 1 + 1) * e := by
            rw [hee, pow_succ a (t + 1)]; noncomm_ring
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_pos hk).symm⟩
  rw [hstep t, hpow, sub_self]

/-- `a * e` is invertible *inside the corner* `eRe`: the one-sided witness `a e y = e` of
`exists_commuting_idempotent` upgrades to a two-sided inverse `w = e y e` of `a e` in `eRe`,
using Dedekind-finiteness. -/
theorem exists_corner_inverse (hdf : ∀ u v : R, u * v = 1 → v * u = 1)
    {a e y : R} (hee : e * e = e) (hcomm : a * e = e * a) (haey : a * e * y = e) :
    ∃ w : R, e * w * e = w ∧ (a * e) * w = e ∧ w * (a * e) = e := by
  have hea : e * a = a * e := hcomm.symm
  have hu1 : (a * e) * (e * y * e) = e := by
    calc (a * e) * (e * y * e) = a * (e * e) * y * e := by noncomm_ring
      _ = a * e * y * e := by rw [hee]
      _ = e * e := by rw [haey]
      _ = e := hee
  have hu2 : (a * e) * (1 - e) = 0 := by
    calc (a * e) * (1 - e) = a * e - a * (e * e) := by noncomm_ring
      _ = 0 := by rw [hee]; noncomm_ring
  have hu3 : (1 - e) * (e * y * e) = 0 := by
    calc (1 - e) * (e * y * e) = e * y * e - (e * e) * (y * e) := by noncomm_ring
      _ = 0 := by rw [hee]; noncomm_ring
  have hu4 : (1 - e) * (1 - e) = 1 - e := by
    calc (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
      _ = 1 - e := by rw [hee]; noncomm_ring
  have huv : (a * e + (1 - e)) * (e * y * e + (1 - e)) = 1 := by
    calc (a * e + (1 - e)) * (e * y * e + (1 - e))
        = (a * e) * (e * y * e) + (a * e) * (1 - e) + (1 - e) * (e * y * e)
            + (1 - e) * (1 - e) := by noncomm_ring
      _ = e + 0 + 0 + (1 - e) := by rw [hu1, hu2, hu3, hu4]
      _ = 1 := by noncomm_ring
  have hvu := hdf _ _ huv
  have hz1 : (e * y * e) * (1 - e) = 0 := by
    calc (e * y * e) * (1 - e) = e * y * e - e * y * (e * e) := by noncomm_ring
      _ = 0 := by rw [hee]; noncomm_ring
  have hz2 : (1 - e) * (a * e) = 0 := by
    calc (1 - e) * (a * e) = a * e - (e * a) * e := by noncomm_ring
      _ = a * e - (a * e) * e := by rw [hea]
      _ = a * e - a * (e * e) := by noncomm_ring
      _ = 0 := by rw [hee]; noncomm_ring
  have hexp : (e * y * e) * (a * e) + (1 - e) = 1 := by
    calc (e * y * e) * (a * e) + (1 - e)
        = (e * y * e) * (a * e) + (e * y * e) * (1 - e) + (1 - e) * (a * e)
            + (1 - e) * (1 - e) := by rw [hz1, hz2, hu4]; noncomm_ring
      _ = (e * y * e + (1 - e)) * (a * e + (1 - e)) := by noncomm_ring
      _ = 1 := hvu
  refine ⟨e * y * e, ?_, hu1, ?_⟩
  · calc e * (e * y * e) * e = (e * e) * y * (e * e) := by noncomm_ring
      _ = e * y * e := by rw [hee]
  · have := eq_sub_of_add_eq hexp
    rw [sub_sub_cancel] at this
    exact this

/-- **Nicholson's suitability criterion (4), left-handed**, for every element of a strongly
π-regular ring: for each `c` there is an idempotent `g` with `g ∈ Rc` and `1 - g ∈ R(1-c)`.

This is the only consequence of the exchange property that Camillo–Yu's Lemma 2 uses, and it is
immediate from the Azumaya/Drazin idempotent `g = e` of `exists_commuting_idempotent`: that `e`
is *already* of the form `w c` (left witness), and `1 - e = (1 - N)⁻¹ (1 - e) (1 - c)` where
`N = c - c e` is the nilpotent Fitting block, because `(1-e)(1-c) = (1-N)(1-e)`. -/
theorem exists_left_witnesses
    (H : ∀ x : R, ∃ (n : ℕ) (y : R), 0 < n ∧ x ^ n = x ^ (n + 1) * y) (c : R) :
    ∃ g r s : R, g * g = g ∧ g = r * c ∧ 1 - g = s * (1 - c) := by
  obtain ⟨k, e, y, w, hk, hee, hcomm, haey, hpow, hew⟩ := exists_commuting_idempotent H c
  have hea : e * c = c * e := hcomm.symm
  have hnil : IsNilpotent (c - c * e) := ⟨k, sub_mul_pow_eq_zero hk hee hcomm hpow⟩
  obtain ⟨U, hU⟩ := hnil.isUnit_one_sub
  have hkey : (1 - e) * (1 - c) = (1 - (c - c * e)) * (1 - e) := by
    calc (1 - e) * (1 - c) = 1 - e - c + e * c := by noncomm_ring
      _ = 1 - e - c + c * e := by rw [hea]
      _ = (1 - (c - c * e)) * (1 - e) + (c * (e * e) - c * e) := by noncomm_ring
      _ = (1 - (c - c * e)) * (1 - e) := by rw [hee]; noncomm_ring
  refine ⟨e, w, ((U⁻¹ : Rˣ) : R) * (1 - e), hee, hew, ?_⟩
  calc 1 - e = ((U⁻¹ : Rˣ) : R) * ((U : R) * (1 - e)) := by
        rw [← mul_assoc, U.inv_mul, one_mul]
    _ = ((U⁻¹ : Rˣ) : R) * ((1 - (c - c * e)) * (1 - e)) := by rw [hU]
    _ = ((U⁻¹ : Rˣ) : R) * ((1 - e) * (1 - c)) := by rw [hkey]
    _ = (((U⁻¹ : Rˣ) : R) * (1 - e)) * (1 - c) := by rw [mul_assoc]

/-- **Camillo–Yu, Lemma 2** (left-handed): in a strongly π-regular ring it is enough to verify
the stable-range-1 condition when the complementary element is an *idempotent*. -/
theorem isStableRange1_of_idempotent
    (H : ∀ x : R, ∃ (n : ℕ) (y : R), 0 < n ∧ x ^ n = x ^ (n + 1) * y)
    (hid : ∀ a e x : R, e * e = e → x * a + e = 1 → ∃ y : R, IsUnit (a + y * e)) :
    IsStableRange1 R := by
  intro a b x hx
  obtain ⟨g, r, s, hgg, hgr, hgs⟩ := exists_left_witnesses H (x * a)
  have hb : 1 - x * a = b := by rw [← hx]; abel
  rw [hb] at hgs
  have hee : (1 - g) * (1 - g) = 1 - g := by
    calc (1 - g) * (1 - g) = 1 - g - g + g * g := by noncomm_ring
      _ = 1 - g := by rw [hgg]; abel
  have hxg : (r * x) * a + (1 - g) = 1 := by rw [mul_assoc, ← hgr]; abel
  obtain ⟨y, hy⟩ := hid a (1 - g) (r * x) hee hxg
  rw [hgs, ← mul_assoc] at hy
  exact ⟨y * s, hy⟩

/-- **Camillo–Yu, Theorem 3, the computation**: if `x a + e = 1` with `e` idempotent, `a` is
regular with `a x a = a` and `a` is unit-regular (`a u a = a` with `u` invertible), then
`u a - e` is an involution and `a - u⁻¹ e = u⁻¹ (u a - e)` is a unit. -/
theorem exists_isUnit_add_mul_of_unitRegular {a e x u v : R}
    (hee : e * e = e) (hx : x * a + e = 1) (hreg : a * x * a = a)
    (huv : u * v = 1) (hvu : v * u = 1) (haua : a * u * a = a) :
    ∃ y : R, IsUnit (a + y * e) := by
  have hxa : x * a = 1 - e := by rw [← hx]; abel
  have hae : a * e = 0 := by
    calc a * e = a * (1 - x * a) := by rw [hxa]; noncomm_ring
      _ = a - a * x * a := by noncomm_ring
      _ = 0 := by rw [hreg]; abel
  have h1 : (1 - e) * (u * a) = 1 - e := by
    calc (1 - e) * (u * a) = (x * a) * (u * a) := by rw [hxa]
      _ = x * (a * u * a) := by noncomm_ring
      _ = x * a := by rw [haua]
      _ = 1 - e := hxa
  have h2 : e * (u * a) = u * a - 1 + e := by
    have h1' : (u * a - 1 + e) - e * (u * a) = 0 := by
      calc (u * a - 1 + e) - e * (u * a) = (1 - e) * (u * a) - (1 - e) := by noncomm_ring
        _ = 0 := by rw [h1]; abel
    exact (eq_of_sub_eq_zero h1').symm
  have hinv : (u * a - e) * (u * a - e) = 1 := by
    calc (u * a - e) * (u * a - e)
        = u * (a * u * a) - u * (a * e) - e * (u * a) + e * e := by noncomm_ring
      _ = u * a - u * 0 - (u * a - 1 + e) + e := by rw [haua, hae, h2, hee]
      _ = 1 := by noncomm_ring
  have hvunit : IsUnit v := ⟨⟨v, u, hvu, huv⟩, rfl⟩
  have hwunit : IsUnit (u * a - e) := ⟨⟨u * a - e, u * a - e, hinv, hinv⟩, rfl⟩
  refine ⟨-v, ?_⟩
  have hrw : a + (-v) * e = v * (u * a - e) := by
    calc a + (-v) * e = (v * u) * a - v * e := by rw [hvu]; noncomm_ring
      _ = v * (u * a - e) := by noncomm_ring
  rw [hrw]
  exact hvunit.mul hwunit

/-- **Camillo–Yu, Theorem 3** (the direction that is used), for strongly π-regular rings: if
every von Neumann regular element of `R` is unit-regular, then `R` has stable range 1.

The passage from a general `a` to a regular one is Camillo–Yu's trick: with `x a + e = 1` and
`e` idempotent, `a' := a - a e = a (x a)` satisfies `x a' + e = 1` *and* `a' x a' = a'`, while
`a + y e` and `a' + y' e` differ only by the replacement `y = y' - a`. -/
theorem isStableRange1_of_forall_regular_unitRegular
    (H : ∀ x : R, ∃ (n : ℕ) (y : R), 0 < n ∧ x ^ n = x ^ (n + 1) * y)
    (hUR : ∀ a b : R, a * b * a = a → ∃ u v : R, u * v = 1 ∧ v * u = 1 ∧ a * u * a = a) :
    IsStableRange1 R := by
  refine isStableRange1_of_idempotent H ?_
  intro a e x hee hxe
  have hxa : x * a = 1 - e := by rw [← hxe]; abel
  have hxa' : x * (a - a * e) = 1 - e := by
    calc x * (a - a * e) = x * a - (x * a) * e := by noncomm_ring
      _ = (1 - e) - (1 - e) * e := by rw [hxa]
      _ = (1 - e) - (e - e * e) := by noncomm_ring
      _ = 1 - e := by rw [hee]; abel
  have hx' : x * (a - a * e) + e = 1 := by rw [hxa']; abel
  have hreg : (a - a * e) * x * (a - a * e) = a - a * e := by
    calc (a - a * e) * x * (a - a * e) = (a - a * e) * (x * (a - a * e)) := by noncomm_ring
      _ = (a - a * e) * (1 - e) := by rw [hxa']
      _ = a - a * e - (a * e - a * (e * e)) := by noncomm_ring
      _ = a - a * e := by rw [hee]; abel
  obtain ⟨u, v, huv, hvu, haua⟩ := hUR (a - a * e) x hreg
  obtain ⟨y, hy⟩ := exists_isUnit_add_mul_of_unitRegular hee hx' hreg huv hvu haua
  refine ⟨y - a, ?_⟩
  have hrw : a + (y - a) * e = (a - a * e) + y * e := by noncomm_ring
  rw [hrw]
  exact hy

/-! ## Ara's Theorem 3, and the residual Theorem 2 -/

/-- **The corner form of Ara's Theorem 2**: every *regular* nilpotent element of every corner
`fRf` of `R` is unit-regular *in that corner*.

Stated `R`-internally: `f` is an idempotent, `A` and `B` lie in `fRf`, `A` is nilpotent and
regular there (`A B A = A`), and the conclusion produces `U ∈ fRf` which is invertible in `fRf`
(spelled `IsUnit (U + (1 - f))`) with `A U A = A`.

Ara proves this for every **exchange** ring [Proc. AMS **124** (1996), Theorem 2], by the
infinite exchange-property construction of his Lemma 1; strongly π-regular rings are exchange,
and corners of exchange rings are exchange. It is *not* true in an arbitrary ring: Ara–O'Meara,
*The nilpotent regular element problem* (arXiv:1509.08862), construct a regular nilpotent
element that is not unit-regular.

`DartLean.AraLemma1.nilpotentRegularCornerUnitRegular` proves this predicate for every strongly
π-regular ring, which is what closes `T123`. -/
def NilpotentRegularCornerUnitRegular (R : Type u) [Ring R] : Prop :=
  ∀ f A B : R, f * f = f → f * A * f = A → IsNilpotent A → f * B * f = B → A * B * A = A →
    ∃ U : R, f * U * f = U ∧ IsUnit (U + (1 - f)) ∧ A * U * A = A

/-- A block-diagonal element with both blocks invertible in their corners is a unit. -/
theorem peirce_diagonal_mul {e p q p' q' : R} (hee : e * e = e)
    (hp : e * p * e = p) (hq : (1 - e) * q * (1 - e) = q)
    (hp' : e * p' * e = p') (hq' : (1 - e) * q' * (1 - e) = q')
    (hpp : p * p' = e) (hqq : q * q' = 1 - e) :
    (p + q) * (p' + q') = 1 := by
  have hef : e * (1 - e) = 0 := by
    calc e * (1 - e) = e - e * e := by noncomm_ring
      _ = 0 := by rw [hee]; abel
  have hfe : (1 - e) * e = 0 := by
    calc (1 - e) * e = e - e * e := by noncomm_ring
      _ = 0 := by rw [hee]; abel
  have hpq' : p * q' = 0 := by
    calc p * q' = (e * p * e) * ((1 - e) * q' * (1 - e)) := by rw [hp, hq']
      _ = e * p * (e * (1 - e)) * q' * (1 - e) := by noncomm_ring
      _ = 0 := by rw [hef]; noncomm_ring
  have hqp' : q * p' = 0 := by
    calc q * p' = ((1 - e) * q * (1 - e)) * (e * p' * e) := by rw [hq, hp']
      _ = (1 - e) * q * ((1 - e) * e) * p' * e := by noncomm_ring
      _ = 0 := by rw [hfe]; noncomm_ring
  calc (p + q) * (p' + q') = p * p' + p * q' + q * p' + q * q' := by noncomm_ring
    _ = e + 0 + 0 + (1 - e) := by rw [hpp, hpq', hqp', hqq]
    _ = 1 := by noncomm_ring

/-- **Ara's Theorem 3**: in a strongly π-regular ring, a regular element is unit-regular, given
Ara's Theorem 2 for the corners (`NilpotentRegularCornerUnitRegular`).

Fitting splits `a = a e + a f` (`f = 1 - e`, `e` the Azumaya idempotent): `a e` is invertible in
`eRe`, and `A = a f` is a *regular* nilpotent of `f R f` — regular because `f b f` inverts it
there, using `f a = a f`.  Ara's Theorem 2 makes `A` unit-regular in `fRf`, and the two corner
units assemble into a unit `u = w + U` of `R` with `a u a = a`. -/
theorem exists_unit_of_regular
    (H : ∀ x : R, ∃ (n : ℕ) (y : R), 0 < n ∧ x ^ n = x ^ (n + 1) * y)
    (Hc : NilpotentRegularCornerUnitRegular R) (a b : R) (hab : a * b * a = a) :
    ∃ u v : R, u * v = 1 ∧ v * u = 1 ∧ a * u * a = a := by
  obtain ⟨k, e, y, w, hk, hee, hcomm, haey, hpow, hew⟩ := exists_commuting_idempotent H a
  obtain ⟨w₀, hw₀c, hw₀1, hw₀2⟩ := exists_corner_inverse (P45.mul_eq_one_comm H) hee hcomm haey
  have hea : e * a = a * e := hcomm.symm
  have hff : (1 - e) * (1 - e) = 1 - e := by
    calc (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
      _ = 1 - e := by rw [hee]; abel
  have hfa : (1 - e) * a = a * (1 - e) := by
    calc (1 - e) * a = a - e * a := by noncomm_ring
      _ = a - a * e := by rw [hea]
      _ = a * (1 - e) := by noncomm_ring
  have hAdef : a * (1 - e) = a - a * e := by noncomm_ring
  -- `A = a (1-e)` is a nilpotent of the corner `f R f`
  have hAc : (1 - e) * (a * (1 - e)) * (1 - e) = a * (1 - e) := by
    calc (1 - e) * (a * (1 - e)) * (1 - e) = ((1 - e) * a) * ((1 - e) * (1 - e)) := by
          noncomm_ring
      _ = (a * (1 - e)) * (1 - e) := by rw [hff, hfa]
      _ = a * ((1 - e) * (1 - e)) := by noncomm_ring
      _ = a * (1 - e) := by rw [hff]
  have hAnil : IsNilpotent (a * (1 - e)) := by
    rw [hAdef]; exact ⟨k, sub_mul_pow_eq_zero hk hee hcomm hpow⟩
  have hBc : (1 - e) * ((1 - e) * b * (1 - e)) * (1 - e) = (1 - e) * b * (1 - e) := by
    calc (1 - e) * ((1 - e) * b * (1 - e)) * (1 - e)
        = ((1 - e) * (1 - e)) * b * ((1 - e) * (1 - e)) := by noncomm_ring
      _ = (1 - e) * b * (1 - e) := by rw [hff]
  -- `A` is regular in the corner
  have hAbA : (a * (1 - e)) * b * (a * (1 - e)) = a * (1 - e) := by
    calc (a * (1 - e)) * b * (a * (1 - e)) = ((1 - e) * a) * b * (a * (1 - e)) := by rw [hfa]
      _ = (1 - e) * (a * b * a) * (1 - e) := by noncomm_ring
      _ = (1 - e) * a * (1 - e) := by rw [hab]
      _ = (a * (1 - e)) * (1 - e) := by rw [hfa]
      _ = a * ((1 - e) * (1 - e)) := by noncomm_ring
      _ = a * (1 - e) := by rw [hff]
  have hAB : (a * (1 - e)) * ((1 - e) * b * (1 - e)) * (a * (1 - e)) = a * (1 - e) := by
    calc (a * (1 - e)) * ((1 - e) * b * (1 - e)) * (a * (1 - e))
        = a * ((1 - e) * (1 - e)) * b * ((1 - e) * ((1 - e) * a)) := by rw [hfa]; noncomm_ring
      _ = a * (1 - e) * b * ((1 - e) * (a * (1 - e))) := by rw [hff, hfa]
      _ = (a * (1 - e)) * b * ((1 - e) * a) * (1 - e) := by noncomm_ring
      _ = (a * (1 - e)) * b * (a * (1 - e)) * (1 - e) := by rw [hfa]
      _ = (a * (1 - e)) * (1 - e) := by rw [hAbA]
      _ = a * ((1 - e) * (1 - e)) := by noncomm_ring
      _ = a * (1 - e) := by rw [hff]
  obtain ⟨U, hUc, hUunit, hAUA⟩ := Hc (1 - e) (a * (1 - e)) ((1 - e) * b * (1 - e))
    hff hAc hAnil hBc hAB
  have hsub : (1 : R) - (1 - e) = e := by noncomm_ring
  rw [hsub] at hUunit
  obtain ⟨W, hW⟩ := hUunit
  have hW1 : (U + e) * ((W⁻¹ : Rˣ) : R) = 1 := by rw [← hW]; exact W.mul_inv
  have hW2 : ((W⁻¹ : Rˣ) : R) * (U + e) = 1 := by rw [← hW]; exact W.inv_mul
  have hfU : (1 - e) * U = U := by
    calc (1 - e) * U = (1 - e) * ((1 - e) * U * (1 - e)) := by rw [hUc]
      _ = ((1 - e) * (1 - e)) * U * (1 - e) := by noncomm_ring
      _ = U := by rw [hff, hUc]
  have hUf : U * (1 - e) = U := by
    calc U * (1 - e) = ((1 - e) * U * (1 - e)) * (1 - e) := by rw [hUc]
      _ = (1 - e) * U * ((1 - e) * (1 - e)) := by noncomm_ring
      _ = U := by rw [hff, hUc]
  have hfe : (1 - e) * e = 0 := by
    calc (1 - e) * e = e - e * e := by noncomm_ring
      _ = 0 := by rw [hee]; abel
  have hef : e * (1 - e) = 0 := by
    calc e * (1 - e) = e - e * e := by noncomm_ring
      _ = 0 := by rw [hee]; abel
  obtain ⟨V, hVdef⟩ : ∃ V : R, V = (1 - e) * ((W⁻¹ : Rˣ) : R) * (1 - e) := ⟨_, rfl⟩
  have hVc : (1 - e) * V * (1 - e) = V := by
    rw [hVdef]
    calc (1 - e) * ((1 - e) * ((W⁻¹ : Rˣ) : R) * (1 - e)) * (1 - e)
        = ((1 - e) * (1 - e)) * ((W⁻¹ : Rˣ) : R) * ((1 - e) * (1 - e)) := by noncomm_ring
      _ = (1 - e) * ((W⁻¹ : Rˣ) : R) * (1 - e) := by rw [hff]
  have hUV : U * V = 1 - e := by
    have h1 : (1 - e) * ((U + e) * ((W⁻¹ : Rˣ) : R)) * (1 - e) = 1 - e := by
      rw [hW1, mul_one, hff]
    calc U * V = (U * (1 - e)) * ((W⁻¹ : Rˣ) : R) * (1 - e) := by rw [hVdef]; noncomm_ring
      _ = ((1 - e) * U) * ((W⁻¹ : Rˣ) : R) * (1 - e) := by rw [hUf, hfU]
      _ = (1 - e) * ((U + e) * ((W⁻¹ : Rˣ) : R)) * (1 - e)
            - ((1 - e) * e) * ((W⁻¹ : Rˣ) : R) * (1 - e) := by noncomm_ring
      _ = 1 - e := by rw [h1, hfe]; noncomm_ring
  have hVU : V * U = 1 - e := by
    have h2 : (1 - e) * (((W⁻¹ : Rˣ) : R) * (U + e)) * (1 - e) = 1 - e := by
      rw [hW2, mul_one, hff]
    calc V * U = (1 - e) * ((W⁻¹ : Rˣ) : R) * ((1 - e) * U) := by rw [hVdef]; noncomm_ring
      _ = (1 - e) * ((W⁻¹ : Rˣ) : R) * (U * (1 - e)) := by rw [hfU, hUf]
      _ = (1 - e) * (((W⁻¹ : Rˣ) : R) * (U + e)) * (1 - e)
            - (1 - e) * (((W⁻¹ : Rˣ) : R) * (e * (1 - e))) := by noncomm_ring
      _ = 1 - e := by rw [h2, hef]; noncomm_ring
  -- assemble the two corner units
  have hw₀e : e * w₀ * e = w₀ := hw₀c
  have hae_c : e * (a * e) * e = a * e := by
    calc e * (a * e) * e = (e * a) * (e * e) := by noncomm_ring
      _ = (a * e) * e := by rw [hee, hea]
      _ = a * (e * e) := by noncomm_ring
      _ = a * e := by rw [hee]
  refine ⟨w₀ + U, a * e + V, ?_, ?_, ?_⟩
  · exact peirce_diagonal_mul hee hw₀e hUc hae_c hVc hw₀2 hUV
  · exact peirce_diagonal_mul hee hae_c hVc hw₀e hUc hw₀1 hVU
  · -- `a u a = a`, block by block
    have hUae : U * (a * e) = 0 := by
      calc U * (a * e) = (U * (1 - e)) * (a * e) := by rw [hUf]
        _ = U * ((1 - e) * a) * e := by noncomm_ring
        _ = U * (a * (1 - e)) * e := by rw [hfa]
        _ = U * a * ((1 - e) * e) := by noncomm_ring
        _ = 0 := by rw [hfe]; noncomm_ring
    have haeU : (a * e) * U = 0 := by
      calc (a * e) * U = (a * e) * ((1 - e) * U) := by rw [hfU]
        _ = a * (e * (1 - e)) * U := by noncomm_ring
        _ = 0 := by rw [hef]; noncomm_ring
    have hAw₀ : (a * (1 - e)) * w₀ = 0 := by
      calc (a * (1 - e)) * w₀ = ((1 - e) * a) * (e * w₀ * e) := by rw [hfa, hw₀c]
        _ = (1 - e) * (e * a) * w₀ * e := by rw [hea]; noncomm_ring
        _ = ((1 - e) * e) * a * w₀ * e := by noncomm_ring
        _ = 0 := by rw [hfe]; noncomm_ring
    have hEae : e * (a * e) = a * e := by
      calc e * (a * e) = (e * a) * e := by noncomm_ring
        _ = a * (e * e) := by rw [hea]; noncomm_ring
        _ = a * e := by rw [hee]
    have hEA : e * (a * (1 - e)) = 0 := by
      calc e * (a * (1 - e)) = (e * a) * (1 - e) := by noncomm_ring
        _ = a * (e * (1 - e)) := by rw [hea]; noncomm_ring
        _ = 0 := by rw [hef]; noncomm_ring
    have hAUae : (a * (1 - e) * U) * (a * e) = 0 := by
      calc (a * (1 - e) * U) * (a * e) = a * (1 - e) * (U * (a * e)) := by noncomm_ring
        _ = 0 := by rw [hUae]; noncomm_ring
    have hmid : a * (w₀ + U) = e + a * (1 - e) * U := by
      calc a * (w₀ + U)
          = (a * e) * w₀ + (a * e) * U + (a * (1 - e)) * w₀ + (a * (1 - e)) * U := by
            noncomm_ring
        _ = e + 0 + 0 + a * (1 - e) * U := by rw [hw₀1, haeU, hAw₀]
        _ = e + a * (1 - e) * U := by noncomm_ring
    calc a * (w₀ + U) * a = (a * (w₀ + U)) * a := by noncomm_ring
      _ = (e + a * (1 - e) * U) * a := by rw [hmid]
      _ = (e + a * (1 - e) * U) * (a * e + a * (1 - e)) := by noncomm_ring
      _ = e * (a * e) + e * (a * (1 - e)) + (a * (1 - e) * U) * (a * e)
            + (a * (1 - e) * U) * (a * (1 - e)) := by noncomm_ring
      _ = a * e + 0 + 0 + a * (1 - e) := by rw [hEae, hEA, hAUae, hAUA]
      _ = a := by noncomm_ring

/-- **Ara's Theorem 4**, reduced to his Theorem 2: a strongly π-regular ring in which every
regular nilpotent element of every corner is unit-regular in that corner has stable range 1. -/
theorem isStableRange1_of_nilpotentRegularCorner
    (H : ∀ x : R, ∃ (n : ℕ) (y : R), 0 < n ∧ x ^ n = x ^ (n + 1) * y)
    (Hc : NilpotentRegularCornerUnitRegular R) : IsStableRange1 R :=
  isStableRange1_of_forall_regular_unitRegular H (fun a b hab => exists_unit_of_regular H Hc a b
    hab)

/-- **A regular element satisfying the stable-range-1 condition is unit-regular.**

Take `x = b` and the complementary element `1 - b a` (an idempotent, since `a b a = a`): a
witness `u = a + y (1 - b a)` for the stable-range-1 condition satisfies `u (b a) = a`, so
`a = u (ba)` is a unit times an idempotent, i.e. `a u⁻¹ a = a`.

Consequence (relevant to `T123`): the "cheap" elementwise guess — that
*every* nilpotent of *every* ring satisfies the stable-range-1 condition — is **false**, because
it would make every regular nilpotent element of every ring unit-regular, contradicting the
counterexample of Ara–O'Meara, arXiv:1509.08862. -/
theorem exists_unit_of_isStableRange1_elem {a b : R} (hab : a * b * a = a)
    (hsr : ∀ x c : R, x * a + c = 1 → ∃ y : R, IsUnit (a + y * c)) :
    ∃ u : R, IsUnit u ∧ a * u * a = a := by
  obtain ⟨y, hy⟩ := hsr b (1 - b * a) (by abel)
  obtain ⟨W, hW⟩ := hy
  have hidem : (b * a) * (b * a) = b * a := by
    calc (b * a) * (b * a) = b * (a * b * a) := by noncomm_ring
      _ = b * a := by rw [hab]
  have hkey : (a + y * (1 - b * a)) * (b * a) = a := by
    calc (a + y * (1 - b * a)) * (b * a)
        = a * b * a + y * (b * a - (b * a) * (b * a)) := by noncomm_ring
      _ = a + y * (b * a - b * a) := by rw [hab, hidem]
      _ = a := by noncomm_ring
  refine ⟨((W⁻¹ : Rˣ) : R), (W⁻¹).isUnit, ?_⟩
  have ha : a = (W : R) * (b * a) := by rw [hW]; exact hkey.symm
  calc a * ((W⁻¹ : Rˣ) : R) * a
      = ((W : R) * (b * a)) * ((W⁻¹ : Rˣ) : R) * ((W : R) * (b * a)) := by rw [← ha]
    _ = (W : R) * (b * a) * (((W⁻¹ : Rˣ) : R) * (W : R)) * (b * a) := by noncomm_ring
    _ = (W : R) * ((b * a) * (b * a)) := by rw [W.inv_mul]; noncomm_ring
    _ = (W : R) * (b * a) := by rw [hidem]
    _ = a := ha.symm


/-! ## Ara's Theorem 2 in the square-zero case, in an arbitrary ring

The case `A² = 0` of Ara's Theorem 2 is provable in *every* ring (this section), while for higher
    nilpotency index Ara–O'Meara [arXiv:1509.08862] exhibit a
regular nilpotent element that is not unit-regular.
-/

/-- Assembling a symmetry out of an off-diagonal pair `A, p` and a diagonal complement `g`. -/
theorem mul_self_of_offDiagonal {A p g s : R} (hAA : A * A = 0) (hpp : p * p = 0)
    (hAg : A * g = 0) (hgA : g * A = 0) (hpg : p * g = 0) (hgp : g * p = 0) (hgg : g * g = g)
    (hsum : A * p + p * A + g = s) : (A + p + g) * (A + p + g) = s := by
  calc (A + p + g) * (A + p + g)
      = A * A + A * p + A * g + p * A + p * p + p * g + g * A + g * p + g * g := by noncomm_ring
    _ = 0 + A * p + 0 + p * A + 0 + 0 + 0 + 0 + g := by
        rw [hAA, hpp, hAg, hgA, hpg, hgp, hgg]
    _ = A * p + p * A + g := by abel
    _ = s := hsum

/-- An element of a corner `fRf` which squares to the identity `f` of that corner is invertible
in `R` after adding back `1 - f`. -/
theorem isUnit_of_corner_mul_self {f U : R} (hff : f * f = f) (hUc : f * U * f = U)
    (hUU : U * U = f) : IsUnit (U + (1 - f)) := by
  have hfU : f * U = U := by
    calc f * U = f * (f * U * f) := by rw [hUc]
      _ = (f * f) * U * f := by noncomm_ring
      _ = U := by rw [hff, hUc]
  have hUf : U * f = U := by
    calc U * f = (f * U * f) * f := by rw [hUc]
      _ = f * U * (f * f) := by noncomm_ring
      _ = U := by rw [hff, hUc]
  have hinv : (U + (1 - f)) * (U + (1 - f)) = 1 := by
    calc (U + (1 - f)) * (U + (1 - f))
        = U * U + (U - U * f) + (U - f * U) + (1 - f - f + f * f) := by noncomm_ring
      _ = f + (U - U) + (U - U) + (1 - f - f + f) := by rw [hUU, hUf, hfU, hff]
      _ = 1 := by noncomm_ring
  exact ⟨⟨U + (1 - f), U + (1 - f), hinv, hinv⟩, rfl⟩

/-- **Ara's Theorem 2 for square-zero elements, in an arbitrary ring**: a regular element `A` of
a corner `fRf` with `A² = 0` is unit-regular in that corner, the witness being an involution.

The construction is the classical one behind "square-zero regular elements are unit-regular":
with `B` normalized so that `A B A = A` and `B A B = B`, the idempotents `e = A B` and
`q = B A` satisfy `q e = 0` (this is where `A² = 0` enters), so `h = (f - e) q` is an idempotent
*orthogonal* to `e`, and `A ∈ eRh`, `p = (f - e) B ∈ hRe` implement `A p = e`, `p A = h`.  The
element `U = A + p + g`, `g = f - e - h`, swaps the two summands and fixes the rest; it is an
involution of `fRf` with `A U A = A`. -/
theorem exists_involution_of_regular_sq_zero {f A B : R}
    (hff : f * f = f) (hfA : f * A = A) (hAf : A * f = A) (hfB : f * B = B) (hBf : B * f = B)
    (hABA : A * B * A = A) (hBAB : B * A * B = B) (hAA : A * A = 0) :
    ∃ U : R, f * U * f = U ∧ U * U = f ∧ A * U * A = A := by
  have hABA2 : A * (B * A) = A := by rw [← mul_assoc]; exact hABA
  have hBAB2 : B * (A * B) = B := by rw [← mul_assoc]; exact hBAB
  -- the two orthogonal idempotents `e = A B` and `h = (f - e) (B A)`
  have hee : (A * B) * (A * B) = A * B := by
    calc (A * B) * (A * B) = (A * B * A) * B := by noncomm_ring
      _ = A * B := by rw [hABA]
  have hfe : f * (A * B) = A * B := by rw [← mul_assoc, hfA]
  have hef : (A * B) * f = A * B := by rw [mul_assoc, hBf]
  have hqq : (B * A) * (B * A) = B * A := by
    calc (B * A) * (B * A) = (B * A * B) * A := by noncomm_ring
      _ = B * A := by rw [hBAB]
  have hqe : (B * A) * (A * B) = 0 := by
    calc (B * A) * (A * B) = B * (A * A) * B := by noncomm_ring
      _ = 0 := by rw [hAA]; noncomm_ring
  have hqf : (B * A) * f = B * A := by rw [mul_assoc, hAf]
  have hfq : f * (B * A) = B * A := by rw [← mul_assoc, hfB]
  have hhh : ((f - A * B) * (B * A)) * ((f - A * B) * (B * A))
      = (f - A * B) * (B * A) := by
    calc ((f - A * B) * (B * A)) * ((f - A * B) * (B * A))
        = (f - A * B) * ((B * A) * f - (B * A) * (A * B)) * (B * A) := by noncomm_ring
      _ = (f - A * B) * ((B * A) * (B * A)) := by rw [hqf, hqe]; noncomm_ring
      _ = (f - A * B) * (B * A) := by rw [hqq]
  have heh : (A * B) * ((f - A * B) * (B * A)) = 0 := by
    calc (A * B) * ((f - A * B) * (B * A))
        = ((A * B) * f - (A * B) * (A * B)) * (B * A) := by noncomm_ring
      _ = 0 := by rw [hef, hee]; noncomm_ring
  have hhe : ((f - A * B) * (B * A)) * (A * B) = 0 := by
    calc ((f - A * B) * (B * A)) * (A * B) = (f - A * B) * ((B * A) * (A * B)) := by
          noncomm_ring
      _ = 0 := by rw [hqe]; noncomm_ring
  have hfh : f * ((f - A * B) * (B * A)) = (f - A * B) * (B * A) := by
    calc f * ((f - A * B) * (B * A)) = (f * f - f * (A * B)) * (B * A) := by noncomm_ring
      _ = (f - A * B) * (B * A) := by rw [hff, hfe]
  have hhf : ((f - A * B) * (B * A)) * f = (f - A * B) * (B * A) := by
    calc ((f - A * B) * (B * A)) * f = (f - A * B) * ((B * A) * f) := by noncomm_ring
      _ = (f - A * B) * (B * A) := by rw [hqf]
  -- the diagonal complement `g = f - e - h` is idempotent
  have hkk : ((A * B) + (f - A * B) * (B * A)) * ((A * B) + (f - A * B) * (B * A))
      = (A * B) + (f - A * B) * (B * A) := by
    calc ((A * B) + (f - A * B) * (B * A)) * ((A * B) + (f - A * B) * (B * A))
        = (A * B) * (A * B) + (A * B) * ((f - A * B) * (B * A))
          + ((f - A * B) * (B * A)) * (A * B)
          + ((f - A * B) * (B * A)) * ((f - A * B) * (B * A)) := by noncomm_ring
      _ = (A * B) + 0 + 0 + (f - A * B) * (B * A) := by rw [hee, heh, hhe, hhh]
      _ = (A * B) + (f - A * B) * (B * A) := by noncomm_ring
  have hfk : f * ((A * B) + (f - A * B) * (B * A)) = (A * B) + (f - A * B) * (B * A) := by
    calc f * ((A * B) + (f - A * B) * (B * A)) = f * (A * B) + f * ((f - A * B) * (B * A)) := by
          noncomm_ring
      _ = (A * B) + (f - A * B) * (B * A) := by rw [hfe, hfh]
  have hkf : ((A * B) + (f - A * B) * (B * A)) * f = (A * B) + (f - A * B) * (B * A) := by
    calc ((A * B) + (f - A * B) * (B * A)) * f = (A * B) * f + ((f - A * B) * (B * A)) * f := by
          noncomm_ring
      _ = (A * B) + (f - A * B) * (B * A) := by rw [hef, hhf]
  have hgg : (f - ((A * B) + (f - A * B) * (B * A))) * (f - ((A * B) + (f - A * B) * (B * A)))
      = f - ((A * B) + (f - A * B) * (B * A)) := by
    calc (f - ((A * B) + (f - A * B) * (B * A))) * (f - ((A * B) + (f - A * B) * (B * A)))
        = f * f - f * ((A * B) + (f - A * B) * (B * A))
          - ((A * B) + (f - A * B) * (B * A)) * f
          + ((A * B) + (f - A * B) * (B * A)) * ((A * B) + (f - A * B) * (B * A)) := by
            noncomm_ring
      _ = f - ((A * B) + (f - A * B) * (B * A)) - ((A * B) + (f - A * B) * (B * A))
            + ((A * B) + (f - A * B) * (B * A)) := by rw [hff, hfk, hkf, hkk]
      _ = f - ((A * B) + (f - A * B) * (B * A)) := by noncomm_ring
  -- the off-diagonal pair
  have hAp : A * ((f - A * B) * B) = A * B := by
    calc A * ((f - A * B) * B) = (A * f) * B - (A * A) * (B * B) := by noncomm_ring
      _ = A * B := by rw [hAf, hAA]; noncomm_ring
  have hpA : ((f - A * B) * B) * A = (f - A * B) * (B * A) := by noncomm_ring
  have hpp : ((f - A * B) * B) * ((f - A * B) * B) = 0 := by
    calc ((f - A * B) * B) * ((f - A * B) * B)
        = (f - A * B) * (B * f - B * A * B) * B := by noncomm_ring
      _ = 0 := by rw [hBf, hBAB]; noncomm_ring
  have hAg : A * (f - ((A * B) + (f - A * B) * (B * A))) = 0 := by
    calc A * (f - ((A * B) + (f - A * B) * (B * A)))
        = A * f - (A * A) * B - ((A * f) * (B * A) - (A * A) * (B * (B * A))) := by noncomm_ring
      _ = A - 0 - (A * (B * A) - 0) := by rw [hAf, hAA]; noncomm_ring
      _ = 0 := by rw [hABA2]; abel
  have hgA : (f - ((A * B) + (f - A * B) * (B * A))) * A = 0 := by
    calc (f - ((A * B) + (f - A * B) * (B * A))) * A
        = f * A - A * B * A - (f - A * B) * B * (A * A) := by noncomm_ring
      _ = A - A - 0 := by rw [hfA, hABA, hAA]; noncomm_ring
      _ = 0 := by abel
  have hpe : ((f - A * B) * B) * (A * B) = (f - A * B) * B := by
    calc ((f - A * B) * B) * (A * B) = (f - A * B) * (B * (A * B)) := by noncomm_ring
      _ = (f - A * B) * B := by rw [hBAB2]
  have hph : ((f - A * B) * B) * ((f - A * B) * (B * A)) = 0 := by
    calc ((f - A * B) * B) * ((f - A * B) * (B * A))
        = ((f - A * B) * (B * f - B * A * B)) * (B * A) := by noncomm_ring
      _ = 0 := by rw [hBf, hBAB]; noncomm_ring
  have hpg : ((f - A * B) * B) * (f - ((A * B) + (f - A * B) * (B * A))) = 0 := by
    calc ((f - A * B) * B) * (f - ((A * B) + (f - A * B) * (B * A)))
        = ((f - A * B) * (B * f)) - ((f - A * B) * B) * (A * B)
          - ((f - A * B) * B) * ((f - A * B) * (B * A)) := by noncomm_ring
      _ = (f - A * B) * B - (f - A * B) * B - 0 := by rw [hBf, hpe, hph]
      _ = 0 := by abel
  have hep : (A * B) * ((f - A * B) * B) = 0 := by
    calc (A * B) * ((f - A * B) * B) = ((A * B) * f - (A * B) * (A * B)) * B := by noncomm_ring
      _ = 0 := by rw [hef, hee]; noncomm_ring
  have hhp : ((f - A * B) * (B * A)) * ((f - A * B) * B) = (f - A * B) * B := by
    calc ((f - A * B) * (B * A)) * ((f - A * B) * B)
        = (f - A * B) * ((B * A) * f - (B * A) * (A * B)) * B := by noncomm_ring
      _ = (f - A * B) * ((B * A) * B) := by rw [hqf, hqe]; noncomm_ring
      _ = (f - A * B) * B := by rw [show (B * A) * B = B from hBAB]
  have hgp : (f - ((A * B) + (f - A * B) * (B * A))) * ((f - A * B) * B) = 0 := by
    calc (f - ((A * B) + (f - A * B) * (B * A))) * ((f - A * B) * B)
        = (f * f - f * (A * B)) * B - (A * B) * ((f - A * B) * B)
          - ((f - A * B) * (B * A)) * ((f - A * B) * B) := by noncomm_ring
      _ = (f - A * B) * B - 0 - (f - A * B) * B := by rw [hff, hfe, hep, hhp]
      _ = 0 := by abel
  refine ⟨A + (f - A * B) * B + (f - ((A * B) + (f - A * B) * (B * A))), ?_, ?_, ?_⟩
  · have h1 : f * ((f - A * B) * B) = (f - A * B) * B := by
      calc f * ((f - A * B) * B) = (f * f - f * (A * B)) * B := by noncomm_ring
        _ = (f - A * B) * B := by rw [hff, hfe]
    have h2 : ((f - A * B) * B) * f = (f - A * B) * B := by
      calc ((f - A * B) * B) * f = (f - A * B) * (B * f) := by noncomm_ring
        _ = (f - A * B) * B := by rw [hBf]
    have h3 : f * (f - ((A * B) + (f - A * B) * (B * A)))
        = f - ((A * B) + (f - A * B) * (B * A)) := by
      calc f * (f - ((A * B) + (f - A * B) * (B * A)))
          = f * f - f * ((A * B) + (f - A * B) * (B * A)) := by noncomm_ring
        _ = f - ((A * B) + (f - A * B) * (B * A)) := by rw [hff, hfk]
    have h4 : (f - ((A * B) + (f - A * B) * (B * A))) * f
        = f - ((A * B) + (f - A * B) * (B * A)) := by
      calc (f - ((A * B) + (f - A * B) * (B * A))) * f
          = f * f - ((A * B) + (f - A * B) * (B * A)) * f := by noncomm_ring
        _ = f - ((A * B) + (f - A * B) * (B * A)) := by rw [hff, hkf]
    calc f * (A + (f - A * B) * B + (f - ((A * B) + (f - A * B) * (B * A)))) * f
        = (f * A) * f + (f * ((f - A * B) * B)) * f
          + (f * (f - ((A * B) + (f - A * B) * (B * A)))) * f := by noncomm_ring
      _ = A * f + ((f - A * B) * B) * f + (f - ((A * B) + (f - A * B) * (B * A))) * f := by
          rw [hfA, h1, h3]
      _ = A + (f - A * B) * B + (f - ((A * B) + (f - A * B) * (B * A))) := by
          rw [hAf, h2, h4]
  · refine mul_self_of_offDiagonal hAA hpp hAg hgA hpg hgp hgg ?_
    rw [hAp, hpA]; abel
  · calc A * (A + (f - A * B) * B + (f - ((A * B) + (f - A * B) * (B * A)))) * A
        = (A * A) * A + (A * ((f - A * B) * B)) * A
          + (A * (f - ((A * B) + (f - A * B) * (B * A)))) * A := by noncomm_ring
      _ = 0 * A + (A * B) * A + 0 * A := by rw [hAA, hAp, hAg]
      _ = A * B * A := by noncomm_ring
      _ = A := hABA

/-- **The residual hypothesis holds for the square-zero elements, in every ring.**  Together with
Ara–O'Meara's counterexample for higher nilpotency index, this locates exactly where the
exchange (here: strong π-regularity) hypothesis of Ara's Theorem 2 becomes indispensable. -/
theorem exists_unit_of_regular_sq_zero {f A B : R} (hff : f * f = f) (hAc : f * A * f = A)
    (hBc : f * B * f = B) (hABA : A * B * A = A) (hAA : A * A = 0) :
    ∃ U : R, f * U * f = U ∧ IsUnit (U + (1 - f)) ∧ A * U * A = A := by
  have hfA : f * A = A := by
    calc f * A = f * (f * A * f) := by rw [hAc]
      _ = (f * f) * A * f := by noncomm_ring
      _ = A := by rw [hff, hAc]
  have hAf : A * f = A := by
    calc A * f = (f * A * f) * f := by rw [hAc]
      _ = f * A * (f * f) := by noncomm_ring
      _ = A := by rw [hff, hAc]
  have hfB : f * B = B := by
    calc f * B = f * (f * B * f) := by rw [hBc]
      _ = (f * f) * B * f := by noncomm_ring
      _ = B := by rw [hff, hBc]
  have hBf : B * f = B := by
    calc B * f = (f * B * f) * f := by rw [hBc]
      _ = f * B * (f * f) := by noncomm_ring
      _ = B := by rw [hff, hBc]
  -- normalise `B` to `B A B`
  have hABA' : A * (B * A * B) * A = A := by
    calc A * (B * A * B) * A = (A * B * A) * (B * A) := by noncomm_ring
      _ = A * B * A := by rw [hABA, ← mul_assoc]; exact hABA
      _ = A := hABA
  have hBAB' : (B * A * B) * A * (B * A * B) = B * A * B := by
    calc (B * A * B) * A * (B * A * B) = (B * (A * B * A)) * (B * A * B) := by noncomm_ring
      _ = (B * A) * (B * A * B) := by rw [hABA]
      _ = B * (A * B * A) * B := by noncomm_ring
      _ = B * A * B := by rw [hABA]
  have hfB' : f * (B * A * B) = B * A * B := by rw [← mul_assoc, ← mul_assoc, hfB]
  have hBf' : (B * A * B) * f = B * A * B := by rw [mul_assoc, mul_assoc, hBf, ← mul_assoc]
  obtain ⟨U, hUc, hUU, hAUA⟩ :=
    exists_involution_of_regular_sq_zero hff hfA hAf hfB' hBf' hABA' hBAB' hAA
  exact ⟨U, hUc, isUnit_of_corner_mul_self hff hUc hUU, hAUA⟩


/-- A corner element with a corner inverse becomes a unit of `R` after adding back `1 - f`. -/
theorem peirce_diagonal_mul' {f p q : R} (hff : f * f = f) (hp : f * p * f = p)
    (hq : f * q * f = q) (hpq : p * q = f) : (p + (1 - f)) * (q + (1 - f)) = 1 := by
  have hpf : p * (1 - f) = 0 := by
    calc p * (1 - f) = (f * p * f) * (1 - f) := by rw [hp]
      _ = f * p * (f - f * f) := by noncomm_ring
      _ = 0 := by rw [hff]; noncomm_ring
  have hfq : (1 - f) * q = 0 := by
    calc (1 - f) * q = (1 - f) * (f * q * f) := by rw [hq]
      _ = (f - f * f) * q * f := by noncomm_ring
      _ = 0 := by rw [hff]; noncomm_ring
  calc (p + (1 - f)) * (q + (1 - f))
      = p * q + p * (1 - f) + (1 - f) * q + (1 - f - f + f * f) := by noncomm_ring
    _ = f + 0 + 0 + (1 - f - f + f) := by rw [hpq, hpf, hfq, hff]
    _ = 1 := by noncomm_ring

/-- **The residue is a genuine weakening of the theorem it is used to prove.**

A ring with stable range 1 satisfies `NilpotentRegularCornerUnitRegular` — with the nilpotency
hypothesis unused — because stable range 1 passes to corners
(`CamilloKhurana.exists_isUnit_corner_of_isStableRange1`) and a regular element of a ring with
stable range 1 is unit-regular (`exists_unit_of_isStableRange1_elem`, here redone inside the
corner). -/
theorem nilpotentRegularCornerUnitRegular_of_isStableRange1 (h : IsStableRange1 R) :
    NilpotentRegularCornerUnitRegular R := by
  intro f A B hff hAc _hAnil hBc hABA
  have hfA : f * A = A := by
    calc f * A = f * (f * A * f) := by rw [hAc]
      _ = (f * f) * A * f := by noncomm_ring
      _ = A := by rw [hff, hAc]
  have hAf : A * f = A := by
    calc A * f = (f * A * f) * f := by rw [hAc]
      _ = f * A * (f * f) := by noncomm_ring
      _ = A := by rw [hff, hAc]
  have hfB : f * B = B := by
    calc f * B = f * (f * B * f) := by rw [hBc]
      _ = (f * f) * B * f := by noncomm_ring
      _ = B := by rw [hff, hBc]
  have hBf : B * f = B := by
    calc B * f = (f * B * f) * f := by rw [hBc]
      _ = f * B * (f * f) := by noncomm_ring
      _ = B := by rw [hff, hBc]
  have hidem : (B * A) * (B * A) = B * A := by
    calc (B * A) * (B * A) = B * (A * B * A) := by noncomm_ring
      _ = B * A := by rw [hABA]
  have hfq : f * (B * A) = B * A := by rw [← mul_assoc, hfB]
  have hqf : (B * A) * f = B * A := by rw [mul_assoc, hAf]
  have hcl : f * (f - B * A) = f - B * A := by
    calc f * (f - B * A) = f * f - f * (B * A) := by noncomm_ring
      _ = f - B * A := by rw [hff, hfq]
  have hcr : (f - B * A) * f = f - B * A := by
    calc (f - B * A) * f = f * f - (B * A) * f := by noncomm_ring
      _ = f - B * A := by rw [hff, hqf]
  obtain ⟨Y, hYc, hYu⟩ := CamilloKhurana.exists_isUnit_corner_of_isStableRange1 h hff hfA hAf
    hcl hcr hBf (by abel)
  obtain ⟨u, hu⟩ := hYu
  -- the unit `u` is block diagonal: `f u = u f = A + Y (f - B A)`
  have hfY : f * Y = Y := by
    calc f * Y = f * (f * Y * f) := by rw [hYc]
      _ = (f * f) * Y * f := by noncomm_ring
      _ = Y := by rw [hff, hYc]
  have hYf : Y * f = Y := by
    calc Y * f = (f * Y * f) * f := by rw [hYc]
      _ = f * Y * (f * f) := by noncomm_ring
      _ = Y := by rw [hff, hYc]
  have hfu : f * (u : R) = A + Y * (f - B * A) := by
    rw [hu]
    calc f * (A + Y * (f - B * A) + (1 - f))
        = f * A + (f * Y) * (f - B * A) + (f - f * f) := by noncomm_ring
      _ = A + Y * (f - B * A) := by rw [hfA, hfY, hff]; noncomm_ring
  have huf : (u : R) * f = A + Y * (f - B * A) := by
    rw [hu]
    calc (A + Y * (f - B * A) + (1 - f)) * f
        = A * f + Y * ((f - B * A) * f) + (f - f * f) := by noncomm_ring
      _ = A + Y * (f - B * A) := by rw [hAf, hcr, hff]; noncomm_ring
  have hcomm : f * (u : R) = (u : R) * f := by rw [hfu, huf]
  have hcomm' : f * ((u⁻¹ : Rˣ) : R) = ((u⁻¹ : Rˣ) : R) * f := by
    have e1 : ((u⁻¹ : Rˣ) : R) * ((u : R) * f) * ((u⁻¹ : Rˣ) : R) = f * ((u⁻¹ : Rˣ) : R) := by
      calc ((u⁻¹ : Rˣ) : R) * ((u : R) * f) * ((u⁻¹ : Rˣ) : R)
          = (((u⁻¹ : Rˣ) : R) * (u : R)) * f * ((u⁻¹ : Rˣ) : R) := by noncomm_ring
        _ = f * ((u⁻¹ : Rˣ) : R) := by rw [u.inv_mul, one_mul]
    have e2 : ((u⁻¹ : Rˣ) : R) * (f * (u : R)) * ((u⁻¹ : Rˣ) : R) = ((u⁻¹ : Rˣ) : R) * f := by
      calc ((u⁻¹ : Rˣ) : R) * (f * (u : R)) * ((u⁻¹ : Rˣ) : R)
          = ((u⁻¹ : Rˣ) : R) * f * ((u : R) * ((u⁻¹ : Rˣ) : R)) := by noncomm_ring
        _ = ((u⁻¹ : Rˣ) : R) * f := by rw [u.mul_inv, mul_one]
    rw [← e1, ← hcomm, e2]
  -- `A = u (B A)`
  have hAu : (u : R) * (B * A) = A := by
    rw [hu]
    calc (A + Y * (f - B * A) + (1 - f)) * (B * A)
        = A * B * A + Y * ((f - B * A) * (B * A)) + (B * A - f * (B * A)) := by noncomm_ring
      _ = A + Y * ((f - B * A) * (B * A)) + (B * A - B * A) := by rw [hABA, hfq]
      _ = A + Y * (f * (B * A) - (B * A) * (B * A)) + 0 := by noncomm_ring
      _ = A + Y * (B * A - B * A) + 0 := by rw [hfq, hidem]
      _ = A := by noncomm_ring
  refine ⟨f * ((u⁻¹ : Rˣ) : R) * f, ?_, ?_, ?_⟩
  · calc f * (f * ((u⁻¹ : Rˣ) : R) * f) * f = (f * f) * ((u⁻¹ : Rˣ) : R) * (f * f) := by
          noncomm_ring
      _ = f * ((u⁻¹ : Rˣ) : R) * f := by rw [hff]
  · -- inverse in the corner: `f u f = f u = u f`
    have h1 : (f * ((u⁻¹ : Rˣ) : R) * f) * ((u : R) * f) = f := by
      calc (f * ((u⁻¹ : Rˣ) : R) * f) * ((u : R) * f)
          = f * (((u⁻¹ : Rˣ) : R) * (f * (u : R))) * f := by noncomm_ring
        _ = f * (((u⁻¹ : Rˣ) : R) * ((u : R) * f)) * f := by rw [hcomm]
        _ = f * ((((u⁻¹ : Rˣ) : R) * (u : R)) * f) * f := by noncomm_ring
        _ = f * (1 * f) * f := by rw [u.inv_mul]
        _ = f * f * f := by rw [one_mul]
        _ = f := by rw [hff, hff]
    have h2 : ((u : R) * f) * (f * ((u⁻¹ : Rˣ) : R) * f) = f := by
      calc ((u : R) * f) * (f * ((u⁻¹ : Rˣ) : R) * f)
          = (u : R) * (f * f) * (((u⁻¹ : Rˣ) : R) * f) := by noncomm_ring
        _ = (u : R) * f * (((u⁻¹ : Rˣ) : R) * f) := by rw [hff]
        _ = (u : R) * (f * ((u⁻¹ : Rˣ) : R)) * f := by noncomm_ring
        _ = (u : R) * (((u⁻¹ : Rˣ) : R) * f) * f := by rw [hcomm']
        _ = ((u : R) * ((u⁻¹ : Rˣ) : R)) * (f * f) := by noncomm_ring
        _ = 1 * (f * f) := by rw [u.mul_inv]
        _ = f := by rw [one_mul, hff]
    have hUc : f * (f * ((u⁻¹ : Rˣ) : R) * f) * f = f * ((u⁻¹ : Rˣ) : R) * f := by
      calc f * (f * ((u⁻¹ : Rˣ) : R) * f) * f = (f * f) * ((u⁻¹ : Rˣ) : R) * (f * f) := by
            noncomm_ring
        _ = f * ((u⁻¹ : Rˣ) : R) * f := by rw [hff]
    have hVc : f * ((u : R) * f) * f = (u : R) * f := by
      calc f * ((u : R) * f) * f = (f * (u : R)) * (f * f) := by noncomm_ring
        _ = ((u : R) * f) * f := by rw [hff, hcomm]
        _ = (u : R) * (f * f) := by noncomm_ring
        _ = (u : R) * f := by rw [hff]
    exact ⟨⟨f * ((u⁻¹ : Rˣ) : R) * f + (1 - f), (u : R) * f + (1 - f),
      peirce_diagonal_mul' hff hUc hVc h1, peirce_diagonal_mul' hff hVc hUc h2⟩, rfl⟩
  · calc A * (f * ((u⁻¹ : Rˣ) : R) * f) * A = (A * f) * ((u⁻¹ : Rˣ) : R) * (f * A) := by
          noncomm_ring
      _ = A * ((u⁻¹ : Rˣ) : R) * A := by rw [hAf, hfA]
      _ = ((u : R) * (B * A)) * ((u⁻¹ : Rˣ) : R) * ((u : R) * (B * A)) := by rw [hAu]
      _ = (u : R) * (B * A) * (((u⁻¹ : Rˣ) : R) * (u : R)) * (B * A) := by noncomm_ring
      _ = (u : R) * ((B * A) * (B * A)) := by rw [u.inv_mul]; noncomm_ring
      _ = (u : R) * (B * A) := by rw [hidem]
      _ = A := hAu


end AraStableRange

/-! ## Stable range 1 implies internal cancellation -/

open P158 in
/-- **A ring of stable range 1 has internal cancellation** (DART `PROP_000027 ⟹ PROP_000158`).

`exists_unit_of_isStableRange1_elem` says every *regular* element of an sr1 ring is unit regular,
i.e. `RegUReg R`; stable range 1 is left-right symmetric (Vaserstein, `P27.symmetric`), so the
same holds in `Rᵐᵒᵖ ≃+* Module.End R R`, and Khurana–Lam's `RegUReg.icMod` converts that into
internal cancellation.

DaRT already derives this composite (`LOG_000470`: sr1 ⟹ UGP on both sides, then `LOG_000471`:
UGP on the left ⟹ IC), so nothing is missing upstream; the direct proof is recorded here because
it is the shortest route to `PROP_000158` for any ring already known to have stable range 1. -/
theorem ic_of_isStableRange1 {R : Type u} [Ring R] (h : IsStableRange1 R) : P158.IC R := by
  have hop : IsStableRange1 Rᵐᵒᵖ := P27.symmetric (R := R) h
  have hreg : RegUReg Rᵐᵒᵖ := by
    rintro a ⟨x, hx⟩
    obtain ⟨u, hu, hau⟩ := AraStableRange.exists_unit_of_isStableRange1_elem hx (fun y c hyc =>
      hop a c y hyc)
    exact ⟨hu.unit, by simpa using hau⟩
  have hend : RegUReg (Module.End R R) :=
    RegUReg.of_mulEquiv (RingEquiv.moduleEndSelf R).toMulEquiv hreg
  exact hend.icMod

end DartLean
