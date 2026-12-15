/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.Proofs.RingProperties.P46.Def
public import LeanPool.Dart.Proofs.RingProperties.P22.Def
public import LeanPool.Dart.Proofs.RingProperties.P50.Def

/-! # Database of Ring Theory logic entry 000243 -/

@[expose] public section

namespace DartLean

namespace T243

variable {R : Type*} [CommRing R]

/-- `(1 - a * b) ^ n` is again of the form `1 - a * c`. -/
private theorem exists_one_sub_mul_pow (a b : R) (n : ℕ) :
    ∃ c : R, (1 - a * b) ^ n = 1 - a * c := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c + b - a * c * b, by rw [pow_succ, hc]; ring⟩

/-- If `aⁿ = aⁿ⁺¹ * c` then `aⁿ = aⁿ⁺ᵏ * cᵏ` for every `k`. -/
private theorem pow_eq_pow_add_mul {a c : R} {n : ℕ} (h : a ^ n = a ^ (n + 1) * c) (k : ℕ) :
    a ^ n = a ^ (n + k) * c ^ k := by
  induction k with
  | zero => simp
  | succ j ih =>
    have hstep : a ^ (n + j) = a ^ (n + j + 1) * c := by
      calc a ^ (n + j) = a ^ j * a ^ n := by ring
        _ = a ^ j * (a ^ (n + 1) * c) := by rw [← h]
        _ = a ^ (n + j + 1) * c := by ring
    rw [ih, hstep]; ring

/-- Forward direction of `LOG_000243`: a commutative π-regular ring has nil Jacobson radical. -/
private theorem jacobson_nil (h46 : P46 R) : P22 R := by
  intro x hx
  obtain ⟨y, n, hn, hxy⟩ := h46 x
  have hmem : -(x ^ n * y) ∈ Ring.jacobson R :=
    neg_mem (Ideal.mul_mem_right y _ (Ideal.pow_mem_of_mem _ hx n hn))
  have hu : IsUnit (1 + -(x ^ n * y)) := by
    simpa using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hmem 1
  have hzero : x ^ n * (1 + -(x ^ n * y)) = 0 := by linear_combination -hxy
  exact ⟨n, (hu.mul_left_eq_zero).mp hzero⟩

/-- Forward direction of `LOG_000243`: for a commutative π-regular ring, `R ⧸ J(R)` is reduced.

`J(R)` is nil by `jacobson_nil`, and in a commutative ring every nilpotent lies in `J(R)`
(`nilradical_le_jacobson`), so `J(R)` is exactly the nilradical and the quotient is reduced. -/
private theorem isReduced_quotient (h46 : P46 R) :
    IsReduced (R ⧸ Ring.jacobson R) := by
  have hnil := jacobson_nil h46
  refine ⟨fun q ⟨k, hk⟩ => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hak : a ^ k ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
    exact hk
  obtain ⟨j, hj⟩ := hnil _ hak
  have : IsNilpotent a := ⟨k * j, by rw [pow_mul]; exact hj⟩
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (nilradical_le_jacobson R (mem_nilradical.mpr this))

/-- Forward direction of `LOG_000243`: a commutative π-regular ring is semiregular.

*Lift/rad* is `exists_isIdempotentElem_eq_of_ker_isNilpotent` applied to
`Ideal.Quotient.mk (J R)`, whose kernel `J(R)` is nil by `jacobson_nil`.

*`R ⧸ J(R)` von Neumann regular*: `R ⧸ J(R)` is reduced (`isReduced_quotient`) and inherits
π-regularity, and a reduced π-regular ring is von Neumann regular: if `qⁿ⁺¹ = q²ⁿ⁺² X` then
`e := qⁿ⁺¹ X` is idempotent with `qⁿ⁺¹ e = qⁿ⁺¹`, so `(q - q e)ⁿ⁺¹ = qⁿ⁺¹ (1 - e) = 0`, whence
`q = q e = qᵐ⁺² X` by reducedness and `y := qᵐ X` satisfies `q = q y q`. -/
private theorem semiregular (h46 : P46 R) : P50 R := by
  have hnil := jacobson_nil h46
  have := isReduced_quotient h46
  constructor
  · -- lift/rad
    intro x hx
    have hker : ∀ z ∈ RingHom.ker (Ideal.Quotient.mk (Ring.jacobson R)), IsNilpotent z := by
      intro z hz
      exact hnil z (by rwa [Ideal.mk_ker] at hz)
    obtain ⟨e, he, hemk⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent
      (Ideal.Quotient.mk (Ring.jacobson R)) hker _ ⟨x, rfl⟩ hx
    exact ⟨e, he, hemk⟩
  · -- `R ⧸ J(R)` is von Neumann regular
    intro q
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    set S := R ⧸ Ring.jacobson R
    obtain ⟨x, n, hn, hax⟩ := h46 a
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    set b : S := Ideal.Quotient.mk (Ring.jacobson R) a with hb
    set X : S := Ideal.Quotient.mk (Ring.jacobson R) x with hX
    have hbx : b ^ (m + 1) * X * b ^ (m + 1) = b ^ (m + 1) := by
      rw [hb, hX, ← map_pow, ← map_mul, ← map_mul, hax]
    set e : S := b ^ (m + 1) * X with he
    have hee : IsIdempotentElem e := by
      change e * e = e
      rw [he]
      calc b ^ (m + 1) * X * (b ^ (m + 1) * X) = b ^ (m + 1) * X * b ^ (m + 1) * X := by ring
        _ = b ^ (m + 1) * X := by rw [hbx]
    have hbe : b ^ (m + 1) * e = b ^ (m + 1) := by
      rw [he]
      calc b ^ (m + 1) * (b ^ (m + 1) * X) = b ^ (m + 1) * X * b ^ (m + 1) := by ring
        _ = b ^ (m + 1) := hbx
    have hnilp : IsNilpotent (b - b * e) := by
      refine ⟨m + 1, ?_⟩
      have h1 : b - b * e = b * (1 - e) := by ring
      have h2 : ((1 : S) - e) ^ (m + 1) = 1 - e := hee.one_sub.pow_succ_eq m
      rw [h1, mul_pow, h2]
      calc b ^ (m + 1) * (1 - e) = b ^ (m + 1) - b ^ (m + 1) * e := by ring
        _ = 0 := by rw [hbe, sub_self]
    have hqe : b = b * e := sub_eq_zero.mp (IsReduced.eq_zero _ hnilp)
    refine ⟨b ^ m * X, ?_⟩
    calc b = b * e := hqe
      _ = b * (b ^ (m + 1) * X) := by rw [he]
      _ = b * (b ^ m * X) * b := by ring

/-- Backward direction of `LOG_000243`: a commutative ring with nil Jacobson radical whose
quotient `R ⧸ J(R)` is von Neumann regular is π-regular.

Given `a`, von Neumann regularity of `R ⧸ J(R)` provides `b` with `a - a * b * a ∈ J(R)`, hence
`(a * (1 - a * b)) ^ n = 0` for some `n > 0` since `J(R)` is nil. Writing
`(1 - a * b) ^ n = 1 - a * c` gives `aⁿ = aⁿ⁺¹ c`, hence `aⁿ = a²ⁿ cⁿ`, i.e. `aⁿ cⁿ aⁿ = aⁿ`.
(Note the *lift/rad* half of `PROP_000050` is not needed for this direction.) -/
private theorem piRegular (h22 : P22 R) (h50 : P50 R) : P46 R := by
  obtain ⟨-, hreg⟩ := h50
  intro a
  obtain ⟨y, hy⟩ := hreg (Ideal.Quotient.mk (Ring.jacobson R) a)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hmem : a - a * b * a ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, sub_eq_zero]
    exact hy
  obtain ⟨N, hN⟩ := h22 _ hmem
  have hN' : (a * (1 - a * b)) ^ (N + 1) = 0 := by
    have : a * (1 - a * b) = a - a * b * a := by ring
    rw [this, pow_succ, hN, zero_mul]
  obtain ⟨c, hc⟩ := exists_one_sub_mul_pow a b (N + 1)
  have hkey : a ^ (N + 1) = a ^ (N + 1 + 1) * c := by
    have h0 : a ^ (N + 1) * (1 - a * c) = 0 := by rw [← hc, ← mul_pow]; exact hN'
    linear_combination h0
  refine ⟨c ^ (N + 1), N + 1, Nat.succ_pos N, ?_⟩
  have := pow_eq_pow_add_mul hkey (N + 1)
  calc a ^ (N + 1) * c ^ (N + 1) * a ^ (N + 1)
      = a ^ (N + 1 + (N + 1)) * c ^ (N + 1) := by ring
    _ = a ^ (N + 1) := this.symm

end T243

variable {R : Type*} [Ring R]

/-- DART `LOG_000243` (`variety = 1`, `app = "ring"`, `active = true`):
*"ring is $\pi$-regular AND ring is commutative `<==>` ring is commutative AND ring is nil radical
AND ring is semiregular"*.

All four properties have side code `0` and are recorded `symmetric: true`, so no `.left`/`.right`
suffix appears. Commutativity is a hypothesis on both sides, so both directions are proved with
`CommRing R` in scope (obtained from `IsMulCommutative` via `IsMulCommutative.instCommRing`).

Mathematically this is the classical characterization of commutative zero-dimensional rings; see
the docstrings of `T243.semiregular` and `T243.piRegular` for the two arguments. No hypothesis
beyond DART's is needed. -/
@[dart_ring_theorem]
theorem T243 : P46 R ∧ P1 R ↔ P1 R ∧ P22 R ∧ P50 R := by
  constructor
  · rintro ⟨h46, hc⟩
    have : IsMulCommutative R := hc
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hc, T243.jacobson_nil h46, T243.semiregular h46⟩
  · rintro ⟨hc, h22, h50⟩
    have : IsMulCommutative R := hc
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨T243.piRegular h22 h50, hc⟩

end DartLean
